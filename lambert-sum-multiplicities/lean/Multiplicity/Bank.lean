module
public import LargeBases.Sifting

@[expose] public section
/- The inclusion-exclusion and envelope arguments adapt the integer sieve
   in LargeBases.Sifting (see its attribution). We now start on primes.
   Track disjoint sets of divisors so each modulus costs just one maximum
   progression error times the number of residue choices. -/
namespace Multiplicity.Primes
open Finset E257.Sieve
noncomputable section

def count (S : Finset ℕ) (m a : ℕ) (w : Weight) :=
  ∑ x ∈ S, if x ≡ a [MOD m] then w x else 0

def prob (R : Rules) (p : ℕ) : ℝ := (R p).card / (p.totient : ℝ)

structure Distribution where
  S : Finset ℕ
  e : ℕ
  Y : ℝ
  err : ℕ → ℝ
  nn : ∀ m, 0 ≤ err m
  init : ∀ m a : ℕ, 0 < m → m.Coprime e → (m:ℝ) ≤ Y → a.Coprime m →
    |count S m a (fun _ => 1) - (S.card:ℝ)/m.totient| ≤ err m

def bank (F : Distribution) (m q : ℕ) : ℝ := ∑ d ∈ q.divisors, F.err (m*d)

variable {F : Distribution} {m p q : ℕ} {w w' : Weight} {v v' E E' D D' : ℝ}

theorem bank_nn (F : Distribution) (m q : ℕ) : 0 ≤ bank F m q :=
  sum_nonneg fun _ _ => F.nn _

theorem bank_step (hp : p.Prime) (hq : 0 < q) (hc : p.Coprime q) :
    bank F m q + bank F (m*p) q ≤ bank F m (p*q) := by
  let t := q.divisors.image (p*·)
  have hd : Disjoint q.divisors t := by
    refine disjoint_left.mpr ?_
    intro i hi ht
    obtain ⟨d,_,rfl⟩ := mem_image.mp ht
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans (dvd_mul_right _ _) (Nat.mem_divisors.mp hi).1)
  have hz := (Nat.mul_pos hp.pos hq).ne'
  have hs : q.divisors ∪ t ⊆ (p*q).divisors := by
    apply union_subset (Nat.divisors_subset_of_dvd hz (dvd_mul_left _ _))
    intro i hi
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd').1,hz⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun d => F.err (m*d)) hs
    (fun _ _ _ => F.nn _)
  rw [sum_union hd,sum_image (show Set.InjOn (p*·) ↑q.divisors from
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)] at h
  simpa only [bank,mul_assoc] using h

/-- D reserves the largest remaining multiplier of the modulus.
    E bounds the number of applications of a fixed progression error. -/
def Good (F : Distribution) (q : ℕ) (w : Weight) (v E D : ℝ) : Prop :=
  ∀ m a : ℕ, 0 < m → m.Coprime q → m.Coprime F.e → (m:ℝ)*D ≤ F.Y → a.Coprime m →
    |count F.S m a w - (F.S.card:ℝ)/m.totient*v| ≤ E*bank F m q

theorem start (F : Distribution) : Good F 1 (fun _ => 1) 1 1 1 := by
  intro m a hm _ he hd ha
  simpa [bank] using F.init m a hm he (by simpa using hd) ha

theorem Good.grow (h : Good F q w v E D) (he : E ≤ E') (hd : D ≤ D') :
    Good F q w v E' D' :=
  fun m a hm hq hx hb ha =>
    (h m a hm hq hx ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans hb) ha).trans
      (mul_le_mul_of_nonneg_right he (bank_nn _ _ _))

theorem Good.sub (h : Good F q w v E D) (g : Good F q w' v' E' D) :
    Good F q (fun x => w x - w' x) (v-v') (E+E') D := by
  intro m a hm hq hx hb ha
  have he : count F.S m a (fun x => w x - w' x) = count F.S m a w - count F.S m a w' := by
    unfold count
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all only [sub_zero])
  rw [he,show count F.S m a w - count F.S m a w' - (F.S.card:ℝ)/m.totient*(v-v') =
    (count F.S m a w - (F.S.card:ℝ)/m.totient*v) - (count F.S m a w' - (F.S.card:ℝ)/m.totient*v') by ring]
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h m a hm hq hx hb ha) (g m a hm hq hx hb ha))

theorem Good.add (h : Good F q w v E D) (g : Good F q w' v' E' D) :
    Good F q (fun x => w x + w' x) (v+v') (E+E') D := by
  intro m a hm hq hx hb ha
  have he : count F.S m a (fun x => w x + w' x) = count F.S m a w + count F.S m a w' := by
    unfold count
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all only [add_zero])
  rw [he,show count F.S m a w + count F.S m a w' - (F.S.card:ℝ)/m.totient*(v+v') =
    (count F.S m a w - (F.S.card:ℝ)/m.totient*v) + (count F.S m a w' - (F.S.card:ℝ)/m.totient*v') by ring]
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h m a hm hq hx hb ha) (g m a hm hq hx hb ha))

def Reduced (F : Distribution) (R : Rules) (p : ℕ) :=
  ∀ b ∈ R p, b < p ∧ b.Coprime p ∧ p.Coprime F.e

theorem masked {R : Rules} (h : Good F q w v E D) (hp : p.Prime)
    (hc : p.Coprime q) (hr : Reduced F R p)
    (hm : 0 < m) (hq : m.Coprime (p*q)) (hx : m.Coprime F.e)
    (hb : (↑(m*p):ℝ)*D ≤ F.Y) {a : ℕ} (ha : a.Coprime m) :
    |count F.S m a (fun x => hit R p x * w x) - (F.S.card:ℝ)/m.totient*(prob R p*v)| ≤
      (R p).card * (E*bank F (m*p) q) := by
  obtain ⟨hmp,hmq⟩ := Nat.coprime_mul_iff_right.mp hq
  have he : count F.S m a (fun x => hit R p x*w x) =
      ∑ b ∈ R p, count F.S (m*p) (E257.Sieve.join m p hmp a b) w := by
    unfold count
    rw [sum_comm (s:=R p)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr (s₁:=R p) (s₂:=R p) (g:=fun b =>
       if x ≡ a [MOD m] ∧ x%p = b then w x else 0) rfl
       (fun b h₁ => by simp only [join_iff hmp x a b (hr b h₁).1])]
    by_cases ht : x ≡ a [MOD m] <;> simp [ht,hit,ite_mul]
  have hv : (F.S.card:ℝ)/m.totient*(prob R p*v) =
      ∑ _b ∈ R p, (F.S.card:ℝ)/((m*p).totient:ℝ)*v := by
    rw [sum_const,nsmul_eq_mul,Nat.totient_mul hmp,Nat.cast_mul]
    unfold prob
    ring
  rw [he,hv,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b h₁ => h (m*p) _ (Nat.mul_pos hm hp.pos) (hmq.mul_left hc)
    (hx.mul_left (hr b h₁).2.2) hb ?_
  obtain ⟨h₂,h₃⟩ := (Nat.chineseRemainder hmp a b).property
  exact Nat.Coprime.mul_right (h₂.gcd_eq.trans ha) (h₃.gcd_eq.trans (hr b h₁).2.1)

end
end Multiplicity.Primes
