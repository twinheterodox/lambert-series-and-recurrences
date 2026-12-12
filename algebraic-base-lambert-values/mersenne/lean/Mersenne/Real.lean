module

public import Mersenne.Independence

@[expose] public section
noncomputable section
namespace Mersenne
open IntermediateField
open scoped ComplexConjugate

theorem coe_M (b : ℝ) (j : ℕ) : (MReal b j : ℂ) = M b j := by
  simp [MReal,M,Complex.ofReal_tsum]

theorem independent (b : ℕ) (hb : 2 ≤ b) :
    LinearIndependent ℚ (realValues b) := by
  have hi : IsIntegral ℤ (b:ℂ) := isIntegral_natCast _
  have hz : 1 < ‖(b:ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast (show 1 < b by omega)
  have hc (w : ℂ) (hw : IsConjRoot ℚ (b:ℂ) w) (hne : w ≠ b) (_ : w ≠ conj (b:ℂ)) :
      ‖w‖ ≤ 1 := by
    have he : IsConjRoot ℚ (algebraMap ℚ ℂ (b:ℚ)) w := by simpa using hw
    exact (hne (by simpa using he.eq_algebraMap)).elim
  rw [Fintype.linearIndependent_iff]
  intro g h i
  rw [Fin.sum_univ_four] at h
  simp only [Rat.smul_def,realValues,Matrix.cons_val,mul_one] at h
  have he := congrArg Complex.ofReal h
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ratCast,coe_M,
    Complex.ofReal_natCast,Complex.ofReal_zero] at he
  have hm (j : Fin 4) : (g j : ℂ) ∈ ℚ⟮(b:ℂ)⟯ := by
    simpa using (ℚ⟮(b:ℂ)⟯.algebraMap_mem (g j))
  obtain ⟨h0,h1,h2,h3⟩ := relation b hi hz hc (hm 1) (hm 2) (hm 3) (hm 0) he
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3

theorem irrational_cubes : Irrational (MReal 2 3) := by
  rintro ⟨a,ha⟩
  have h := Fintype.linearIndependent_iff.mp (independent 2 le_rfl)
    ![-a,0,0,1] (by simp [Fin.sum_univ_four,realValues,Rat.smul_def,ha]) 3
  norm_num at h

end Mersenne
