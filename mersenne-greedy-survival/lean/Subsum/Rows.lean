module
public import Subsum.Primes
public import Subsum.Cover
public import Subsum.Caps

@[expose] public section
namespace Subsum

theorem cap55 : Cap 55 0 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime11 rfl divOne))

theorem cap56 : Cap 56 0 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime7 rfl divOne))

theorem cap57 : Cap 57 0 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime19 rfl divOne))

theorem cap58 : Cap 58 0 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime29 rfl divOne))

theorem cap59 : Cap 59 0 :=
  divisorCap (by decide)
    (divStep 1 prime59 rfl divOne)

theorem cap60 : Cap 60 0 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl divOne)))

theorem total54 : Cost 54 6 20 :=
    (stepCost (y:=54) cap55
    (stepCost (y:=55) cap56
    (stepCost (y:=56) cap57
    (stepCost (y:=57) cap58
    (stepCost (y:=58) cap59
    (stepCost (y:=59) cap60
    (tailCost (y:=60) (s:=7) (by decide))))))))

theorem row54 : Covered 54 :=
  cover initial (guardCost total54 (by decide)) (by decide)

theorem cap109 : Cap 109 0 :=
  divisorCap (by decide)
    (divStep 1 prime109 rfl divOne)

theorem cap110 : Cap 110 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl divOne)))

theorem cap111 : Cap 111 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime37 rfl divOne))

theorem cap112 : Cap 112 1 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime7 rfl divOne))

theorem cap113 : Cap 113 0 :=
  divisorCap (by decide)
    (divStep 1 prime113 rfl divOne)

theorem cap114 : Cap 114 2 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime19 rfl divOne)))

theorem cap115 : Cap 115 0 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime23 rfl divOne))

theorem cap116 : Cap 116 1 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime29 rfl divOne))

theorem cap117 : Cap 117 1 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime13 rfl divOne))

theorem cap118 : Cap 118 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime59 rfl divOne))

theorem cap119 : Cap 119 0 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime17 rfl divOne))

theorem total108 : Cost 108 11 1000 :=
    (stepCost (y:=108) cap109
    (stepCost (y:=109) cap110
    (stepCost (y:=110) cap111
    (stepCost (y:=111) cap112
    (stepCost (y:=112) cap113
    (stepCost (y:=113) cap114
    (stepCost (y:=114) cap115
    (stepCost (y:=115) cap116
    (stepCost (y:=116) cap117
    (stepCost (y:=117) cap118
    (stepCost (y:=118) cap119
    (tailCost (y:=119) (s:=10) (by decide)))))))))))))

theorem row108 : Covered 108 :=
  cover row54 (guardCost total108 (by decide)) (by decide)

theorem cap217 : Cap 217 0 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime31 rfl divOne))

theorem cap218 : Cap 218 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime109 rfl divOne))

theorem cap219 : Cap 219 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime73 rfl divOne))

theorem cap220 : Cap 220 3 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl divOne)))

theorem cap221 : Cap 221 0 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime17 rfl divOne))

theorem cap222 : Cap 222 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime37 rfl divOne)))

theorem cap223 : Cap 223 0 :=
  divisorCap (by decide)
    (divStep 1 prime223 rfl divOne)

theorem cap224 : Cap 224 2 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime7 rfl divOne))

theorem total216 : Cost 216 8 192 :=
    (stepCost (y:=216) cap217
    (stepCost (y:=217) cap218
    (stepCost (y:=218) cap219
    (stepCost (y:=219) cap220
    (stepCost (y:=220) cap221
    (stepCost (y:=221) cap222
    (stepCost (y:=222) cap223
    (stepCost (y:=223) cap224
    (tailCost (y:=224) (s:=14) (by decide))))))))))

theorem row216 : Covered 216 :=
  cover row108 (guardCost total216 (by decide)) (by decide)

theorem cap421 : Cap 421 0 :=
  divisorCap (by decide)
    (divStep 1 prime421 rfl divOne)

theorem cap422 : Cap 422 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime211 rfl divOne))

theorem cap423 : Cap 423 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime47 rfl divOne))

theorem cap424 : Cap 424 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime53 rfl divOne))

theorem cap425 : Cap 425 1 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime17 rfl divOne))

theorem cap426 : Cap 426 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime71 rfl divOne)))

theorem cap427 : Cap 427 1 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime61 rfl divOne))

theorem cap428 : Cap 428 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime107 rfl divOne))

theorem cap429 : Cap 429 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl divOne)))

theorem cap430 : Cap 430 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime43 rfl divOne)))

theorem total420 : Cost 420 10 855 :=
    (stepCost (y:=420) cap421
    (stepCost (y:=421) cap422
    (stepCost (y:=422) cap423
    (stepCost (y:=423) cap424
    (stepCost (y:=424) cap425
    (stepCost (y:=425) cap426
    (stepCost (y:=426) cap427
    (stepCost (y:=427) cap428
    (stepCost (y:=428) cap429
    (stepCost (y:=429) cap430
    (tailCost (y:=430) (s:=20) (by decide))))))))))))

theorem row420 : Covered 420 :=
  cover row216 (guardCost total420 (by decide)) (by decide)

theorem cap841 : Cap 841 0 :=
  divisorCap (by decide)
    (divStep 2 prime29 rfl divOne)

theorem cap842 : Cap 842 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime421 rfl divOne))

theorem cap843 : Cap 843 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime281 rfl divOne))

theorem cap844 : Cap 844 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime211 rfl divOne))

theorem cap845 : Cap 845 2 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 2 prime13 rfl divOne))

theorem cap846 : Cap 846 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime47 rfl divOne)))

theorem cap847 : Cap 847 2 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 2 prime11 rfl divOne))

theorem cap848 : Cap 848 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime53 rfl divOne))

theorem cap849 : Cap 849 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime283 rfl divOne))

theorem cap850 : Cap 850 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime17 rfl divOne)))

theorem total840 : Cost 840 10 759 :=
    (stepCost (y:=840) cap841
    (stepCost (y:=841) cap842
    (stepCost (y:=842) cap843
    (stepCost (y:=843) cap844
    (stepCost (y:=844) cap845
    (stepCost (y:=845) cap846
    (stepCost (y:=846) cap847
    (stepCost (y:=847) cap848
    (stepCost (y:=848) cap849
    (stepCost (y:=849) cap850
    (tailCost (y:=850) (s:=29) (by decide))))))))))))

theorem row840 : Covered 840 :=
  cover row420 (guardCost total840 (by decide)) (by decide)

theorem cap1201 : Cap 1201 0 :=
  divisorCap (by decide)
    (divStep 1 prime1201 rfl divOne)

theorem cap1202 : Cap 1202 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime601 rfl divOne))

theorem cap1203 : Cap 1203 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime401 rfl divOne))

theorem cap1204 : Cap 1204 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime43 rfl divOne)))

theorem cap1205 : Cap 1205 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime241 rfl divOne))

theorem cap1206 : Cap 1206 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime67 rfl divOne)))

theorem cap1207 : Cap 1207 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime71 rfl divOne))

theorem cap1208 : Cap 1208 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime151 rfl divOne))

theorem cap1209 : Cap 1209 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime31 rfl divOne)))

theorem cap1210 : Cap 1210 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 2 prime11 rfl divOne)))

theorem cap1211 : Cap 1211 1 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime173 rfl divOne))

theorem total1200 : Cost 1200 11 1769 :=
    (stepCost (y:=1200) cap1201
    (stepCost (y:=1201) cap1202
    (stepCost (y:=1202) cap1203
    (stepCost (y:=1203) cap1204
    (stepCost (y:=1204) cap1205
    (stepCost (y:=1205) cap1206
    (stepCost (y:=1206) cap1207
    (stepCost (y:=1207) cap1208
    (stepCost (y:=1208) cap1209
    (stepCost (y:=1209) cap1210
    (stepCost (y:=1210) cap1211
    (tailCost (y:=1211) (s:=34) (by decide)))))))))))))

theorem row1200 : Covered 1200 :=
  cover row840 (guardCost total1200 (by decide)) (by decide)

theorem cap2017 : Cap 2017 0 :=
  divisorCap (by decide)
    (divStep 1 prime2017 rfl divOne)

theorem cap2018 : Cap 2018 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1009 rfl divOne))

theorem cap2019 : Cap 2019 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime673 rfl divOne))

theorem cap2020 : Cap 2020 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime101 rfl divOne)))

theorem cap2021 : Cap 2021 2 :=
  divisorCap (by decide)
    (divStep 1 prime43 rfl (divStep 1 prime47 rfl divOne))

theorem cap2022 : Cap 2022 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime337 rfl divOne)))

theorem cap2023 : Cap 2023 2 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 2 prime17 rfl divOne))

theorem cap2024 : Cap 2024 8 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime23 rfl divOne)))

theorem cap2025 : Cap 2025 7 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 2 prime5 rfl divOne))

theorem cap2026 : Cap 2026 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1013 rfl divOne))

theorem cap2027 : Cap 2027 0 :=
  divisorCap (by decide)
    (divStep 1 prime2027 rfl divOne)

theorem cap2028 : Cap 2028 9 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 2 prime13 rfl divOne)))

theorem cap2029 : Cap 2029 0 :=
  divisorCap (by decide)
    (divStep 1 prime2029 rfl divOne)

theorem total2016 : Cost 2016 13 7146 :=
    (stepCost (y:=2016) cap2017
    (stepCost (y:=2017) cap2018
    (stepCost (y:=2018) cap2019
    (stepCost (y:=2019) cap2020
    (stepCost (y:=2020) cap2021
    (stepCost (y:=2021) cap2022
    (stepCost (y:=2022) cap2023
    (stepCost (y:=2023) cap2024
    (stepCost (y:=2024) cap2025
    (stepCost (y:=2025) cap2026
    (stepCost (y:=2026) cap2027
    (stepCost (y:=2027) cap2028
    (stepCost (y:=2028) cap2029
    (tailCost (y:=2029) (s:=45) (by decide)))))))))))))))

theorem row2016 : Covered 2016 :=
  cover row1200 (guardCost total2016 (by decide)) (by decide)

theorem cap3061 : Cap 3061 0 :=
  divisorCap (by decide)
    (divStep 1 prime3061 rfl divOne)

theorem cap3062 : Cap 3062 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1531 rfl divOne))

theorem cap3063 : Cap 3063 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1021 rfl divOne))

theorem cap3064 : Cap 3064 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime383 rfl divOne))

theorem cap3065 : Cap 3065 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime613 rfl divOne))

theorem cap3066 : Cap 3066 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime73 rfl divOne))))

theorem cap3067 : Cap 3067 0 :=
  divisorCap (by decide)
    (divStep 1 prime3067 rfl divOne)

theorem cap3068 : Cap 3068 6 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime59 rfl divOne)))

theorem cap3069 : Cap 3069 6 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime31 rfl divOne)))

theorem cap3070 : Cap 3070 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime307 rfl divOne)))

theorem total3060 : Cost 3060 10 891 :=
    (stepCost (y:=3060) cap3061
    (stepCost (y:=3061) cap3062
    (stepCost (y:=3062) cap3063
    (stepCost (y:=3063) cap3064
    (stepCost (y:=3064) cap3065
    (stepCost (y:=3065) cap3066
    (stepCost (y:=3066) cap3067
    (stepCost (y:=3067) cap3068
    (stepCost (y:=3068) cap3069
    (stepCost (y:=3069) cap3070
    (tailCost (y:=3070) (s:=55) (by decide))))))))))))

theorem row3060 : Covered 3060 :=
  cover row2016 (guardCost total3060 (by decide)) (by decide)

theorem cap5581 : Cap 5581 0 :=
  divisorCap (by decide)
    (divStep 1 prime5581 rfl divOne)

theorem cap5582 : Cap 5582 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2791 rfl divOne))

theorem cap5583 : Cap 5583 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1861 rfl divOne))

theorem cap5584 : Cap 5584 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime349 rfl divOne))

theorem cap5585 : Cap 5585 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime1117 rfl divOne))

theorem cap5586 : Cap 5586 15 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime19 rfl divOne))))

theorem cap5587 : Cap 5587 2 :=
  divisorCap (by decide)
    (divStep 1 prime37 rfl (divStep 1 prime151 rfl divOne))

theorem cap5588 : Cap 5588 6 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime127 rfl divOne)))

theorem cap5589 : Cap 5589 6 :=
  divisorCap (by decide)
    (divStep 5 prime3 rfl (divStep 1 prime23 rfl divOne))

theorem cap5590 : Cap 5590 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime43 rfl divOne))))

theorem cap5591 : Cap 5591 0 :=
  divisorCap (by decide)
    (divStep 1 prime5591 rfl divOne)

theorem cap5592 : Cap 5592 7 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime233 rfl divOne)))

theorem cap5593 : Cap 5593 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime47 rfl divOne)))

theorem cap5594 : Cap 5594 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2797 rfl divOne))

theorem total5580 : Cost 5580 14 15759 :=
    (stepCost (y:=5580) cap5581
    (stepCost (y:=5581) cap5582
    (stepCost (y:=5582) cap5583
    (stepCost (y:=5583) cap5584
    (stepCost (y:=5584) cap5585
    (stepCost (y:=5585) cap5586
    (stepCost (y:=5586) cap5587
    (stepCost (y:=5587) cap5588
    (stepCost (y:=5588) cap5589
    (stepCost (y:=5589) cap5590
    (stepCost (y:=5590) cap5591
    (stepCost (y:=5591) cap5592
    (stepCost (y:=5592) cap5593
    (stepCost (y:=5593) cap5594
    (tailCost (y:=5594) (s:=74) (by decide))))))))))))))))

theorem row5580 : Covered 5580 :=
  cover row3060 (guardCost total5580 (by decide)) (by decide)

theorem cap9901 : Cap 9901 0 :=
  divisorCap (by decide)
    (divStep 1 prime9901 rfl divOne)

theorem cap9902 : Cap 9902 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime4951 rfl divOne))

theorem cap9903 : Cap 9903 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime3301 rfl divOne))

theorem cap9904 : Cap 9904 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime619 rfl divOne))

theorem cap9905 : Cap 9905 4 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime283 rfl divOne)))

theorem cap9906 : Cap 9906 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime127 rfl divOne))))

theorem cap9907 : Cap 9907 0 :=
  divisorCap (by decide)
    (divStep 1 prime9907 rfl divOne)

theorem cap9908 : Cap 9908 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime2477 rfl divOne))

theorem cap9909 : Cap 9909 3 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime367 rfl divOne))

theorem cap9910 : Cap 9910 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime991 rfl divOne)))

theorem cap9911 : Cap 9911 4 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime17 rfl (divStep 1 prime53 rfl divOne)))

theorem cap9912 : Cap 9912 19 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime59 rfl divOne))))

theorem cap9913 : Cap 9913 1 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime431 rfl divOne))

theorem cap9914 : Cap 9914 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime4957 rfl divOne))

theorem total9900 : Cost 9900 14 15179 :=
    (stepCost (y:=9900) cap9901
    (stepCost (y:=9901) cap9902
    (stepCost (y:=9902) cap9903
    (stepCost (y:=9903) cap9904
    (stepCost (y:=9904) cap9905
    (stepCost (y:=9905) cap9906
    (stepCost (y:=9906) cap9907
    (stepCost (y:=9907) cap9908
    (stepCost (y:=9908) cap9909
    (stepCost (y:=9909) cap9910
    (stepCost (y:=9910) cap9911
    (stepCost (y:=9911) cap9912
    (stepCost (y:=9912) cap9913
    (stepCost (y:=9913) cap9914
    (tailCost (y:=9914) (s:=99) (by decide))))))))))))))))

theorem row9900 : Covered 9900 :=
  cover row5580 (guardCost total9900 (by decide)) (by decide)

theorem cap19441 : Cap 19441 0 :=
  divisorCap (by decide)
    (divStep 1 prime19441 rfl divOne)

theorem cap19442 : Cap 19442 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime9721 rfl divOne))

theorem cap19443 : Cap 19443 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime6481 rfl divOne))

theorem cap19444 : Cap 19444 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime4861 rfl divOne))

theorem cap19445 : Cap 19445 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime3889 rfl divOne))

theorem cap19446 : Cap 19446 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime463 rfl divOne))))

theorem cap19447 : Cap 19447 0 :=
  divisorCap (by decide)
    (divStep 1 prime19447 rfl divOne)

theorem cap19448 : Cap 19448 22 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime17 rfl divOne))))

theorem cap19449 : Cap 19449 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime2161 rfl divOne))

theorem cap19450 : Cap 19450 6 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime389 rfl divOne)))

theorem cap19451 : Cap 19451 2 :=
  divisorCap (by decide)
    (divStep 1 prime53 rfl (divStep 1 prime367 rfl divOne))

theorem cap19452 : Cap 19452 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1621 rfl divOne)))

theorem total19440 : Cost 19440 12 3373 :=
    (stepCost (y:=19440) cap19441
    (stepCost (y:=19441) cap19442
    (stepCost (y:=19442) cap19443
    (stepCost (y:=19443) cap19444
    (stepCost (y:=19444) cap19445
    (stepCost (y:=19445) cap19446
    (stepCost (y:=19446) cap19447
    (stepCost (y:=19447) cap19448
    (stepCost (y:=19448) cap19449
    (stepCost (y:=19449) cap19450
    (stepCost (y:=19450) cap19451
    (stepCost (y:=19451) cap19452
    (tailCost (y:=19452) (s:=139) (by decide))))))))))))))

theorem row19440 : Covered 19440 :=
  cover row9900 (guardCost total19440 (by decide)) (by decide)

theorem cap37171 : Cap 37171 0 :=
  divisorCap (by decide)
    (divStep 1 prime37171 rfl divOne)

theorem cap37172 : Cap 37172 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime9293 rfl divOne))

theorem cap37173 : Cap 37173 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime12391 rfl divOne))

theorem cap37174 : Cap 37174 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime18587 rfl divOne))

theorem cap37175 : Cap 37175 2 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime1487 rfl divOne))

theorem cap37176 : Cap 37176 7 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1549 rfl divOne)))

theorem cap37177 : Cap 37177 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime47 rfl (divStep 1 prime113 rfl divOne)))

theorem cap37178 : Cap 37178 4 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime641 rfl divOne)))

theorem cap37179 : Cap 37179 10 :=
  divisorCap (by decide)
    (divStep 7 prime3 rfl (divStep 1 prime17 rfl divOne))

theorem cap37180 : Cap 37180 25 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 2 prime13 rfl divOne))))

theorem cap37181 : Cap 37181 0 :=
  divisorCap (by decide)
    (divStep 1 prime37181 rfl divOne)

theorem cap37182 : Cap 37182 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime6197 rfl divOne)))

theorem cap37183 : Cap 37183 3 :=
  divisorCap (by decide)
    (divStep 2 prime19 rfl (divStep 1 prime103 rfl divOne))

theorem cap37184 : Cap 37184 18 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime83 rfl divOne)))

theorem cap37185 : Cap 37185 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime37 rfl (divStep 1 prime67 rfl divOne))))

theorem cap37186 : Cap 37186 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime18593 rfl divOne))

theorem total37170 : Cost 37170 16 63341 :=
    (stepCost (y:=37170) cap37171
    (stepCost (y:=37171) cap37172
    (stepCost (y:=37172) cap37173
    (stepCost (y:=37173) cap37174
    (stepCost (y:=37174) cap37175
    (stepCost (y:=37175) cap37176
    (stepCost (y:=37176) cap37177
    (stepCost (y:=37177) cap37178
    (stepCost (y:=37178) cap37179
    (stepCost (y:=37179) cap37180
    (stepCost (y:=37180) cap37181
    (stepCost (y:=37181) cap37182
    (stepCost (y:=37182) cap37183
    (stepCost (y:=37183) cap37184
    (stepCost (y:=37184) cap37185
    (stepCost (y:=37185) cap37186
    (tailCost (y:=37186) (s:=192) (by decide))))))))))))))))))

theorem row37170 : Covered 37170 :=
  cover row19440 (guardCost total37170 (by decide)) (by decide)

theorem cap73417 : Cap 73417 0 :=
  divisorCap (by decide)
    (divStep 1 prime73417 rfl divOne)

theorem cap73418 : Cap 73418 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime36709 rfl divOne))

theorem cap73419 : Cap 73419 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime24473 rfl divOne))

theorem cap73420 : Cap 73420 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime3671 rfl divOne)))

theorem cap73421 : Cap 73421 0 :=
  divisorCap (by decide)
    (divStep 1 prime73421 rfl divOne)

theorem cap73422 : Cap 73422 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime4079 rfl divOne)))

theorem cap73423 : Cap 73423 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime617 rfl divOne)))

theorem cap73424 : Cap 73424 12 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime353 rfl divOne)))

theorem cap73425 : Cap 73425 17 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime89 rfl divOne))))

theorem cap73426 : Cap 73426 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime36713 rfl divOne))

theorem cap73427 : Cap 73427 2 :=
  divisorCap (by decide)
    (divStep 1 prime101 rfl (divStep 1 prime727 rfl divOne))

theorem cap73428 : Cap 73428 16 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime211 rfl divOne))))

theorem cap73429 : Cap 73429 2 :=
  divisorCap (by decide)
    (divStep 1 prime97 rfl (divStep 1 prime757 rfl divOne))

theorem cap73430 : Cap 73430 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime1049 rfl divOne))))

theorem total73416 : Cost 73416 14 15023 :=
    (stepCost (y:=73416) cap73417
    (stepCost (y:=73417) cap73418
    (stepCost (y:=73418) cap73419
    (stepCost (y:=73419) cap73420
    (stepCost (y:=73420) cap73421
    (stepCost (y:=73421) cap73422
    (stepCost (y:=73422) cap73423
    (stepCost (y:=73423) cap73424
    (stepCost (y:=73424) cap73425
    (stepCost (y:=73425) cap73426
    (stepCost (y:=73426) cap73427
    (stepCost (y:=73427) cap73428
    (stepCost (y:=73428) cap73429
    (stepCost (y:=73429) cap73430
    (tailCost (y:=73430) (s:=270) (by decide))))))))))))))))

theorem row73416 : Covered 73416 :=
  cover row37170 (guardCost total73416 (by decide)) (by decide)

theorem cap136657 : Cap 136657 0 :=
  divisorCap (by decide)
    (divStep 1 prime136657 rfl divOne)

theorem cap136658 : Cap 136658 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime68329 rfl divOne))

theorem cap136659 : Cap 136659 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime45553 rfl divOne))

theorem cap136660 : Cap 136660 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime6833 rfl divOne)))

theorem cap136661 : Cap 136661 3 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime2789 rfl divOne))

theorem cap136662 : Cap 136662 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime22777 rfl divOne)))

theorem cap136663 : Cap 136663 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime8039 rfl divOne))

theorem cap136664 : Cap 136664 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime1553 rfl divOne)))

theorem cap136665 : Cap 136665 6 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime3037 rfl divOne)))

theorem cap136666 : Cap 136666 4 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime2971 rfl divOne)))

theorem cap136667 : Cap 136667 1 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime7193 rfl divOne))

theorem cap136668 : Cap 136668 13 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime1627 rfl divOne))))

theorem cap136669 : Cap 136669 1 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime10513 rfl divOne))

theorem cap136670 : Cap 136670 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime79 rfl (divStep 1 prime173 rfl divOne))))

theorem total136656 : Cost 136656 14 15345 :=
    (stepCost (y:=136656) cap136657
    (stepCost (y:=136657) cap136658
    (stepCost (y:=136658) cap136659
    (stepCost (y:=136659) cap136660
    (stepCost (y:=136660) cap136661
    (stepCost (y:=136661) cap136662
    (stepCost (y:=136662) cap136663
    (stepCost (y:=136663) cap136664
    (stepCost (y:=136664) cap136665
    (stepCost (y:=136665) cap136666
    (stepCost (y:=136666) cap136667
    (stepCost (y:=136667) cap136668
    (stepCost (y:=136668) cap136669
    (stepCost (y:=136669) cap136670
    (tailCost (y:=136670) (s:=369) (by decide))))))))))))))))

theorem row136656 : Covered 136656 :=
  cover row73416 (guardCost total136656 (by decide)) (by decide)

theorem cap266401 : Cap 266401 0 :=
  divisorCap (by decide)
    (divStep 1 prime266401 rfl divOne)

theorem cap266402 : Cap 266402 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime133201 rfl divOne))

theorem cap266403 : Cap 266403 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime88801 rfl divOne))

theorem cap266404 : Cap 266404 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime66601 rfl divOne))

theorem cap266405 : Cap 266405 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime53281 rfl divOne))

theorem cap266406 : Cap 266406 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime6343 rfl divOne))))

theorem cap266407 : Cap 266407 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime15671 rfl divOne))

theorem cap266408 : Cap 266408 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime33301 rfl divOne))

theorem cap266409 : Cap 266409 32 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime23 rfl divOne))))

theorem cap266410 : Cap 266410 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime26641 rfl divOne)))

theorem cap266411 : Cap 266411 0 :=
  divisorCap (by decide)
    (divStep 1 prime266411 rfl divOne)

theorem cap266412 : Cap 266412 11 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 2 prime149 rfl divOne)))

theorem cap266413 : Cap 266413 3 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime5437 rfl divOne))

theorem cap266414 : Cap 266414 4 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime31 rfl (divStep 1 prime4297 rfl divOne)))

theorem cap266415 : Cap 266415 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime17761 rfl divOne)))

theorem cap266416 : Cap 266416 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime16651 rfl divOne))

theorem cap266417 : Cap 266417 0 :=
  divisorCap (by decide)
    (divStep 1 prime266417 rfl divOne)

theorem cap266418 : Cap 266418 28 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 2 prime19 rfl (divStep 1 prime41 rfl divOne))))

theorem total266400 : Cost 266400 18 196274 :=
    (stepCost (y:=266400) cap266401
    (stepCost (y:=266401) cap266402
    (stepCost (y:=266402) cap266403
    (stepCost (y:=266403) cap266404
    (stepCost (y:=266404) cap266405
    (stepCost (y:=266405) cap266406
    (stepCost (y:=266406) cap266407
    (stepCost (y:=266407) cap266408
    (stepCost (y:=266408) cap266409
    (stepCost (y:=266409) cap266410
    (stepCost (y:=266410) cap266411
    (stepCost (y:=266411) cap266412
    (stepCost (y:=266412) cap266413
    (stepCost (y:=266413) cap266414
    (stepCost (y:=266414) cap266415
    (stepCost (y:=266415) cap266416
    (stepCost (y:=266416) cap266417
    (stepCost (y:=266417) cap266418
    (tailCost (y:=266418) (s:=516) (by decide))))))))))))))))))))

theorem row266400 : Covered 266400 :=
  cover row136656 (guardCost total266400 (by decide)) (by decide)

theorem cap471241 : Cap 471241 0 :=
  divisorCap (by decide)
    (divStep 1 prime471241 rfl divOne)

theorem cap471242 : Cap 471242 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime235621 rfl divOne))

theorem cap471243 : Cap 471243 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime157081 rfl divOne))

theorem cap471244 : Cap 471244 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime117811 rfl divOne))

theorem cap471245 : Cap 471245 3 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 2 prime307 rfl divOne))

theorem cap471246 : Cap 471246 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime78541 rfl divOne)))

theorem cap471247 : Cap 471247 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime23 rfl (divStep 1 prime2927 rfl divOne)))

theorem cap471248 : Cap 471248 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime29453 rfl divOne))

theorem cap471249 : Cap 471249 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime52361 rfl divOne))

theorem cap471250 : Cap 471250 31 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 4 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime29 rfl divOne))))

theorem cap471251 : Cap 471251 1 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime42841 rfl divOne))

theorem cap471252 : Cap 471252 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime173 rfl (divStep 1 prime227 rfl divOne))))

theorem cap471253 : Cap 471253 0 :=
  divisorCap (by decide)
    (divStep 1 prime471253 rfl divOne)

theorem cap471254 : Cap 471254 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime41 rfl (divStep 1 prime821 rfl divOne))))

theorem cap471255 : Cap 471255 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime89 rfl (divStep 1 prime353 rfl divOne))))

theorem cap471256 : Cap 471256 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime58907 rfl divOne))

theorem total471240 : Cost 471240 16 49047 :=
    (stepCost (y:=471240) cap471241
    (stepCost (y:=471241) cap471242
    (stepCost (y:=471242) cap471243
    (stepCost (y:=471243) cap471244
    (stepCost (y:=471244) cap471245
    (stepCost (y:=471245) cap471246
    (stepCost (y:=471246) cap471247
    (stepCost (y:=471247) cap471248
    (stepCost (y:=471248) cap471249
    (stepCost (y:=471249) cap471250
    (stepCost (y:=471250) cap471251
    (stepCost (y:=471251) cap471252
    (stepCost (y:=471252) cap471253
    (stepCost (y:=471253) cap471254
    (stepCost (y:=471254) cap471255
    (stepCost (y:=471255) cap471256
    (tailCost (y:=471256) (s:=686) (by decide))))))))))))))))))

theorem row471240 : Covered 471240 :=
  cover row266400 (guardCost total471240 (by decide)) (by decide)

theorem cap663601 : Cap 663601 0 :=
  divisorCap (by decide)
    (divStep 1 prime663601 rfl divOne)

theorem cap663602 : Cap 663602 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime331801 rfl divOne))

theorem cap663603 : Cap 663603 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime221201 rfl divOne))

theorem cap663604 : Cap 663604 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime165901 rfl divOne))

theorem cap663605 : Cap 663605 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime132721 rfl divOne))

theorem cap663606 : Cap 663606 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime12289 rfl divOne)))

theorem cap663607 : Cap 663607 8 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime29 rfl (divStep 1 prime467 rfl divOne)))

theorem cap663608 : Cap 663608 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime7541 rfl divOne)))

theorem cap663609 : Cap 663609 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime221203 rfl divOne))

theorem cap663610 : Cap 663610 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime66361 rfl divOne)))

theorem cap663611 : Cap 663611 1 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime51047 rfl divOne))

theorem cap663612 : Cap 663612 16 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime3253 rfl divOne))))

theorem cap663613 : Cap 663613 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime53 rfl (divStep 1 prime659 rfl divOne)))

theorem cap663614 : Cap 663614 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime107 rfl (divStep 1 prime443 rfl divOne))))

theorem total663600 : Cost 663600 14 14159 :=
    (stepCost (y:=663600) cap663601
    (stepCost (y:=663601) cap663602
    (stepCost (y:=663602) cap663603
    (stepCost (y:=663603) cap663604
    (stepCost (y:=663604) cap663605
    (stepCost (y:=663605) cap663606
    (stepCost (y:=663606) cap663607
    (stepCost (y:=663607) cap663608
    (stepCost (y:=663608) cap663609
    (stepCost (y:=663609) cap663610
    (stepCost (y:=663610) cap663611
    (stepCost (y:=663611) cap663612
    (stepCost (y:=663612) cap663613
    (stepCost (y:=663613) cap663614
    (tailCost (y:=663614) (s:=814) (by decide))))))))))))))))

theorem row663600 : Covered 663600 :=
  cover row471240 (guardCost total663600 (by decide)) (by decide)

theorem cap1288981 : Cap 1288981 0 :=
  divisorCap (by decide)
    (divStep 1 prime1288981 rfl divOne)

theorem cap1288982 : Cap 1288982 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime644491 rfl divOne))

theorem cap1288983 : Cap 1288983 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime429661 rfl divOne))

theorem cap1288984 : Cap 1288984 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime161123 rfl divOne))

theorem cap1288985 : Cap 1288985 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime257797 rfl divOne))

theorem cap1288986 : Cap 1288986 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime214831 rfl divOne)))

theorem cap1288987 : Cap 1288987 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime89 rfl (divStep 1 prime2069 rfl divOne)))

theorem cap1288988 : Cap 1288988 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime322247 rfl divOne))

theorem cap1288989 : Cap 1288989 18 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime23 rfl (divStep 1 prime479 rfl divOne))))

theorem cap1288990 : Cap 1288990 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime83 rfl (divStep 1 prime1553 rfl divOne))))

theorem cap1288991 : Cap 1288991 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime17 rfl (divStep 1 prime61 rfl (divStep 1 prime113 rfl divOne))))

theorem cap1288992 : Cap 1288992 36 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime463 rfl divOne))))

theorem cap1288993 : Cap 1288993 0 :=
  divisorCap (by decide)
    (divStep 1 prime1288993 rfl divOne)

theorem cap1288994 : Cap 1288994 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime7 rfl (divStep 1 prime1879 rfl divOne)))

theorem cap1288995 : Cap 1288995 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime85933 rfl divOne)))

theorem cap1288996 : Cap 1288996 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime322249 rfl divOne))

theorem cap1288997 : Cap 1288997 0 :=
  divisorCap (by decide)
    (divStep 1 prime1288997 rfl divOne)

theorem cap1288998 : Cap 1288998 16 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime19 rfl (divStep 1 prime3769 rfl divOne))))

theorem cap1288999 : Cap 1288999 6 :=
  divisorCap (by decide)
    (divStep 1 prime41 rfl (divStep 1 prime149 rfl (divStep 1 prime211 rfl divOne)))

theorem cap1289000 : Cap 1289000 23 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 3 prime5 rfl (divStep 1 prime1289 rfl divOne)))

theorem cap1289001 : Cap 1289001 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime61381 rfl divOne)))

theorem cap1289002 : Cap 1289002 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime4507 rfl divOne))))

theorem total1288980 : Cost 1288980 22 3143551 :=
    (stepCost (y:=1288980) cap1288981
    (stepCost (y:=1288981) cap1288982
    (stepCost (y:=1288982) cap1288983
    (stepCost (y:=1288983) cap1288984
    (stepCost (y:=1288984) cap1288985
    (stepCost (y:=1288985) cap1288986
    (stepCost (y:=1288986) cap1288987
    (stepCost (y:=1288987) cap1288988
    (stepCost (y:=1288988) cap1288989
    (stepCost (y:=1288989) cap1288990
    (stepCost (y:=1288990) cap1288991
    (stepCost (y:=1288991) cap1288992
    (stepCost (y:=1288992) cap1288993
    (stepCost (y:=1288993) cap1288994
    (stepCost (y:=1288994) cap1288995
    (stepCost (y:=1288995) cap1288996
    (stepCost (y:=1288996) cap1288997
    (stepCost (y:=1288997) cap1288998
    (stepCost (y:=1288998) cap1288999
    (stepCost (y:=1288999) cap1289000
    (stepCost (y:=1289000) cap1289001
    (stepCost (y:=1289001) cap1289002
    (tailCost (y:=1289002) (s:=1135) (by decide))))))))))))))))))))))))

theorem row1288980 : Covered 1288980 :=
  cover row663600 (guardCost total1288980 (by decide)) (by decide)

theorem cap2562421 : Cap 2562421 0 :=
  divisorCap (by decide)
    (divStep 1 prime2562421 rfl divOne)

theorem cap2562422 : Cap 2562422 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1281211 rfl divOne))

theorem cap2562423 : Cap 2562423 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime854141 rfl divOne))

theorem cap2562424 : Cap 2562424 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime320303 rfl divOne))

theorem cap2562425 : Cap 2562425 2 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime102497 rfl divOne))

theorem cap2562426 : Cap 2562426 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime142357 rfl divOne)))

theorem cap2562427 : Cap 2562427 12 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime61 rfl (divStep 1 prime353 rfl divOne))))

theorem cap2562428 : Cap 2562428 6 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime58237 rfl divOne)))

theorem cap2562429 : Cap 2562429 12 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime59 rfl (divStep 1 prime467 rfl divOne))))

theorem cap2562430 : Cap 2562430 24 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime23 rfl (divStep 1 prime857 rfl divOne)))))

theorem cap2562431 : Cap 2562431 0 :=
  divisorCap (by decide)
    (divStep 1 prime2562431 rfl divOne)

theorem cap2562432 : Cap 2562432 21 :=
  divisorCap (by decide)
    (divStep 7 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime6673 rfl divOne)))

theorem cap2562433 : Cap 2562433 0 :=
  divisorCap (by decide)
    (divStep 1 prime2562433 rfl divOne)

theorem cap2562434 : Cap 2562434 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime103 rfl (divStep 1 prime1777 rfl divOne))))

theorem cap2562435 : Cap 2562435 48 :=
  divisorCap (by decide)
    (divStep 6 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime37 rfl divOne))))

theorem cap2562436 : Cap 2562436 8 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime107 rfl (divStep 1 prime5987 rfl divOne)))

theorem cap2562437 : Cap 2562437 2 :=
  divisorCap (by decide)
    (divStep 1 prime1327 rfl (divStep 1 prime1931 rfl divOne))

theorem cap2562438 : Cap 2562438 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime427073 rfl divOne)))

theorem cap2562439 : Cap 2562439 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime281 rfl (divStep 1 prime829 rfl divOne)))

theorem cap2562440 : Cap 2562440 39 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime29 rfl (divStep 2 prime47 rfl divOne))))

theorem cap2562441 : Cap 2562441 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime122021 rfl divOne)))

theorem cap2562442 : Cap 2562442 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1281221 rfl divOne))

theorem cap2562443 : Cap 2562443 5 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime439 rfl (divStep 1 prime449 rfl divOne)))

theorem cap2562444 : Cap 2562444 62 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime53 rfl (divStep 1 prime79 rfl divOne)))))

theorem total2562420 : Cost 2562420 24 14677434 :=
    (stepCost (y:=2562420) cap2562421
    (stepCost (y:=2562421) cap2562422
    (stepCost (y:=2562422) cap2562423
    (stepCost (y:=2562423) cap2562424
    (stepCost (y:=2562424) cap2562425
    (stepCost (y:=2562425) cap2562426
    (stepCost (y:=2562426) cap2562427
    (stepCost (y:=2562427) cap2562428
    (stepCost (y:=2562428) cap2562429
    (stepCost (y:=2562429) cap2562430
    (stepCost (y:=2562430) cap2562431
    (stepCost (y:=2562431) cap2562432
    (stepCost (y:=2562432) cap2562433
    (stepCost (y:=2562433) cap2562434
    (stepCost (y:=2562434) cap2562435
    (stepCost (y:=2562435) cap2562436
    (stepCost (y:=2562436) cap2562437
    (stepCost (y:=2562437) cap2562438
    (stepCost (y:=2562438) cap2562439
    (stepCost (y:=2562439) cap2562440
    (stepCost (y:=2562440) cap2562441
    (stepCost (y:=2562441) cap2562442
    (stepCost (y:=2562442) cap2562443
    (stepCost (y:=2562443) cap2562444
    (tailCost (y:=2562444) (s:=1600) (by decide))))))))))))))))))))))))))

theorem row2562420 : Covered 2562420 :=
  cover row1288980 (guardCost total2562420 (by decide)) (by decide)

theorem cap5121481 : Cap 5121481 0 :=
  divisorCap (by decide)
    (divStep 1 prime5121481 rfl divOne)

theorem cap5121482 : Cap 5121482 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2560741 rfl divOne))

theorem cap5121483 : Cap 5121483 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1707161 rfl divOne))

theorem cap5121484 : Cap 5121484 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime1280371 rfl divOne))

theorem cap5121485 : Cap 5121485 5 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime367 rfl (divStep 1 prime2791 rfl divOne)))

theorem cap5121486 : Cap 5121486 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime284527 rfl divOne)))

theorem cap5121487 : Cap 5121487 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime29 rfl (divStep 1 prime25229 rfl divOne)))

theorem cap5121488 : Cap 5121488 32 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime19 rfl (divStep 1 prime991 rfl divOne))))

theorem cap5121489 : Cap 5121489 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1707163 rfl divOne))

theorem cap5121490 : Cap 5121490 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime46559 rfl divOne))))

theorem cap5121491 : Cap 5121491 6 :=
  divisorCap (by decide)
    (divStep 1 prime79 rfl (divStep 1 prime241 rfl (divStep 1 prime269 rfl divOne)))

theorem cap5121492 : Cap 5121492 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime173 rfl (divStep 1 prime2467 rfl divOne))))

theorem cap5121493 : Cap 5121493 1 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime393961 rfl divOne))

theorem cap5121494 : Cap 5121494 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime359 rfl (divStep 1 prime1019 rfl divOne))))

theorem cap5121495 : Cap 5121495 25 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime59 rfl (divStep 1 prime643 rfl divOne))))

theorem cap5121496 : Cap 5121496 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime47 rfl (divStep 1 prime53 rfl (divStep 1 prime257 rfl divOne))))

theorem cap5121497 : Cap 5121497 2 :=
  divisorCap (by decide)
    (divStep 1 prime157 rfl (divStep 1 prime32621 rfl divOne))

theorem cap5121498 : Cap 5121498 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime409 rfl (divStep 1 prime2087 rfl divOne))))

theorem total5121480 : Cost 5121480 18 243207 :=
    (stepCost (y:=5121480) cap5121481
    (stepCost (y:=5121481) cap5121482
    (stepCost (y:=5121482) cap5121483
    (stepCost (y:=5121483) cap5121484
    (stepCost (y:=5121484) cap5121485
    (stepCost (y:=5121485) cap5121486
    (stepCost (y:=5121486) cap5121487
    (stepCost (y:=5121487) cap5121488
    (stepCost (y:=5121488) cap5121489
    (stepCost (y:=5121489) cap5121490
    (stepCost (y:=5121490) cap5121491
    (stepCost (y:=5121491) cap5121492
    (stepCost (y:=5121492) cap5121493
    (stepCost (y:=5121493) cap5121494
    (stepCost (y:=5121494) cap5121495
    (stepCost (y:=5121495) cap5121496
    (stepCost (y:=5121496) cap5121497
    (stepCost (y:=5121497) cap5121498
    (tailCost (y:=5121498) (s:=2263) (by decide))))))))))))))))))))

theorem row5121480 : Covered 5121480 :=
  cover row2562420 (guardCost total5121480 (by decide)) (by decide)

theorem cap10242961 : Cap 10242961 0 :=
  divisorCap (by decide)
    (divStep 1 prime10242961 rfl divOne)

theorem cap10242962 : Cap 10242962 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5121481 rfl divOne))

theorem cap10242963 : Cap 10242963 3 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime379369 rfl divOne))

theorem cap10242964 : Cap 10242964 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime2560741 rfl divOne))

theorem cap10242965 : Cap 10242965 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime2048593 rfl divOne))

theorem cap10242966 : Cap 10242966 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1707161 rfl divOne)))

theorem cap10242967 : Cap 10242967 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime757 rfl (divStep 1 prime1933 rfl divOne)))

theorem cap10242968 : Cap 10242968 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime1280371 rfl divOne))

theorem cap10242969 : Cap 10242969 12 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime37 rfl (divStep 1 prime8389 rfl divOne))))

theorem cap10242970 : Cap 10242970 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime367 rfl (divStep 1 prime2791 rfl divOne))))

theorem cap10242971 : Cap 10242971 2 :=
  divisorCap (by decide)
    (divStep 1 prime181 rfl (divStep 1 prime56591 rfl divOne))

theorem cap10242972 : Cap 10242972 9 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime284527 rfl divOne)))

theorem cap10242973 : Cap 10242973 5 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime499 rfl (divStep 1 prime1579 rfl divOne)))

theorem cap10242974 : Cap 10242974 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime29 rfl (divStep 1 prime25229 rfl divOne))))

theorem cap10242975 : Cap 10242975 6 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime136573 rfl divOne)))

theorem cap10242976 : Cap 10242976 39 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime19 rfl (divStep 1 prime991 rfl divOne))))

theorem cap10242977 : Cap 10242977 0 :=
  divisorCap (by decide)
    (divStep 1 prime10242977 rfl divOne)

theorem cap10242978 : Cap 10242978 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1707163 rfl divOne)))

theorem cap10242979 : Cap 10242979 0 :=
  divisorCap (by decide)
    (divStep 1 prime10242979 rfl divOne)

theorem total10242960 : Cost 10242960 19 487844 :=
    (stepCost (y:=10242960) cap10242961
    (stepCost (y:=10242961) cap10242962
    (stepCost (y:=10242962) cap10242963
    (stepCost (y:=10242963) cap10242964
    (stepCost (y:=10242964) cap10242965
    (stepCost (y:=10242965) cap10242966
    (stepCost (y:=10242966) cap10242967
    (stepCost (y:=10242967) cap10242968
    (stepCost (y:=10242968) cap10242969
    (stepCost (y:=10242969) cap10242970
    (stepCost (y:=10242970) cap10242971
    (stepCost (y:=10242971) cap10242972
    (stepCost (y:=10242972) cap10242973
    (stepCost (y:=10242973) cap10242974
    (stepCost (y:=10242974) cap10242975
    (stepCost (y:=10242975) cap10242976
    (stepCost (y:=10242976) cap10242977
    (stepCost (y:=10242977) cap10242978
    (stepCost (y:=10242978) cap10242979
    (tailCost (y:=10242979) (s:=3200) (by decide)))))))))))))))))))))

theorem row10242960 : Covered 10242960 :=
  cover row5121480 (guardCost total10242960 (by decide)) (by decide)

theorem cap20254657 : Cap 20254657 0 :=
  divisorCap (by decide)
    (divStep 1 prime20254657 rfl divOne)

theorem cap20254658 : Cap 20254658 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10127329 rfl divOne))

theorem cap20254659 : Cap 20254659 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime6751553 rfl divOne))

theorem cap20254660 : Cap 20254660 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime1012733 rfl divOne)))

theorem cap20254661 : Cap 20254661 1 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime2893523 rfl divOne))

theorem cap20254662 : Cap 20254662 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime1125259 rfl divOne)))

theorem cap20254663 : Cap 20254663 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime139 rfl (divStep 1 prime1019 rfl divOne))))

theorem cap20254664 : Cap 20254664 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime2531833 rfl divOne))

theorem cap20254665 : Cap 20254665 10 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime71069 rfl divOne))))

theorem cap20254666 : Cap 20254666 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1009 rfl (divStep 1 prime10037 rfl divOne)))

theorem cap20254667 : Cap 20254667 13 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime71 rfl (divStep 1 prime97 rfl (divStep 1 prime173 rfl divOne))))

theorem cap20254668 : Cap 20254668 13 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime241127 rfl divOne))))

theorem cap20254669 : Cap 20254669 0 :=
  divisorCap (by decide)
    (divStep 1 prime20254669 rfl divOne)

theorem cap20254670 : Cap 20254670 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime2025467 rfl divOne)))

theorem cap20254671 : Cap 20254671 3 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime750173 rfl divOne))

theorem cap20254672 : Cap 20254672 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime107 rfl (divStep 1 prime11831 rfl divOne)))

theorem cap20254673 : Cap 20254673 1 :=
  divisorCap (by decide)
    (divStep 1 prime29 rfl (divStep 1 prime698437 rfl divOne))

theorem cap20254674 : Cap 20254674 40 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 2 prime11 rfl (divStep 1 prime23 rfl (divStep 1 prime1213 rfl divOne)))))

theorem cap20254675 : Cap 20254675 7 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime115741 rfl divOne)))

theorem cap20254676 : Cap 20254676 6 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime389513 rfl divOne)))

theorem cap20254677 : Cap 20254677 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime43 rfl (divStep 1 prime157013 rfl divOne)))

theorem cap20254678 : Cap 20254678 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10127339 rfl divOne))

theorem cap20254679 : Cap 20254679 0 :=
  divisorCap (by decide)
    (divStep 1 prime20254679 rfl divOne)

theorem cap20254680 : Cap 20254680 32 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime56263 rfl divOne))))

theorem total20254656 : Cost 20254656 24 15728442 :=
    (stepCost (y:=20254656) cap20254657
    (stepCost (y:=20254657) cap20254658
    (stepCost (y:=20254658) cap20254659
    (stepCost (y:=20254659) cap20254660
    (stepCost (y:=20254660) cap20254661
    (stepCost (y:=20254661) cap20254662
    (stepCost (y:=20254662) cap20254663
    (stepCost (y:=20254663) cap20254664
    (stepCost (y:=20254664) cap20254665
    (stepCost (y:=20254665) cap20254666
    (stepCost (y:=20254666) cap20254667
    (stepCost (y:=20254667) cap20254668
    (stepCost (y:=20254668) cap20254669
    (stepCost (y:=20254669) cap20254670
    (stepCost (y:=20254670) cap20254671
    (stepCost (y:=20254671) cap20254672
    (stepCost (y:=20254672) cap20254673
    (stepCost (y:=20254673) cap20254674
    (stepCost (y:=20254674) cap20254675
    (stepCost (y:=20254675) cap20254676
    (stepCost (y:=20254676) cap20254677
    (stepCost (y:=20254677) cap20254678
    (stepCost (y:=20254678) cap20254679
    (stepCost (y:=20254679) cap20254680
    (tailCost (y:=20254680) (s:=4500) (by decide))))))))))))))))))))))))))

theorem row20254656 : Covered 20254656 :=
  cover row10242960 (guardCost total20254656 (by decide)) (by decide)

theorem cap40076821 : Cap 40076821 0 :=
  divisorCap (by decide)
    (divStep 1 prime40076821 rfl divOne)

theorem cap40076822 : Cap 40076822 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime20038411 rfl divOne))

theorem cap40076823 : Cap 40076823 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime13358941 rfl divOne))

theorem cap40076824 : Cap 40076824 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime5009603 rfl divOne))

theorem cap40076825 : Cap 40076825 2 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime1603073 rfl divOne))

theorem cap40076826 : Cap 40076826 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime6679471 rfl divOne)))

theorem cap40076827 : Cap 40076827 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime167 rfl (divStep 1 prime34283 rfl divOne)))

theorem cap40076828 : Cap 40076828 18 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime149 rfl (divStep 1 prime6113 rfl divOne))))

theorem cap40076829 : Cap 40076829 18 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 2 prime13 rfl (divStep 1 prime8783 rfl divOne)))

theorem cap40076830 : Cap 40076830 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime131 rfl (divStep 1 prime30593 rfl divOne))))

theorem cap40076831 : Cap 40076831 1 :=
  divisorCap (by decide)
    (divStep 1 prime31 rfl (divStep 1 prime1292801 rfl divOne))

theorem cap40076832 : Cap 40076832 37 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime229 rfl (divStep 1 prime1823 rfl divOne))))

theorem cap40076833 : Cap 40076833 12 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime23 rfl (divStep 1 prime293 rfl (divStep 1 prime313 rfl divOne))))

theorem cap40076834 : Cap 40076834 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime173 rfl (divStep 1 prime16547 rfl divOne))))

theorem cap40076835 : Cap 40076835 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime271 rfl (divStep 1 prime9859 rfl divOne))))

theorem cap40076836 : Cap 40076836 8 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime193 rfl (divStep 1 prime51913 rfl divOne)))

theorem cap40076837 : Cap 40076837 5 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime257 rfl (divStep 1 prime9173 rfl divOne)))

theorem cap40076838 : Cap 40076838 17 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime587 rfl (divStep 1 prime3793 rfl divOne))))

theorem cap40076839 : Cap 40076839 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime181 rfl (divStep 1 prime20129 rfl divOne)))

theorem total40076820 : Cost 40076820 19 452741 :=
    (stepCost (y:=40076820) cap40076821
    (stepCost (y:=40076821) cap40076822
    (stepCost (y:=40076822) cap40076823
    (stepCost (y:=40076823) cap40076824
    (stepCost (y:=40076824) cap40076825
    (stepCost (y:=40076825) cap40076826
    (stepCost (y:=40076826) cap40076827
    (stepCost (y:=40076827) cap40076828
    (stepCost (y:=40076828) cap40076829
    (stepCost (y:=40076829) cap40076830
    (stepCost (y:=40076830) cap40076831
    (stepCost (y:=40076831) cap40076832
    (stepCost (y:=40076832) cap40076833
    (stepCost (y:=40076833) cap40076834
    (stepCost (y:=40076834) cap40076835
    (stepCost (y:=40076835) cap40076836
    (stepCost (y:=40076836) cap40076837
    (stepCost (y:=40076837) cap40076838
    (stepCost (y:=40076838) cap40076839
    (tailCost (y:=40076839) (s:=6330) (by decide)))))))))))))))))))))

theorem row40076820 : Covered 40076820 :=
  cover row20254656 (guardCost total40076820 (by decide)) (by decide)

theorem cap79825321 : Cap 79825321 0 :=
  divisorCap (by decide)
    (divStep 1 prime79825321 rfl divOne)

theorem cap79825322 : Cap 79825322 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime39912661 rfl divOne))

theorem cap79825323 : Cap 79825323 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime26608441 rfl divOne))

theorem cap79825324 : Cap 79825324 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime19956331 rfl divOne))

theorem cap79825325 : Cap 79825325 2 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime3193013 rfl divOne))

theorem cap79825326 : Cap 79825326 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime1900603 rfl divOne))))

theorem cap79825327 : Cap 79825327 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime727 rfl (divStep 1 prime5779 rfl divOne)))

theorem cap79825328 : Cap 79825328 12 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime453553 rfl divOne)))

theorem cap79825329 : Cap 79825329 20 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime43 rfl (divStep 1 prime313 rfl (divStep 1 prime659 rfl divOne))))

theorem cap79825330 : Cap 79825330 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime614041 rfl divOne))))

theorem cap79825331 : Cap 79825331 2 :=
  divisorCap (by decide)
    (divStep 1 prime1039 rfl (divStep 1 prime76829 rfl divOne))

theorem cap79825332 : Cap 79825332 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime61 rfl (divStep 1 prime167 rfl (divStep 1 prime653 rfl divOne)))))

theorem cap79825333 : Cap 79825333 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime83 rfl (divStep 1 prime137393 rfl divOne)))

theorem cap79825334 : Cap 79825334 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime233 rfl (divStep 1 prime171299 rfl divOne)))

theorem cap79825335 : Cap 79825335 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime5321689 rfl divOne)))

theorem cap79825336 : Cap 79825336 10 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime586951 rfl divOne)))

theorem cap79825337 : Cap 79825337 2 :=
  divisorCap (by decide)
    (divStep 1 prime139 rfl (divStep 1 prime574283 rfl divOne))

theorem cap79825338 : Cap 79825338 32 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 4 prime3 rfl (divStep 1 prime163 rfl (divStep 1 prime3023 rfl divOne))))

theorem cap79825339 : Cap 79825339 1 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime7256849 rfl divOne))

theorem total79825320 : Cost 79825320 19 454907 :=
    (stepCost (y:=79825320) cap79825321
    (stepCost (y:=79825321) cap79825322
    (stepCost (y:=79825322) cap79825323
    (stepCost (y:=79825323) cap79825324
    (stepCost (y:=79825324) cap79825325
    (stepCost (y:=79825325) cap79825326
    (stepCost (y:=79825326) cap79825327
    (stepCost (y:=79825327) cap79825328
    (stepCost (y:=79825328) cap79825329
    (stepCost (y:=79825329) cap79825330
    (stepCost (y:=79825330) cap79825331
    (stepCost (y:=79825331) cap79825332
    (stepCost (y:=79825332) cap79825333
    (stepCost (y:=79825333) cap79825334
    (stepCost (y:=79825334) cap79825335
    (stepCost (y:=79825335) cap79825336
    (stepCost (y:=79825336) cap79825337
    (stepCost (y:=79825337) cap79825338
    (stepCost (y:=79825338) cap79825339
    (tailCost (y:=79825339) (s:=8934) (by decide)))))))))))))))))))))

theorem row79825320 : Covered 79825320 :=
  cover row40076820 (guardCost total79825320 (by decide)) (by decide)

theorem cap159106081 : Cap 159106081 0 :=
  divisorCap (by decide)
    (divStep 1 prime159106081 rfl divOne)

theorem cap159106082 : Cap 159106082 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime79553041 rfl divOne))

theorem cap159106083 : Cap 159106083 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime53035361 rfl divOne))

theorem cap159106084 : Cap 159106084 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime39776521 rfl divOne))

theorem cap159106085 : Cap 159106085 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime31821217 rfl divOne))

theorem cap159106086 : Cap 159106086 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime2946409 rfl divOne)))

theorem cap159106087 : Cap 159106087 9 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime397 rfl (divStep 1 prime8179 rfl divOne)))

theorem cap159106088 : Cap 159106088 10 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime864707 rfl divOne)))

theorem cap159106089 : Cap 159106089 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime53035363 rfl divOne))

theorem cap159106090 : Cap 159106090 23 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime111263 rfl divOne)))))

theorem cap159106091 : Cap 159106091 0 :=
  divisorCap (by decide)
    (divStep 1 prime159106091 rfl divOne)

theorem cap159106092 : Cap 159106092 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime47 rfl (divStep 1 prime282103 rfl divOne))))

theorem cap159106093 : Cap 159106093 13 :=
  divisorCap (by decide)
    (divStep 1 prime29 rfl (divStep 1 prime97 rfl (divStep 1 prime163 rfl (divStep 1 prime347 rfl divOne))))

theorem cap159106094 : Cap 159106094 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime668513 rfl divOne))))

theorem cap159106095 : Cap 159106095 41 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime379 rfl (divStep 1 prime491 rfl divOne)))))

theorem cap159106096 : Cap 159106096 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime1901 rfl (divStep 1 prime5231 rfl divOne)))

theorem cap159106097 : Cap 159106097 0 :=
  divisorCap (by decide)
    (divStep 1 prime159106097 rfl divOne)

theorem cap159106098 : Cap 159106098 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1871 rfl (divStep 1 prime14173 rfl divOne))))

theorem cap159106099 : Cap 159106099 2 :=
  divisorCap (by decide)
    (divStep 1 prime5087 rfl (divStep 1 prime31277 rfl divOne))

theorem total159106080 : Cost 159106080 19 443560 :=
    (stepCost (y:=159106080) cap159106081
    (stepCost (y:=159106081) cap159106082
    (stepCost (y:=159106082) cap159106083
    (stepCost (y:=159106083) cap159106084
    (stepCost (y:=159106084) cap159106085
    (stepCost (y:=159106085) cap159106086
    (stepCost (y:=159106086) cap159106087
    (stepCost (y:=159106087) cap159106088
    (stepCost (y:=159106088) cap159106089
    (stepCost (y:=159106089) cap159106090
    (stepCost (y:=159106090) cap159106091
    (stepCost (y:=159106091) cap159106092
    (stepCost (y:=159106092) cap159106093
    (stepCost (y:=159106093) cap159106094
    (stepCost (y:=159106094) cap159106095
    (stepCost (y:=159106095) cap159106096
    (stepCost (y:=159106096) cap159106097
    (stepCost (y:=159106097) cap159106098
    (stepCost (y:=159106098) cap159106099
    (tailCost (y:=159106099) (s:=12613) (by decide)))))))))))))))))))))

theorem row159106080 : Covered 159106080 :=
  cover row79825320 (guardCost total159106080 (by decide)) (by decide)

theorem cap318203761 : Cap 318203761 0 :=
  divisorCap (by decide)
    (divStep 1 prime318203761 rfl divOne)

theorem cap318203762 : Cap 318203762 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime159101881 rfl divOne))

theorem cap318203763 : Cap 318203763 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime106067921 rfl divOne))

theorem cap318203764 : Cap 318203764 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime79550941 rfl divOne))

theorem cap318203765 : Cap 318203765 4 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime5785523 rfl divOne)))

theorem cap318203766 : Cap 318203766 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime17677987 rfl divOne)))

theorem cap318203767 : Cap 318203767 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime1489 rfl (divStep 1 prime30529 rfl divOne)))

theorem cap318203768 : Cap 318203768 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3331 rfl (divStep 1 prime11941 rfl divOne)))

theorem cap318203769 : Cap 318203769 12 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime107 rfl (divStep 1 prime76253 rfl divOne))))

theorem cap318203770 : Cap 318203770 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime67 rfl (divStep 1 prime474931 rfl divOne))))

theorem cap318203771 : Cap 318203771 6 :=
  divisorCap (by decide)
    (divStep 1 prime47 rfl (divStep 1 prime103 rfl (divStep 1 prime65731 rfl divOne)))

theorem cap318203772 : Cap 318203772 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime26516981 rfl divOne)))

theorem cap318203773 : Cap 318203773 4 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime19 rfl (divStep 1 prime985151 rfl divOne)))

theorem cap318203774 : Cap 318203774 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime37 rfl (divStep 1 prime614293 rfl divOne))))

theorem cap318203775 : Cap 318203775 40 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime599 rfl (divStep 1 prime787 rfl divOne))))

theorem cap318203776 : Cap 318203776 54 :=
  divisorCap (by decide)
    (divStep 7 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime29 rfl (divStep 1 prime7793 rfl divOne))))

theorem cap318203777 : Cap 318203777 0 :=
  divisorCap (by decide)
    (divStep 1 prime318203777 rfl divOne)

theorem cap318203778 : Cap 318203778 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime1163 rfl (divStep 1 prime1471 rfl divOne)))))

theorem cap318203779 : Cap 318203779 6 :=
  divisorCap (by decide)
    (divStep 1 prime257 rfl (divStep 1 prime761 rfl (divStep 1 prime1627 rfl divOne)))

theorem cap318203780 : Cap 318203780 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime2411 rfl (divStep 1 prime6599 rfl divOne))))

theorem total318203760 : Cost 318203760 20 902663 :=
    (stepCost (y:=318203760) cap318203761
    (stepCost (y:=318203761) cap318203762
    (stepCost (y:=318203762) cap318203763
    (stepCost (y:=318203763) cap318203764
    (stepCost (y:=318203764) cap318203765
    (stepCost (y:=318203765) cap318203766
    (stepCost (y:=318203766) cap318203767
    (stepCost (y:=318203767) cap318203768
    (stepCost (y:=318203768) cap318203769
    (stepCost (y:=318203769) cap318203770
    (stepCost (y:=318203770) cap318203771
    (stepCost (y:=318203771) cap318203772
    (stepCost (y:=318203772) cap318203773
    (stepCost (y:=318203773) cap318203774
    (stepCost (y:=318203774) cap318203775
    (stepCost (y:=318203775) cap318203776
    (stepCost (y:=318203776) cap318203777
    (stepCost (y:=318203777) cap318203778
    (stepCost (y:=318203778) cap318203779
    (stepCost (y:=318203779) cap318203780
    (tailCost (y:=318203780) (s:=17838) (by decide))))))))))))))))))))))

theorem row318203760 : Covered 318203760 :=
  cover row159106080 (guardCost total318203760 (by decide)) (by decide)

theorem cap633894241 : Cap 633894241 0 :=
  divisorCap (by decide)
    (divStep 1 prime633894241 rfl divOne)

theorem cap633894242 : Cap 633894242 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime316947121 rfl divOne))

theorem cap633894243 : Cap 633894243 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime211298081 rfl divOne))

theorem cap633894244 : Cap 633894244 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime158473561 rfl divOne))

theorem cap633894245 : Cap 633894245 4 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime6672571 rfl divOne)))

theorem cap633894246 : Cap 633894246 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime35216347 rfl divOne)))

theorem cap633894247 : Cap 633894247 13 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime283 rfl (divStep 1 prime433 rfl (divStep 1 prime739 rfl divOne))))

theorem cap633894248 : Cap 633894248 25 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime71 rfl (divStep 1 prime85847 rfl divOne))))

theorem cap633894249 : Cap 633894249 28 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime37 rfl (divStep 1 prime61 rfl (divStep 1 prime5507 rfl divOne)))))

theorem cap633894250 : Cap 633894250 24 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime230507 rfl divOne))))

theorem cap633894251 : Cap 633894251 2 :=
  divisorCap (by decide)
    (divStep 1 prime157 rfl (divStep 1 prime4037543 rfl divOne))

theorem cap633894252 : Cap 633894252 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1033 rfl (divStep 1 prime51137 rfl divOne))))

theorem cap633894253 : Cap 633894253 2 :=
  divisorCap (by decide)
    (divStep 1 prime1319 rfl (divStep 1 prime480587 rfl divOne))

theorem cap633894254 : Cap 633894254 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime45278161 rfl divOne)))

theorem cap633894255 : Cap 633894255 13 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime1565171 rfl divOne)))

theorem cap633894256 : Cap 633894256 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime587 rfl (divStep 1 prime67493 rfl divOne)))

theorem cap633894257 : Cap 633894257 6 :=
  divisorCap (by decide)
    (divStep 1 prime53 rfl (divStep 1 prime491 rfl (divStep 1 prime24359 rfl divOne)))

theorem cap633894258 : Cap 633894258 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime167 rfl (divStep 1 prime632629 rfl divOne))))

theorem cap633894259 : Cap 633894259 2 :=
  divisorCap (by decide)
    (divStep 1 prime73 rfl (divStep 1 prime8683483 rfl divOne))

theorem cap633894260 : Cap 633894260 16 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime23 rfl (divStep 1 prime1378031 rfl divOne))))

theorem cap633894261 : Cap 633894261 57 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime43 rfl (divStep 1 prime4909 rfl divOne))))))

theorem cap633894262 : Cap 633894262 12 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime31 rfl (divStep 1 prime79 rfl (divStep 1 prime129419 rfl divOne))))

theorem cap633894263 : Cap 633894263 0 :=
  divisorCap (by decide)
    (divStep 1 prime633894263 rfl divOne)

theorem cap633894264 : Cap 633894264 84 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime19 rfl (divStep 1 prime47 rfl (divStep 1 prime9859 rfl divOne)))))

theorem total633894240 : Cost 633894240 24 16605700 :=
    (stepCost (y:=633894240) cap633894241
    (stepCost (y:=633894241) cap633894242
    (stepCost (y:=633894242) cap633894243
    (stepCost (y:=633894243) cap633894244
    (stepCost (y:=633894244) cap633894245
    (stepCost (y:=633894245) cap633894246
    (stepCost (y:=633894246) cap633894247
    (stepCost (y:=633894247) cap633894248
    (stepCost (y:=633894248) cap633894249
    (stepCost (y:=633894249) cap633894250
    (stepCost (y:=633894250) cap633894251
    (stepCost (y:=633894251) cap633894252
    (stepCost (y:=633894252) cap633894253
    (stepCost (y:=633894253) cap633894254
    (stepCost (y:=633894254) cap633894255
    (stepCost (y:=633894255) cap633894256
    (stepCost (y:=633894256) cap633894257
    (stepCost (y:=633894257) cap633894258
    (stepCost (y:=633894258) cap633894259
    (stepCost (y:=633894259) cap633894260
    (stepCost (y:=633894260) cap633894261
    (stepCost (y:=633894261) cap633894262
    (stepCost (y:=633894262) cap633894263
    (stepCost (y:=633894263) cap633894264
    (tailCost (y:=633894264) (s:=25177) (by decide))))))))))))))))))))))))))

theorem row633894240 : Covered 633894240 :=
  cover row318203760 (guardCost total633894240 (by decide)) (by decide)

theorem cap1266855241 : Cap 1266855241 0 :=
  divisorCap (by decide)
    (divStep 1 prime1266855241 rfl divOne)

theorem cap1266855242 : Cap 1266855242 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime633427621 rfl divOne))

theorem cap1266855243 : Cap 1266855243 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime422285081 rfl divOne))

theorem cap1266855244 : Cap 1266855244 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime316713811 rfl divOne))

theorem cap1266855245 : Cap 1266855245 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime253371049 rfl divOne))

theorem cap1266855246 : Cap 1266855246 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime70380847 rfl divOne)))

theorem cap1266855247 : Cap 1266855247 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime37 rfl (divStep 1 prime4891333 rfl divOne)))

theorem cap1266855248 : Cap 1266855248 13 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime4167287 rfl divOne)))

theorem cap1266855249 : Cap 1266855249 58 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime17 rfl (divStep 1 prime23 rfl (divStep 1 prime47 rfl (divStep 1 prime2089 rfl divOne))))))

theorem cap1266855250 : Cap 1266855250 58 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime5 rfl (divStep 1 prime43 rfl (divStep 1 prime191 rfl (divStep 1 prime617 rfl divOne)))))

theorem cap1266855251 : Cap 1266855251 6 :=
  divisorCap (by decide)
    (divStep 1 prime229 rfl (divStep 1 prime233 rfl (divStep 1 prime23743 rfl divOne)))

theorem cap1266855252 : Cap 1266855252 15 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime8120867 rfl divOne))))

theorem cap1266855253 : Cap 1266855253 2 :=
  divisorCap (by decide)
    (divStep 1 prime1567 rfl (divStep 1 prime808459 rfl divOne))

theorem cap1266855254 : Cap 1266855254 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime379 rfl (divStep 1 prime238759 rfl divOne))))

theorem cap1266855255 : Cap 1266855255 25 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime1301 rfl (divStep 1 prime7213 rfl divOne))))

theorem cap1266855256 : Cap 1266855256 10 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime5460583 rfl divOne)))

theorem cap1266855257 : Cap 1266855257 2 :=
  divisorCap (by decide)
    (divStep 1 prime59 rfl (divStep 1 prime21472123 rfl divOne))

theorem cap1266855258 : Cap 1266855258 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime14341 rfl (divStep 1 prime14723 rfl divOne))))

theorem cap1266855259 : Cap 1266855259 2 :=
  divisorCap (by decide)
    (divStep 1 prime61 rfl (divStep 1 prime20768119 rfl divOne))

theorem cap1266855260 : Cap 1266855260 15 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime5758433 rfl divOne))))

theorem cap1266855261 : Cap 1266855261 7 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime8618063 rfl divOne)))

theorem total1266855240 : Cost 1266855240 21 1911739 :=
    (stepCost (y:=1266855240) cap1266855241
    (stepCost (y:=1266855241) cap1266855242
    (stepCost (y:=1266855242) cap1266855243
    (stepCost (y:=1266855243) cap1266855244
    (stepCost (y:=1266855244) cap1266855245
    (stepCost (y:=1266855245) cap1266855246
    (stepCost (y:=1266855246) cap1266855247
    (stepCost (y:=1266855247) cap1266855248
    (stepCost (y:=1266855248) cap1266855249
    (stepCost (y:=1266855249) cap1266855250
    (stepCost (y:=1266855250) cap1266855251
    (stepCost (y:=1266855251) cap1266855252
    (stepCost (y:=1266855252) cap1266855253
    (stepCost (y:=1266855253) cap1266855254
    (stepCost (y:=1266855254) cap1266855255
    (stepCost (y:=1266855255) cap1266855256
    (stepCost (y:=1266855256) cap1266855257
    (stepCost (y:=1266855257) cap1266855258
    (stepCost (y:=1266855258) cap1266855259
    (stepCost (y:=1266855259) cap1266855260
    (stepCost (y:=1266855260) cap1266855261
    (tailCost (y:=1266855261) (s:=35592) (by decide)))))))))))))))))))))))

theorem row1266855240 : Covered 1266855240 :=
  cover row633894240 (guardCost total1266855240 (by decide)) (by decide)

theorem cap2530190281 : Cap 2530190281 0 :=
  divisorCap (by decide)
    (divStep 1 prime2530190281 rfl divOne)

theorem cap2530190282 : Cap 2530190282 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1265095141 rfl divOne))

theorem cap2530190283 : Cap 2530190283 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime843396761 rfl divOne))

theorem cap2530190284 : Cap 2530190284 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime632547571 rfl divOne))

theorem cap2530190285 : Cap 2530190285 4 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime72291151 rfl divOne)))

theorem cap2530190286 : Cap 2530190286 15 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime10812779 rfl divOne))))

theorem cap2530190287 : Cap 2530190287 2 :=
  divisorCap (by decide)
    (divStep 1 prime23911 rfl (divStep 1 prime105817 rfl divOne))

theorem cap2530190288 : Cap 2530190288 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime158136893 rfl divOne))

theorem cap2530190289 : Cap 2530190289 27 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime29 rfl (divStep 1 prime101 rfl (divStep 1 prime26177 rfl divOne)))))

theorem cap2530190290 : Cap 2530190290 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime13316791 rfl divOne))))

theorem cap2530190291 : Cap 2530190291 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime148834723 rfl divOne))

theorem cap2530190292 : Cap 2530190292 85 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime47 rfl (divStep 1 prime97 rfl (divStep 1 prime6607 rfl divOne))))))

theorem cap2530190293 : Cap 2530190293 6 :=
  divisorCap (by decide)
    (divStep 1 prime71 rfl (divStep 1 prime73 rfl (divStep 1 prime488171 rfl divOne)))

theorem cap2530190294 : Cap 2530190294 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10433 rfl (divStep 1 prime121259 rfl divOne)))

theorem cap2530190295 : Cap 2530190295 18 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime109 rfl (divStep 1 prime515839 rfl divOne))))

theorem cap2530190296 : Cap 2530190296 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime373 rfl (divStep 1 prime847919 rfl divOne)))

theorem cap2530190297 : Cap 2530190297 2 :=
  divisorCap (by decide)
    (divStep 1 prime277 rfl (divStep 1 prime9134261 rfl divOne))

theorem cap2530190298 : Cap 2530190298 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime421698383 rfl divOne)))

theorem cap2530190299 : Cap 2530190299 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime27804289 rfl divOne)))

theorem cap2530190300 : Cap 2530190300 26 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime2300173 rfl divOne))))

theorem cap2530190301 : Cap 2530190301 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime659 rfl (divStep 1 prime1279813 rfl divOne)))

theorem cap2530190302 : Cap 2530190302 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime31 rfl (divStep 1 prime1774327 rfl divOne))))

theorem cap2530190303 : Cap 2530190303 6 :=
  divisorCap (by decide)
    (divStep 1 prime383 rfl (divStep 1 prime761 rfl (divStep 1 prime8681 rfl divOne)))

theorem cap2530190304 : Cap 2530190304 34 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime2928461 rfl divOne)))

theorem total2530190280 : Cost 2530190280 24 16478304 :=
    (stepCost (y:=2530190280) cap2530190281
    (stepCost (y:=2530190281) cap2530190282
    (stepCost (y:=2530190282) cap2530190283
    (stepCost (y:=2530190283) cap2530190284
    (stepCost (y:=2530190284) cap2530190285
    (stepCost (y:=2530190285) cap2530190286
    (stepCost (y:=2530190286) cap2530190287
    (stepCost (y:=2530190287) cap2530190288
    (stepCost (y:=2530190288) cap2530190289
    (stepCost (y:=2530190289) cap2530190290
    (stepCost (y:=2530190290) cap2530190291
    (stepCost (y:=2530190291) cap2530190292
    (stepCost (y:=2530190292) cap2530190293
    (stepCost (y:=2530190293) cap2530190294
    (stepCost (y:=2530190294) cap2530190295
    (stepCost (y:=2530190295) cap2530190296
    (stepCost (y:=2530190296) cap2530190297
    (stepCost (y:=2530190297) cap2530190298
    (stepCost (y:=2530190298) cap2530190299
    (stepCost (y:=2530190299) cap2530190300
    (stepCost (y:=2530190300) cap2530190301
    (stepCost (y:=2530190301) cap2530190302
    (stepCost (y:=2530190302) cap2530190303
    (stepCost (y:=2530190303) cap2530190304
    (tailCost (y:=2530190304) (s:=50300) (by decide))))))))))))))))))))))))))

theorem row2530190280 : Covered 2530190280 :=
  cover row1266855240 (guardCost total2530190280 (by decide)) (by decide)

theorem cap5057500801 : Cap 5057500801 0 :=
  divisorCap (by decide)
    (divStep 1 prime5057500801 rfl divOne)

theorem cap5057500802 : Cap 5057500802 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2528750401 rfl divOne))

theorem cap5057500803 : Cap 5057500803 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1685833601 rfl divOne))

theorem cap5057500804 : Cap 5057500804 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime1264375201 rfl divOne))

theorem cap5057500805 : Cap 5057500805 4 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime144500023 rfl divOne)))

theorem cap5057500806 : Cap 5057500806 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime280972267 rfl divOne)))

theorem cap5057500807 : Cap 5057500807 21 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 2 prime37 rfl (divStep 1 prime127 rfl (divStep 1 prime1531 rfl divOne))))

theorem cap5057500808 : Cap 5057500808 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime307 rfl (divStep 1 prime2059243 rfl divOne)))

theorem cap5057500809 : Cap 5057500809 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime73 rfl (divStep 1 prime2027 rfl (divStep 1 prime11393 rfl divOne))))

theorem cap5057500810 : Cap 5057500810 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime109 rfl (divStep 1 prime4639909 rfl divOne))))

theorem cap5057500811 : Cap 5057500811 1 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime459772801 rfl divOne))

theorem cap5057500812 : Cap 5057500812 83 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime167 rfl (divStep 1 prime27733 rfl divOne))))))

theorem cap5057500813 : Cap 5057500813 0 :=
  divisorCap (by decide)
    (divStep 1 prime5057500813 rfl divOne)

theorem cap5057500814 : Cap 5057500814 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime43 rfl (divStep 1 prime359 rfl (divStep 1 prime163811 rfl divOne))))

theorem cap5057500815 : Cap 5057500815 9 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime37462969 rfl divOne)))

theorem cap5057500816 : Cap 5057500816 13 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime18593753 rfl divOne)))

theorem cap5057500817 : Cap 5057500817 6 :=
  divisorCap (by decide)
    (divStep 1 prime157 rfl (divStep 1 prime439 rfl (divStep 1 prime73379 rfl divOne)))

theorem cap5057500818 : Cap 5057500818 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1039 rfl (divStep 1 prime811277 rfl divOne))))

theorem cap5057500819 : Cap 5057500819 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime491 rfl (divStep 1 prime1471487 rfl divOne)))

theorem cap5057500820 : Cap 5057500820 39 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime23 rfl (divStep 1 prime29 rfl (divStep 1 prime379123 rfl divOne)))))

theorem cap5057500821 : Cap 5057500821 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime197 rfl (divStep 1 prime8557531 rfl divOne)))

theorem cap5057500822 : Cap 5057500822 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime139 rfl (divStep 1 prime883 rfl (divStep 1 prime1873 rfl divOne)))))

theorem cap5057500823 : Cap 5057500823 2 :=
  divisorCap (by decide)
    (divStep 1 prime199 rfl (divStep 1 prime25414577 rfl divOne))

theorem cap5057500824 : Cap 5057500824 13 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime70243067 rfl divOne)))

theorem cap5057500825 : Cap 5057500825 7 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime15561541 rfl divOne)))

theorem cap5057500826 : Cap 5057500826 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime19 rfl (divStep 1 prime71 rfl (divStep 1 prime267791 rfl divOne)))))

theorem cap5057500827 : Cap 5057500827 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime59 rfl (divStep 1 prime4057 rfl (divStep 1 prime7043 rfl divOne))))

theorem cap5057500828 : Cap 5057500828 31 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime31 rfl (divStep 1 prime89 rfl (divStep 1 prime14783 rfl divOne))))

theorem cap5057500829 : Cap 5057500829 6 :=
  divisorCap (by decide)
    (divStep 1 prime67 rfl (divStep 1 prime383 rfl (divStep 1 prime197089 rfl divOne)))

theorem total5057500800 : Cost 5057500800 29 520076278 :=
    (stepCost (y:=5057500800) cap5057500801
    (stepCost (y:=5057500801) cap5057500802
    (stepCost (y:=5057500802) cap5057500803
    (stepCost (y:=5057500803) cap5057500804
    (stepCost (y:=5057500804) cap5057500805
    (stepCost (y:=5057500805) cap5057500806
    (stepCost (y:=5057500806) cap5057500807
    (stepCost (y:=5057500807) cap5057500808
    (stepCost (y:=5057500808) cap5057500809
    (stepCost (y:=5057500809) cap5057500810
    (stepCost (y:=5057500810) cap5057500811
    (stepCost (y:=5057500811) cap5057500812
    (stepCost (y:=5057500812) cap5057500813
    (stepCost (y:=5057500813) cap5057500814
    (stepCost (y:=5057500814) cap5057500815
    (stepCost (y:=5057500815) cap5057500816
    (stepCost (y:=5057500816) cap5057500817
    (stepCost (y:=5057500817) cap5057500818
    (stepCost (y:=5057500818) cap5057500819
    (stepCost (y:=5057500819) cap5057500820
    (stepCost (y:=5057500820) cap5057500821
    (stepCost (y:=5057500821) cap5057500822
    (stepCost (y:=5057500822) cap5057500823
    (stepCost (y:=5057500823) cap5057500824
    (stepCost (y:=5057500824) cap5057500825
    (stepCost (y:=5057500825) cap5057500826
    (stepCost (y:=5057500826) cap5057500827
    (stepCost (y:=5057500827) cap5057500828
    (stepCost (y:=5057500828) cap5057500829
    (tailCost (y:=5057500829) (s:=71116) (by decide)))))))))))))))))))))))))))))))

theorem row5057500800 : Covered 5057500800 :=
  cover row2530190280 (guardCost total5057500800 (by decide)) (by decide)

theorem cap10113732721 : Cap 10113732721 0 :=
  divisorCap (by decide)
    (divStep 1 prime10113732721 rfl divOne)

theorem cap10113732722 : Cap 10113732722 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5056866361 rfl divOne))

theorem cap10113732723 : Cap 10113732723 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime3371244241 rfl divOne))

theorem cap10113732724 : Cap 10113732724 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime2528433181 rfl divOne))

theorem cap10113732725 : Cap 10113732725 2 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime404549309 rfl divOne))

theorem cap10113732726 : Cap 10113732726 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime17911 rfl (divStep 1 prime94111 rfl divOne))))

theorem cap10113732727 : Cap 10113732727 1 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime1444818961 rfl divOne))

theorem cap10113732728 : Cap 10113732728 41 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime11 rfl (divStep 1 prime41 rfl (divStep 1 prime254831 rfl divOne))))

theorem cap10113732729 : Cap 10113732729 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime1123748081 rfl divOne))

theorem cap10113732730 : Cap 10113732730 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime23 rfl (divStep 1 prime1291 rfl (divStep 1 prime34061 rfl divOne)))))

theorem cap10113732731 : Cap 10113732731 0 :=
  divisorCap (by decide)
    (divStep 1 prime10113732731 rfl divOne)

theorem cap10113732732 : Cap 10113732732 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime73 rfl (divStep 1 prime1277 rfl (divStep 1 prime9041 rfl divOne)))))

theorem cap10113732733 : Cap 10113732733 4 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime31 rfl (divStep 1 prime25096111 rfl divOne)))

theorem cap10113732734 : Cap 10113732734 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime722409481 rfl divOne)))

theorem cap10113732735 : Cap 10113732735 18 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 2 prime17 rfl (divStep 1 prime2333041 rfl divOne))))

theorem cap10113732736 : Cap 10113732736 57 :=
  divisorCap (by decide)
    (divStep 7 prime2 rfl (divStep 1 prime37 rfl (divStep 1 prime241 rfl (divStep 1 prime8861 rfl divOne))))

theorem cap10113732737 : Cap 10113732737 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime271 rfl (divStep 1 prime1964213 rfl divOne)))

theorem cap10113732738 : Cap 10113732738 32 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 4 prime3 rfl (divStep 1 prime53 rfl (divStep 1 prime1177933 rfl divOne))))

theorem cap10113732739 : Cap 10113732739 1 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime919430249 rfl divOne))

theorem cap10113732740 : Cap 10113732740 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime71 rfl (divStep 1 prime103 rfl (divStep 1 prime69149 rfl divOne)))))

theorem cap10113732741 : Cap 10113732741 91 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime43 rfl (divStep 1 prime47 rfl (divStep 1 prime59 rfl (divStep 1 prime577 rfl divOne))))))

theorem cap10113732742 : Cap 10113732742 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime97 rfl (divStep 1 prime52132643 rfl divOne)))

theorem cap10113732743 : Cap 10113732743 2 :=
  divisorCap (by decide)
    (divStep 1 prime2281 rfl (divStep 1 prime4433903 rfl divOne))

theorem total10113732720 : Cost 10113732720 23 8119876 :=
    (stepCost (y:=10113732720) cap10113732721
    (stepCost (y:=10113732721) cap10113732722
    (stepCost (y:=10113732722) cap10113732723
    (stepCost (y:=10113732723) cap10113732724
    (stepCost (y:=10113732724) cap10113732725
    (stepCost (y:=10113732725) cap10113732726
    (stepCost (y:=10113732726) cap10113732727
    (stepCost (y:=10113732727) cap10113732728
    (stepCost (y:=10113732728) cap10113732729
    (stepCost (y:=10113732729) cap10113732730
    (stepCost (y:=10113732730) cap10113732731
    (stepCost (y:=10113732731) cap10113732732
    (stepCost (y:=10113732732) cap10113732733
    (stepCost (y:=10113732733) cap10113732734
    (stepCost (y:=10113732734) cap10113732735
    (stepCost (y:=10113732735) cap10113732736
    (stepCost (y:=10113732736) cap10113732737
    (stepCost (y:=10113732737) cap10113732738
    (stepCost (y:=10113732738) cap10113732739
    (stepCost (y:=10113732739) cap10113732740
    (stepCost (y:=10113732740) cap10113732741
    (stepCost (y:=10113732741) cap10113732742
    (stepCost (y:=10113732742) cap10113732743
    (tailCost (y:=10113732743) (s:=100567) (by decide)))))))))))))))))))))))))

theorem row10113732720 : Covered 10113732720 :=
  cover row5057500800 (guardCost total10113732720 (by decide)) (by decide)

theorem cap20225268001 : Cap 20225268001 0 :=
  divisorCap (by decide)
    (divStep 1 prime20225268001 rfl divOne)

theorem cap20225268002 : Cap 20225268002 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10112634001 rfl divOne))

theorem cap20225268003 : Cap 20225268003 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime6741756001 rfl divOne))

theorem cap20225268004 : Cap 20225268004 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5056317001 rfl divOne))

theorem cap20225268005 : Cap 20225268005 5 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime37 rfl (divStep 1 prime109325773 rfl divOne)))

theorem cap20225268006 : Cap 20225268006 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime3370878001 rfl divOne)))

theorem cap20225268007 : Cap 20225268007 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime251 rfl (divStep 1 prime11511251 rfl divOne)))

theorem cap20225268008 : Cap 20225268008 25 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime3739 rfl (divStep 1 prime61469 rfl divOne))))

theorem cap20225268009 : Cap 20225268009 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime2247252001 rfl divOne))

theorem cap20225268010 : Cap 20225268010 42 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 2 prime43 rfl (divStep 1 prime57571 rfl divOne)))))

theorem cap20225268011 : Cap 20225268011 1 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime1555789847 rfl divOne))

theorem cap20225268012 : Cap 20225268012 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime16187 rfl (divStep 1 prime104123 rfl divOne))))

theorem cap20225268013 : Cap 20225268013 2 :=
  divisorCap (by decide)
    (divStep 1 prime76333 rfl (divStep 1 prime264961 rfl divOne))

theorem cap20225268014 : Cap 20225268014 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime3823 rfl (divStep 1 prime377887 rfl divOne))))

theorem cap20225268015 : Cap 20225268015 26 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime29 rfl (divStep 1 prime2207 rfl (divStep 1 prime21067 rfl divOne)))))

theorem cap20225268016 : Cap 20225268016 33 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime277 rfl (divStep 1 prime268439 rfl divOne))))

theorem cap20225268017 : Cap 20225268017 5 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime3467 rfl (divStep 1 prime253637 rfl divOne)))

theorem cap20225268018 : Cap 20225268018 17 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime73 rfl (divStep 1 prime15392137 rfl divOne))))

theorem cap20225268019 : Cap 20225268019 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime227 rfl (divStep 1 prime8099827 rfl divOne)))

theorem cap20225268020 : Cap 20225268020 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime41 rfl (divStep 1 prime24664961 rfl divOne))))

theorem cap20225268021 : Cap 20225268021 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime617 rfl (divStep 1 prime1560953 rfl divOne))))

theorem cap20225268022 : Cap 20225268022 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10112634011 rfl divOne))

theorem cap20225268023 : Cap 20225268023 6 :=
  divisorCap (by decide)
    (divStep 1 prime829 rfl (divStep 1 prime2423 rfl (divStep 1 prime10069 rfl divOne)))

theorem total20225268000 : Cost 20225268000 23 7764992 :=
    (stepCost (y:=20225268000) cap20225268001
    (stepCost (y:=20225268001) cap20225268002
    (stepCost (y:=20225268002) cap20225268003
    (stepCost (y:=20225268003) cap20225268004
    (stepCost (y:=20225268004) cap20225268005
    (stepCost (y:=20225268005) cap20225268006
    (stepCost (y:=20225268006) cap20225268007
    (stepCost (y:=20225268007) cap20225268008
    (stepCost (y:=20225268008) cap20225268009
    (stepCost (y:=20225268009) cap20225268010
    (stepCost (y:=20225268010) cap20225268011
    (stepCost (y:=20225268011) cap20225268012
    (stepCost (y:=20225268012) cap20225268013
    (stepCost (y:=20225268013) cap20225268014
    (stepCost (y:=20225268014) cap20225268015
    (stepCost (y:=20225268015) cap20225268016
    (stepCost (y:=20225268016) cap20225268017
    (stepCost (y:=20225268017) cap20225268018
    (stepCost (y:=20225268018) cap20225268019
    (stepCost (y:=20225268019) cap20225268020
    (stepCost (y:=20225268020) cap20225268021
    (stepCost (y:=20225268021) cap20225268022
    (stepCost (y:=20225268022) cap20225268023
    (tailCost (y:=20225268023) (s:=142215) (by decide)))))))))))))))))))))))))

theorem row20225268000 : Covered 20225268000 :=
  cover row10113732720 (guardCost total20225268000 (by decide)) (by decide)

theorem cap40436023321 : Cap 40436023321 0 :=
  divisorCap (by decide)
    (divStep 1 prime40436023321 rfl divOne)

theorem cap40436023322 : Cap 40436023322 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime20218011661 rfl divOne))

theorem cap40436023323 : Cap 40436023323 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime13478674441 rfl divOne))

theorem cap40436023324 : Cap 40436023324 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime10109005831 rfl divOne))

theorem cap40436023325 : Cap 40436023325 2 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime1617440933 rfl divOne))

theorem cap40436023326 : Cap 40436023326 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime19 rfl (divStep 1 prime354701959 rfl divOne))))

theorem cap40436023327 : Cap 40436023327 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime3191 rfl (divStep 1 prime1810271 rfl divOne)))

theorem cap40436023328 : Cap 40436023328 16 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime43573301 rfl divOne)))

theorem cap40436023329 : Cap 40436023329 19 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime1471 rfl (divStep 1 prime234947 rfl divOne))))

theorem cap40436023330 : Cap 40436023330 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime4043602333 rfl divOne)))

theorem cap40436023331 : Cap 40436023331 9 :=
  divisorCap (by decide)
    (divStep 2 prime11 rfl (divStep 1 prime211 rfl (divStep 1 prime1583801 rfl divOne)))

theorem cap40436023332 : Cap 40436023332 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime83 rfl (divStep 1 prime40598417 rfl divOne))))

theorem cap40436023333 : Cap 40436023333 5 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime2267 rfl (divStep 1 prime775513 rfl divOne)))

theorem cap40436023334 : Cap 40436023334 67 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime7 rfl (divStep 2 prime47 rfl (divStep 1 prime151 rfl (divStep 1 prime1237 rfl divOne)))))

theorem cap40436023335 : Cap 40436023335 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime137 rfl (divStep 1 prime19676897 rfl divOne))))

theorem cap40436023336 : Cap 40436023336 10 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime297323701 rfl divOne)))

theorem cap40436023337 : Cap 40436023337 2 :=
  divisorCap (by decide)
    (divStep 1 prime613 rfl (divStep 1 prime65964149 rfl divOne))

theorem cap40436023338 : Cap 40436023338 24 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime8741 rfl (divStep 1 prime85667 rfl divOne))))

theorem cap40436023339 : Cap 40436023339 0 :=
  divisorCap (by decide)
    (divStep 1 prime40436023339 rfl divOne)

theorem cap40436023340 : Cap 40436023340 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime97 rfl (divStep 1 prime2131 rfl (divStep 1 prime9781 rfl divOne)))))

theorem cap40436023341 : Cap 40436023341 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime1531 rfl (divStep 1 prime1257691 rfl divOne))))

theorem cap40436023342 : Cap 40436023342 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime141384697 rfl divOne))))

theorem cap40436023343 : Cap 40436023343 2 :=
  divisorCap (by decide)
    (divStep 1 prime149 rfl (divStep 1 prime271382707 rfl divOne))

theorem cap40436023344 : Cap 40436023344 30 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime73 rfl (divStep 1 prime11539961 rfl divOne))))

theorem cap40436023345 : Cap 40436023345 20 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 2 prime19 rfl (divStep 1 prime619 rfl (divStep 1 prime36191 rfl divOne))))

theorem cap40436023346 : Cap 40436023346 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime20218011673 rfl divOne))

theorem cap40436023347 : Cap 40436023347 20 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime173 rfl (divStep 1 prime1787 rfl (divStep 1 prime14533 rfl divOne))))

theorem cap40436023348 : Cap 40436023348 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime43 rfl (divStep 1 prime33584737 rfl divOne))))

theorem cap40436023349 : Cap 40436023349 6 :=
  divisorCap (by decide)
    (divStep 1 prime89 rfl (divStep 1 prime313 rfl (divStep 1 prime1451557 rfl divOne)))

theorem total40436023320 : Cost 40436023320 29 469756548 :=
    (stepCost (y:=40436023320) cap40436023321
    (stepCost (y:=40436023321) cap40436023322
    (stepCost (y:=40436023322) cap40436023323
    (stepCost (y:=40436023323) cap40436023324
    (stepCost (y:=40436023324) cap40436023325
    (stepCost (y:=40436023325) cap40436023326
    (stepCost (y:=40436023326) cap40436023327
    (stepCost (y:=40436023327) cap40436023328
    (stepCost (y:=40436023328) cap40436023329
    (stepCost (y:=40436023329) cap40436023330
    (stepCost (y:=40436023330) cap40436023331
    (stepCost (y:=40436023331) cap40436023332
    (stepCost (y:=40436023332) cap40436023333
    (stepCost (y:=40436023333) cap40436023334
    (stepCost (y:=40436023334) cap40436023335
    (stepCost (y:=40436023335) cap40436023336
    (stepCost (y:=40436023336) cap40436023337
    (stepCost (y:=40436023337) cap40436023338
    (stepCost (y:=40436023338) cap40436023339
    (stepCost (y:=40436023339) cap40436023340
    (stepCost (y:=40436023340) cap40436023341
    (stepCost (y:=40436023341) cap40436023342
    (stepCost (y:=40436023342) cap40436023343
    (stepCost (y:=40436023343) cap40436023344
    (stepCost (y:=40436023344) cap40436023345
    (stepCost (y:=40436023345) cap40436023346
    (stepCost (y:=40436023346) cap40436023347
    (stepCost (y:=40436023347) cap40436023348
    (stepCost (y:=40436023348) cap40436023349
    (tailCost (y:=40436023349) (s:=201087) (by decide)))))))))))))))))))))))))))))))

theorem row40436023320 : Covered 40436023320 :=
  cover row20225268000 (guardCost total40436023320 (by decide)) (by decide)

theorem cap80824137241 : Cap 80824137241 0 :=
  divisorCap (by decide)
    (divStep 1 prime80824137241 rfl divOne)

theorem cap80824137242 : Cap 80824137242 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime40412068621 rfl divOne))

theorem cap80824137243 : Cap 80824137243 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime26941379081 rfl divOne))

theorem cap80824137244 : Cap 80824137244 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime20206034311 rfl divOne))

theorem cap80824137245 : Cap 80824137245 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime16164827449 rfl divOne))

theorem cap80824137246 : Cap 80824137246 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime4490229847 rfl divOne)))

theorem cap80824137247 : Cap 80824137247 13 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime179 rfl (divStep 1 prime557 rfl (divStep 1 prime115807 rfl divOne))))

theorem cap80824137248 : Cap 80824137248 5 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime2525754289 rfl divOne))

theorem cap80824137249 : Cap 80824137249 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime733 rfl (divStep 1 prime36754951 rfl divOne)))

theorem cap80824137250 : Cap 80824137250 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime5 rfl (divStep 1 prime4639 rfl (divStep 1 prime69691 rfl divOne))))

theorem cap80824137251 : Cap 80824137251 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime7307 rfl (divStep 1 prime77351 rfl divOne))))

theorem cap80824137252 : Cap 80824137252 40 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime23 rfl (divStep 1 prime401 rfl (divStep 1 prime730277 rfl divOne)))))

theorem cap80824137253 : Cap 80824137253 2 :=
  divisorCap (by decide)
    (divStep 1 prime277 rfl (divStep 1 prime291783889 rfl divOne))

theorem cap80824137254 : Cap 80824137254 58 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime31 rfl (divStep 1 prime37 rfl (divStep 1 prime157 rfl (divStep 1 prime32059 rfl divOne))))))

theorem cap80824137255 : Cap 80824137255 112 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime5 rfl (divStep 2 prime17 rfl (divStep 1 prime79 rfl (divStep 1 prime8741 rfl divOne)))))

theorem cap80824137256 : Cap 80824137256 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime10103017157 rfl divOne))

theorem cap80824137257 : Cap 80824137257 14 :=
  divisorCap (by decide)
    (divStep 1 prime43 rfl (divStep 1 prime131 rfl (divStep 1 prime383 rfl (divStep 1 prime37463 rfl divOne))))

theorem cap80824137258 : Cap 80824137258 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime9967 rfl (divStep 1 prime1351529 rfl divOne))))

theorem cap80824137259 : Cap 80824137259 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime1523 rfl (divStep 1 prime2793107 rfl divOne)))

theorem cap80824137260 : Cap 80824137260 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime4041206863 rfl divOne)))

theorem cap80824137261 : Cap 80824137261 19 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime41 rfl (divStep 1 prime13410343 rfl divOne))))

theorem cap80824137262 : Cap 80824137262 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime3673824421 rfl divOne)))

theorem cap80824137263 : Cap 80824137263 0 :=
  divisorCap (by decide)
    (divStep 1 prime80824137263 rfl divOne)

theorem total80824137240 : Cost 80824137240 23 7184446 :=
    (stepCost (y:=80824137240) cap80824137241
    (stepCost (y:=80824137241) cap80824137242
    (stepCost (y:=80824137242) cap80824137243
    (stepCost (y:=80824137243) cap80824137244
    (stepCost (y:=80824137244) cap80824137245
    (stepCost (y:=80824137245) cap80824137246
    (stepCost (y:=80824137246) cap80824137247
    (stepCost (y:=80824137247) cap80824137248
    (stepCost (y:=80824137248) cap80824137249
    (stepCost (y:=80824137249) cap80824137250
    (stepCost (y:=80824137250) cap80824137251
    (stepCost (y:=80824137251) cap80824137252
    (stepCost (y:=80824137252) cap80824137253
    (stepCost (y:=80824137253) cap80824137254
    (stepCost (y:=80824137254) cap80824137255
    (stepCost (y:=80824137255) cap80824137256
    (stepCost (y:=80824137256) cap80824137257
    (stepCost (y:=80824137257) cap80824137258
    (stepCost (y:=80824137258) cap80824137259
    (stepCost (y:=80824137259) cap80824137260
    (stepCost (y:=80824137260) cap80824137261
    (stepCost (y:=80824137261) cap80824137262
    (stepCost (y:=80824137262) cap80824137263
    (tailCost (y:=80824137263) (s:=284295) (by decide)))))))))))))))))))))))))

theorem row80824137240 : Covered 80824137240 :=
  cover row40436023320 (guardCost total80824137240 (by decide)) (by decide)

theorem cap161634869761 : Cap 161634869761 0 :=
  divisorCap (by decide)
    (divStep 1 prime161634869761 rfl divOne)

theorem cap161634869762 : Cap 161634869762 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime80817434881 rfl divOne))

theorem cap161634869763 : Cap 161634869763 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime53878289921 rfl divOne))

theorem cap161634869764 : Cap 161634869764 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime40408717441 rfl divOne))

theorem cap161634869765 : Cap 161634869765 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime32326973953 rfl divOne))

theorem cap161634869766 : Cap 161634869766 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime2993238329 rfl divOne)))

theorem cap161634869767 : Cap 161634869767 12 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime31 rfl (divStep 1 prime19777 rfl (divStep 1 prime37663 rfl divOne))))

theorem cap161634869768 : Cap 161634869768 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime27689 rfl (divStep 1 prime729689 rfl divOne)))

theorem cap161634869769 : Cap 161634869769 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime12539 rfl (divStep 1 prime4296857 rfl divOne)))

theorem cap161634869770 : Cap 161634869770 57 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 3 prime11 rfl (divStep 1 prime127 rfl (divStep 1 prime95621 rfl divOne)))))

theorem cap161634869771 : Cap 161634869771 12 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime29 rfl (divStep 1 prime11969 rfl (divStep 1 prime24509 rfl divOne))))

theorem cap161634869772 : Cap 161634869772 40 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime53 rfl (divStep 1 prime14949581 rfl divOne)))))

theorem cap161634869773 : Cap 161634869773 5 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime11699 rfl (divStep 1 prime1062779 rfl divOne)))

theorem cap161634869774 : Cap 161634869774 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime60353 rfl (divStep 1 prime191297 rfl divOne))))

theorem cap161634869775 : Cap 161634869775 11 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime718377199 rfl divOne)))

theorem cap161634869776 : Cap 161634869776 34 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime59 rfl (divStep 1 prime719 rfl (divStep 1 prime238141 rfl divOne))))

theorem cap161634869777 : Cap 161634869777 2 :=
  divisorCap (by decide)
    (divStep 1 prime41 rfl (divStep 1 prime3942313897 rfl divOne))

theorem cap161634869778 : Cap 161634869778 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime37 rfl (divStep 1 prime728084999 rfl divOne))))

theorem cap161634869779 : Cap 161634869779 0 :=
  divisorCap (by decide)
    (divStep 1 prime161634869779 rfl divOne)

theorem cap161634869780 : Cap 161634869780 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime43 rfl (divStep 1 prime1933 rfl (divStep 1 prime97231 rfl divOne)))))

theorem cap161634869781 : Cap 161634869781 26 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime67 rfl (divStep 1 prime10443553 rfl divOne)))))

theorem cap161634869782 : Cap 161634869782 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime23 rfl (divStep 1 prime152773979 rfl divOne)))

theorem cap161634869783 : Cap 161634869783 0 :=
  divisorCap (by decide)
    (divStep 1 prime161634869783 rfl divOne)

theorem cap161634869784 : Cap 161634869784 37 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime163 rfl (divStep 1 prime13772569 rfl divOne))))

theorem total161634869760 : Cost 161634869760 24 15505495 :=
    (stepCost (y:=161634869760) cap161634869761
    (stepCost (y:=161634869761) cap161634869762
    (stepCost (y:=161634869762) cap161634869763
    (stepCost (y:=161634869763) cap161634869764
    (stepCost (y:=161634869764) cap161634869765
    (stepCost (y:=161634869765) cap161634869766
    (stepCost (y:=161634869766) cap161634869767
    (stepCost (y:=161634869767) cap161634869768
    (stepCost (y:=161634869768) cap161634869769
    (stepCost (y:=161634869769) cap161634869770
    (stepCost (y:=161634869770) cap161634869771
    (stepCost (y:=161634869771) cap161634869772
    (stepCost (y:=161634869772) cap161634869773
    (stepCost (y:=161634869773) cap161634869774
    (stepCost (y:=161634869774) cap161634869775
    (stepCost (y:=161634869775) cap161634869776
    (stepCost (y:=161634869776) cap161634869777
    (stepCost (y:=161634869777) cap161634869778
    (stepCost (y:=161634869778) cap161634869779
    (stepCost (y:=161634869779) cap161634869780
    (stepCost (y:=161634869780) cap161634869781
    (stepCost (y:=161634869781) cap161634869782
    (stepCost (y:=161634869782) cap161634869783
    (stepCost (y:=161634869783) cap161634869784
    (tailCost (y:=161634869784) (s:=402038) (by decide))))))))))))))))))))))))))

theorem row161634869760 : Covered 161634869760 :=
  cover row80824137240 (guardCost total161634869760 (by decide)) (by decide)

theorem cap323260113961 : Cap 323260113961 0 :=
  divisorCap (by decide)
    (divStep 1 prime323260113961 rfl divOne)

theorem cap323260113962 : Cap 323260113962 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime161630056981 rfl divOne))

theorem cap323260113963 : Cap 323260113963 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime107753371321 rfl divOne))

theorem cap323260113964 : Cap 323260113964 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime80815028491 rfl divOne))

theorem cap323260113965 : Cap 323260113965 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime64652022793 rfl divOne))

theorem cap323260113966 : Cap 323260113966 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1471 rfl (divStep 1 prime36625891 rfl divOne))))

theorem cap323260113967 : Cap 323260113967 9 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime43 rfl (divStep 1 prime153421981 rfl divOne)))

theorem cap323260113968 : Cap 323260113968 32 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime89 rfl (divStep 1 prime20637137 rfl divOne))))

theorem cap323260113969 : Cap 323260113969 19 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime37 rfl (divStep 1 prime74673161 rfl divOne))))

theorem cap323260113970 : Cap 323260113970 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime2063 rfl (divStep 1 prime15669419 rfl divOne))))

theorem cap323260113971 : Cap 323260113971 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime109 rfl (divStep 1 prime156088901 rfl divOne)))

theorem cap323260113972 : Cap 323260113972 39 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime23 rfl (divStep 1 prime31 rfl (divStep 1 prime37781687 rfl divOne)))))

theorem cap323260113973 : Cap 323260113973 0 :=
  divisorCap (by decide)
    (divStep 1 prime323260113973 rfl divOne)

theorem cap323260113974 : Cap 323260113974 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime1358235773 rfl divOne))))

theorem cap323260113975 : Cap 323260113975 6 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime4310134853 rfl divOne)))

theorem cap323260113976 : Cap 323260113976 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime40407514247 rfl divOne))

theorem cap323260113977 : Cap 323260113977 0 :=
  divisorCap (by decide)
    (divStep 1 prime323260113977 rfl divOne)

theorem cap323260113978 : Cap 323260113978 55 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime1543 rfl (divStep 1 prime133781 rfl divOne)))))

theorem cap323260113979 : Cap 323260113979 13 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime271 rfl (divStep 1 prime457 rfl (divStep 1 prime237287 rfl divOne))))

theorem cap323260113980 : Cap 323260113980 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime16163005699 rfl divOne)))

theorem cap323260113981 : Cap 323260113981 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime15393338761 rfl divOne)))

theorem cap323260113982 : Cap 323260113982 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime7079 rfl (divStep 1 prime1756333 rfl divOne))))

theorem cap323260113983 : Cap 323260113983 2 :=
  divisorCap (by decide)
    (divStep 1 prime79 rfl (divStep 1 prime4091900177 rfl divOne))

theorem cap323260113984 : Cap 323260113984 45 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime41 rfl (divStep 1 prime41064547 rfl divOne))))

theorem cap323260113985 : Cap 323260113985 5 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime246469 rfl (divStep 1 prime262313 rfl divOne)))

theorem cap323260113986 : Cap 323260113986 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime161630056993 rfl divOne))

theorem cap323260113987 : Cap 323260113987 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime25373 rfl (divStep 1 prime1415591 rfl divOne)))

theorem total323260113960 : Cost 323260113960 27 129897258 :=
    (stepCost (y:=323260113960) cap323260113961
    (stepCost (y:=323260113961) cap323260113962
    (stepCost (y:=323260113962) cap323260113963
    (stepCost (y:=323260113963) cap323260113964
    (stepCost (y:=323260113964) cap323260113965
    (stepCost (y:=323260113965) cap323260113966
    (stepCost (y:=323260113966) cap323260113967
    (stepCost (y:=323260113967) cap323260113968
    (stepCost (y:=323260113968) cap323260113969
    (stepCost (y:=323260113969) cap323260113970
    (stepCost (y:=323260113970) cap323260113971
    (stepCost (y:=323260113971) cap323260113972
    (stepCost (y:=323260113972) cap323260113973
    (stepCost (y:=323260113973) cap323260113974
    (stepCost (y:=323260113974) cap323260113975
    (stepCost (y:=323260113975) cap323260113976
    (stepCost (y:=323260113976) cap323260113977
    (stepCost (y:=323260113977) cap323260113978
    (stepCost (y:=323260113978) cap323260113979
    (stepCost (y:=323260113979) cap323260113980
    (stepCost (y:=323260113980) cap323260113981
    (stepCost (y:=323260113981) cap323260113982
    (stepCost (y:=323260113982) cap323260113983
    (stepCost (y:=323260113983) cap323260113984
    (stepCost (y:=323260113984) cap323260113985
    (stepCost (y:=323260113985) cap323260113986
    (stepCost (y:=323260113986) cap323260113987
    (tailCost (y:=323260113987) (s:=568559) (by decide)))))))))))))))))))))))))))))

theorem row323260113960 : Covered 323260113960 :=
  cover row161634869760 (guardCost total323260113960 (by decide)) (by decide)

theorem cap646504992841 : Cap 646504992841 0 :=
  divisorCap (by decide)
    (divStep 1 prime646504992841 rfl divOne)

theorem cap646504992842 : Cap 646504992842 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime323252496421 rfl divOne))

theorem cap646504992843 : Cap 646504992843 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime215501664281 rfl divOne))

theorem cap646504992844 : Cap 646504992844 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime161626248211 rfl divOne))

theorem cap646504992845 : Cap 646504992845 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime129300998569 rfl divOne))

theorem cap646504992846 : Cap 646504992846 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime35916944047 rfl divOne)))

theorem cap646504992847 : Cap 646504992847 1 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime92357856121 rfl divOne))

theorem cap646504992848 : Cap 646504992848 70 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime2531 rfl (divStep 1 prime111641 rfl divOne)))))

theorem cap646504992849 : Cap 646504992849 4 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime19 rfl (divStep 1 prime11342192857 rfl divOne)))

theorem cap646504992850 : Cap 646504992850 6 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime12930099857 rfl divOne)))

theorem cap646504992851 : Cap 646504992851 2 :=
  divisorCap (by decide)
    (divStep 1 prime4931 rfl (divStep 1 prime131110321 rfl divOne))

theorem cap646504992852 : Cap 646504992852 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime53875416071 rfl divOne)))

theorem cap646504992853 : Cap 646504992853 6 :=
  divisorCap (by decide)
    (divStep 1 prime251 rfl (divStep 1 prime5843 rfl (divStep 1 prime440821 rfl divOne)))

theorem cap646504992854 : Cap 646504992854 18 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime388058219 rfl divOne))))

theorem cap646504992855 : Cap 646504992855 25 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime37 rfl (divStep 1 prime129430429 rfl divOne))))

theorem cap646504992856 : Cap 646504992856 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime2789 rfl (divStep 1 prime28975663 rfl divOne)))

theorem cap646504992857 : Cap 646504992857 2 :=
  divisorCap (by decide)
    (divStep 1 prime10463 rfl (divStep 1 prime61789639 rfl divOne))

theorem cap646504992858 : Cap 646504992858 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime733 rfl (divStep 1 prime146999771 rfl divOne))))

theorem cap646504992859 : Cap 646504992859 28 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime23 rfl (divStep 1 prime107 rfl (divStep 1 prime317 rfl (divStep 1 prime75337 rfl divOne)))))

theorem cap646504992860 : Cap 646504992860 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime41 rfl (divStep 1 prime47 rfl (divStep 1 prime16774909 rfl divOne)))))

theorem cap646504992861 : Cap 646504992861 26 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime1087 rfl (divStep 1 prime2178611 rfl divOne)))))

theorem cap646504992862 : Cap 646504992862 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime43 rfl (divStep 1 prime367 rfl (divStep 1 prime4337 rfl (divStep 1 prime4723 rfl divOne)))))

theorem cap646504992863 : Cap 646504992863 0 :=
  divisorCap (by decide)
    (divStep 1 prime646504992863 rfl divOne)

theorem cap646504992864 : Cap 646504992864 58 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime77407207 rfl divOne))))

theorem cap646504992865 : Cap 646504992865 5 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime127 rfl (divStep 1 prime1018118099 rfl divOne)))

theorem cap646504992866 : Cap 646504992866 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime61 rfl (divStep 1 prime8689 rfl (divStep 1 prime609877 rfl divOne))))

theorem total646504992840 : Cost 646504992840 26 62638851 :=
    (stepCost (y:=646504992840) cap646504992841
    (stepCost (y:=646504992841) cap646504992842
    (stepCost (y:=646504992842) cap646504992843
    (stepCost (y:=646504992843) cap646504992844
    (stepCost (y:=646504992844) cap646504992845
    (stepCost (y:=646504992845) cap646504992846
    (stepCost (y:=646504992846) cap646504992847
    (stepCost (y:=646504992847) cap646504992848
    (stepCost (y:=646504992848) cap646504992849
    (stepCost (y:=646504992849) cap646504992850
    (stepCost (y:=646504992850) cap646504992851
    (stepCost (y:=646504992851) cap646504992852
    (stepCost (y:=646504992852) cap646504992853
    (stepCost (y:=646504992853) cap646504992854
    (stepCost (y:=646504992854) cap646504992855
    (stepCost (y:=646504992855) cap646504992856
    (stepCost (y:=646504992856) cap646504992857
    (stepCost (y:=646504992857) cap646504992858
    (stepCost (y:=646504992858) cap646504992859
    (stepCost (y:=646504992859) cap646504992860
    (stepCost (y:=646504992860) cap646504992861
    (stepCost (y:=646504992861) cap646504992862
    (stepCost (y:=646504992862) cap646504992863
    (stepCost (y:=646504992863) cap646504992864
    (stepCost (y:=646504992864) cap646504992865
    (stepCost (y:=646504992865) cap646504992866
    (tailCost (y:=646504992866) (s:=804055) (by decide))))))))))))))))))))))))))))

theorem row646504992840 : Covered 646504992840 :=
  cover row323260113960 (guardCost total646504992840 (by decide)) (by decide)

theorem cap1292948118001 : Cap 1292948118001 0 :=
  divisorCap (by decide)
    (divStep 1 prime1292948118001 rfl divOne)

theorem cap1292948118002 : Cap 1292948118002 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime646474059001 rfl divOne))

theorem cap1292948118003 : Cap 1292948118003 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime430982706001 rfl divOne))

theorem cap1292948118004 : Cap 1292948118004 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime323237029501 rfl divOne))

theorem cap1292948118005 : Cap 1292948118005 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime258589623601 rfl divOne))

theorem cap1292948118006 : Cap 1292948118006 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime183487 rfl (divStep 1 prime1174423 rfl divOne))))

theorem cap1292948118007 : Cap 1292948118007 12 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime61 rfl (divStep 1 prime232921657 rfl divOne))))

theorem cap1292948118008 : Cap 1292948118008 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime181 rfl (divStep 1 prime14411 rfl (divStep 1 prime61961 rfl divOne))))

theorem cap1292948118009 : Cap 1292948118009 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime163 rfl (divStep 1 prime881355227 rfl divOne)))

theorem cap1292948118010 : Cap 1292948118010 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime37 rfl (divStep 1 prime14593 rfl (divStep 1 prime239461 rfl divOne)))))

theorem cap1292948118011 : Cap 1292948118011 1 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime117540738001 rfl divOne))

theorem cap1292948118012 : Cap 1292948118012 88 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime19 rfl (divStep 1 prime43 rfl (divStep 1 prime461 rfl (divStep 1 prime286073 rfl divOne))))))

theorem cap1292948118013 : Cap 1292948118013 2 :=
  divisorCap (by decide)
    (divStep 1 prime26161 rfl (divStep 1 prime49422733 rfl divOne))

theorem cap1292948118014 : Cap 1292948118014 7 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime13193348143 rfl divOne)))

theorem cap1292948118015 : Cap 1292948118015 27 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime73 rfl (divStep 1 prime101 rfl (divStep 1 prime11690837 rfl divOne)))))

theorem cap1292948118016 : Cap 1292948118016 72 :=
  divisorCap (by decide)
    (divStep 9 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime89 rfl (divStep 1 prime1669061 rfl divOne))))

theorem cap1292948118017 : Cap 1292948118017 13 :=
  divisorCap (by decide)
    (divStep 1 prime31 rfl (divStep 1 prime311 rfl (divStep 1 prime863 rfl (divStep 1 prime155399 rfl divOne))))

theorem cap1292948118018 : Cap 1292948118018 55 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime23 rfl (divStep 1 prime151 rfl (divStep 1 prime6894179 rfl divOne)))))

theorem cap1292948118019 : Cap 1292948118019 2 :=
  divisorCap (by decide)
    (divStep 1 prime5557 rfl (divStep 1 prime232670167 rfl divOne))

theorem cap1292948118020 : Cap 1292948118020 135 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 2 prime13 rfl (divStep 1 prime263 rfl (divStep 1 prime269 rfl (divStep 1 prime5407 rfl divOne))))))

theorem cap1292948118021 : Cap 1292948118021 27 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime991 rfl (divStep 1 prime3181 rfl (divStep 1 prime19531 rfl divOne)))))

theorem cap1292948118022 : Cap 1292948118022 59 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime47 rfl (divStep 1 prime131 rfl (divStep 1 prime1039 rfl (divStep 1 prime9187 rfl divOne))))))

theorem cap1292948118023 : Cap 1292948118023 6 :=
  divisorCap (by decide)
    (divStep 1 prime1427 rfl (divStep 1 prime23773 rfl (divStep 1 prime38113 rfl divOne)))

theorem cap1292948118024 : Cap 1292948118024 23 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime180907 rfl (divStep 1 prime297793 rfl divOne))))

theorem cap1292948118025 : Cap 1292948118025 8 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime19081 rfl (divStep 1 prime2710441 rfl divOne)))

theorem cap1292948118026 : Cap 1292948118026 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime9697 rfl (divStep 1 prime66667429 rfl divOne)))

theorem cap1292948118027 : Cap 1292948118027 43 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime83 rfl (divStep 1 prime1759 rfl (divStep 1 prime33931 rfl divOne)))))

theorem cap1292948118028 : Cap 1292948118028 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime4327 rfl (divStep 1 prime10671763 rfl divOne))))

theorem total1292948118000 : Cost 1292948118000 28 262488477 :=
    (stepCost (y:=1292948118000) cap1292948118001
    (stepCost (y:=1292948118001) cap1292948118002
    (stepCost (y:=1292948118002) cap1292948118003
    (stepCost (y:=1292948118003) cap1292948118004
    (stepCost (y:=1292948118004) cap1292948118005
    (stepCost (y:=1292948118005) cap1292948118006
    (stepCost (y:=1292948118006) cap1292948118007
    (stepCost (y:=1292948118007) cap1292948118008
    (stepCost (y:=1292948118008) cap1292948118009
    (stepCost (y:=1292948118009) cap1292948118010
    (stepCost (y:=1292948118010) cap1292948118011
    (stepCost (y:=1292948118011) cap1292948118012
    (stepCost (y:=1292948118012) cap1292948118013
    (stepCost (y:=1292948118013) cap1292948118014
    (stepCost (y:=1292948118014) cap1292948118015
    (stepCost (y:=1292948118015) cap1292948118016
    (stepCost (y:=1292948118016) cap1292948118017
    (stepCost (y:=1292948118017) cap1292948118018
    (stepCost (y:=1292948118018) cap1292948118019
    (stepCost (y:=1292948118019) cap1292948118020
    (stepCost (y:=1292948118020) cap1292948118021
    (stepCost (y:=1292948118021) cap1292948118022
    (stepCost (y:=1292948118022) cap1292948118023
    (stepCost (y:=1292948118023) cap1292948118024
    (stepCost (y:=1292948118024) cap1292948118025
    (stepCost (y:=1292948118025) cap1292948118026
    (stepCost (y:=1292948118026) cap1292948118027
    (stepCost (y:=1292948118027) cap1292948118028
    (tailCost (y:=1292948118028) (s:=1137078) (by decide))))))))))))))))))))))))))))))

theorem row1292948118000 : Covered 1292948118000 :=
  cover row646504992840 (guardCost total1292948118000 (by decide)) (by decide)

theorem cap2585889172441 : Cap 2585889172441 0 :=
  divisorCap (by decide)
    (divStep 1 prime2585889172441 rfl divOne)

theorem cap2585889172442 : Cap 2585889172442 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1292944586221 rfl divOne))

theorem cap2585889172443 : Cap 2585889172443 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime861963057481 rfl divOne))

theorem cap2585889172444 : Cap 2585889172444 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime646472293111 rfl divOne))

theorem cap2585889172445 : Cap 2585889172445 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime517177834489 rfl divOne))

theorem cap2585889172446 : Cap 2585889172446 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime3917 rfl (divStep 1 prime110028473 rfl divOne))))

theorem cap2585889172447 : Cap 2585889172447 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime21730161113 rfl divOne)))

theorem cap2585889172448 : Cap 2585889172448 17 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime199 rfl (divStep 1 prime406075561 rfl divOne)))

theorem cap2585889172449 : Cap 2585889172449 19 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime1567 rfl (divStep 1 prime16668853 rfl divOne))))

theorem cap2585889172450 : Cap 2585889172450 18 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime28817 rfl (divStep 1 prime1794697 rfl divOne))))

theorem cap2585889172451 : Cap 2585889172451 28 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime19 rfl (divStep 1 prime281 rfl (divStep 1 prime997 rfl (divStep 1 prime37369 rfl divOne)))))

theorem cap2585889172452 : Cap 2585889172452 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime839 rfl (divStep 1 prime1879 rfl (divStep 1 prime136691 rfl divOne)))))

theorem cap2585889172453 : Cap 2585889172453 2 :=
  divisorCap (by decide)
    (divStep 1 prime919 rfl (divStep 1 prime2813807587 rfl divOne))

theorem cap2585889172454 : Cap 2585889172454 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime179 rfl (divStep 1 prime1031879159 rfl divOne))))

theorem cap2585889172455 : Cap 2585889172455 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime457 rfl (divStep 1 prime377226721 rfl divOne))))

theorem cap2585889172456 : Cap 2585889172456 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime323236146557 rfl divOne))

theorem cap2585889172457 : Cap 2585889172457 6 :=
  divisorCap (by decide)
    (divStep 1 prime43 rfl (divStep 1 prime23473 rfl (divStep 1 prime2561963 rfl divOne)))

theorem cap2585889172458 : Cap 2585889172458 56 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime61 rfl (divStep 1 prime89 rfl (divStep 1 prime8820563 rfl divOne)))))

theorem cap2585889172459 : Cap 2585889172459 0 :=
  divisorCap (by decide)
    (divStep 1 prime2585889172459 rfl divOne)

theorem cap2585889172460 : Cap 2585889172460 182 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime23 rfl (divStep 1 prime71 rfl (divStep 1 prime347 rfl (divStep 1 prime20743 rfl divOne)))))))

theorem cap2585889172461 : Cap 2585889172461 251 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime37 rfl (divStep 1 prime41 rfl (divStep 1 prime47 rfl (divStep 1 prime67 rfl (divStep 1 prime149 rfl (divStep 1 prime173 rfl divOne))))))))

theorem cap2585889172462 : Cap 2585889172462 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1487 rfl (divStep 1 prime14033 rfl (divStep 1 prime61961 rfl divOne))))

theorem cap2585889172463 : Cap 2585889172463 6 :=
  divisorCap (by decide)
    (divStep 1 prime103 rfl (divStep 1 prime20047 rfl (divStep 1 prime1252343 rfl divOne)))

theorem cap2585889172464 : Cap 2585889172464 147 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime17 rfl (divStep 1 prime6343 rfl (divStep 1 prime38431 rfl divOne))))))

theorem cap2585889172465 : Cap 2585889172465 13 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime79 rfl (divStep 1 prime751 rfl (divStep 1 prime8717117 rfl divOne))))

theorem cap2585889172466 : Cap 2585889172466 28 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime491 rfl (divStep 1 prime8839 rfl (divStep 1 prime10273 rfl divOne)))))

theorem total2585889172440 : Cost 2585889172440 26 62339956 :=
    (stepCost (y:=2585889172440) cap2585889172441
    (stepCost (y:=2585889172441) cap2585889172442
    (stepCost (y:=2585889172442) cap2585889172443
    (stepCost (y:=2585889172443) cap2585889172444
    (stepCost (y:=2585889172444) cap2585889172445
    (stepCost (y:=2585889172445) cap2585889172446
    (stepCost (y:=2585889172446) cap2585889172447
    (stepCost (y:=2585889172447) cap2585889172448
    (stepCost (y:=2585889172448) cap2585889172449
    (stepCost (y:=2585889172449) cap2585889172450
    (stepCost (y:=2585889172450) cap2585889172451
    (stepCost (y:=2585889172451) cap2585889172452
    (stepCost (y:=2585889172452) cap2585889172453
    (stepCost (y:=2585889172453) cap2585889172454
    (stepCost (y:=2585889172454) cap2585889172455
    (stepCost (y:=2585889172455) cap2585889172456
    (stepCost (y:=2585889172456) cap2585889172457
    (stepCost (y:=2585889172457) cap2585889172458
    (stepCost (y:=2585889172458) cap2585889172459
    (stepCost (y:=2585889172459) cap2585889172460
    (stepCost (y:=2585889172460) cap2585889172461
    (stepCost (y:=2585889172461) cap2585889172462
    (stepCost (y:=2585889172462) cap2585889172463
    (stepCost (y:=2585889172463) cap2585889172464
    (stepCost (y:=2585889172464) cap2585889172465
    (stepCost (y:=2585889172465) cap2585889172466
    (tailCost (y:=2585889172466) (s:=1608070) (by decide))))))))))))))))))))))))))))

theorem row2585889172440 : Covered 2585889172440 :=
  cover row1292948118000 (guardCost total2585889172440 (by decide)) (by decide)

theorem cap5171751010561 : Cap 5171751010561 0 :=
  divisorCap (by decide)
    (divStep 1 prime5171751010561 rfl divOne)

theorem cap5171751010562 : Cap 5171751010562 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2585875505281 rfl divOne))

theorem cap5171751010563 : Cap 5171751010563 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1723917003521 rfl divOne))

theorem cap5171751010564 : Cap 5171751010564 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime1292937752641 rfl divOne))

theorem cap5171751010565 : Cap 5171751010565 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime1034350202113 rfl divOne))

theorem cap5171751010566 : Cap 5171751010566 14 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime41045642941 rfl divOne))))

theorem cap5171751010567 : Cap 5171751010567 2 :=
  divisorCap (by decide)
    (divStep 1 prime5059 rfl (divStep 1 prime1022287213 rfl divOne))

theorem cap5171751010568 : Cap 5171751010568 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime47 rfl (divStep 1 prime1367 rfl (divStep 1 prime10061929 rfl divOne))))

theorem cap5171751010569 : Cap 5171751010569 19 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime1095942151 rfl divOne))))

theorem cap5171751010570 : Cap 5171751010570 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime23 rfl (divStep 1 prime22485873959 rfl divOne))))

theorem cap5171751010571 : Cap 5171751010571 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime887 rfl (divStep 1 prime306874207 rfl divOne)))

theorem cap5171751010572 : Cap 5171751010572 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime61 rfl (divStep 1 prime269 rfl (divStep 1 prime26264809 rfl divOne)))))

theorem cap5171751010573 : Cap 5171751010573 13 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime5807 rfl (divStep 1 prime10253 rfl (divStep 1 prime12409 rfl divOne))))

theorem cap5171751010574 : Cap 5171751010574 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime149 rfl (divStep 1 prime17354869163 rfl divOne)))

theorem cap5171751010575 : Cap 5171751010575 40 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime6827 rfl (divStep 1 prime1122287 rfl divOne))))

theorem cap5171751010576 : Cap 5171751010576 33 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime173 rfl (divStep 1 prime64427833 rfl divOne))))

theorem cap5171751010577 : Cap 5171751010577 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime304220647681 rfl divOne))

theorem cap5171751010578 : Cap 5171751010578 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime861958501763 rfl divOne)))

theorem cap5171751010579 : Cap 5171751010579 2 :=
  divisorCap (by decide)
    (divStep 1 prime307 rfl (divStep 1 prime16846094497 rfl divOne))

theorem cap5171751010580 : Cap 5171751010580 180 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime37 rfl (divStep 1 prime103 rfl (divStep 1 prime881207 rfl divOne)))))))

theorem cap5171751010581 : Cap 5171751010581 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1723917003527 rfl divOne))

theorem cap5171751010582 : Cap 5171751010582 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime2131 rfl (divStep 1 prime7817 rfl (divStep 1 prime11941 rfl divOne)))))

theorem cap5171751010583 : Cap 5171751010583 2 :=
  divisorCap (by decide)
    (divStep 1 prime66293 rfl (divStep 1 prime78013531 rfl divOne))

theorem cap5171751010584 : Cap 5171751010584 85 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime313 rfl (divStep 1 prime1123 rfl (divStep 1 prime204353 rfl divOne)))))

theorem cap5171751010585 : Cap 5171751010585 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime1034350202117 rfl divOne))

theorem cap5171751010586 : Cap 5171751010586 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2585875505293 rfl divOne))

theorem cap5171751010587 : Cap 5171751010587 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime557 rfl (divStep 1 prime442143371 rfl divOne))))

theorem cap5171751010588 : Cap 5171751010588 44 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime43 rfl (divStep 1 prime131 rfl (divStep 1 prime607 rfl (divStep 1 prime378137 rfl divOne)))))

theorem cap5171751010589 : Cap 5171751010589 0 :=
  divisorCap (by decide)
    (divStep 1 prime5171751010589 rfl divOne)

theorem cap5171751010590 : Cap 5171751010590 54 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime18251 rfl (divStep 1 prime497137 rfl divOne))))))

theorem cap5171751010591 : Cap 5171751010591 28 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime31 rfl (divStep 1 prime41 rfl (divStep 1 prime53 rfl (divStep 1 prime6979487 rfl divOne)))))

theorem total5171751010560 : Cost 5171751010560 31 2010820678 :=
    (stepCost (y:=5171751010560) cap5171751010561
    (stepCost (y:=5171751010561) cap5171751010562
    (stepCost (y:=5171751010562) cap5171751010563
    (stepCost (y:=5171751010563) cap5171751010564
    (stepCost (y:=5171751010564) cap5171751010565
    (stepCost (y:=5171751010565) cap5171751010566
    (stepCost (y:=5171751010566) cap5171751010567
    (stepCost (y:=5171751010567) cap5171751010568
    (stepCost (y:=5171751010568) cap5171751010569
    (stepCost (y:=5171751010569) cap5171751010570
    (stepCost (y:=5171751010570) cap5171751010571
    (stepCost (y:=5171751010571) cap5171751010572
    (stepCost (y:=5171751010572) cap5171751010573
    (stepCost (y:=5171751010573) cap5171751010574
    (stepCost (y:=5171751010574) cap5171751010575
    (stepCost (y:=5171751010575) cap5171751010576
    (stepCost (y:=5171751010576) cap5171751010577
    (stepCost (y:=5171751010577) cap5171751010578
    (stepCost (y:=5171751010578) cap5171751010579
    (stepCost (y:=5171751010579) cap5171751010580
    (stepCost (y:=5171751010580) cap5171751010581
    (stepCost (y:=5171751010581) cap5171751010582
    (stepCost (y:=5171751010582) cap5171751010583
    (stepCost (y:=5171751010583) cap5171751010584
    (stepCost (y:=5171751010584) cap5171751010585
    (stepCost (y:=5171751010585) cap5171751010586
    (stepCost (y:=5171751010586) cap5171751010587
    (stepCost (y:=5171751010587) cap5171751010588
    (stepCost (y:=5171751010588) cap5171751010589
    (stepCost (y:=5171751010589) cap5171751010590
    (stepCost (y:=5171751010590) cap5171751010591
    (tailCost (y:=5171751010591) (s:=2274148) (by decide)))))))))))))))))))))))))))))))))

theorem row5171751010560 : Covered 5171751010560 :=
  cover row2585889172440 (guardCost total5171751010560 (by decide)) (by decide)

theorem cap10343426480641 : Cap 10343426480641 0 :=
  divisorCap (by decide)
    (divStep 1 prime10343426480641 rfl divOne)

theorem cap10343426480642 : Cap 10343426480642 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5171713240321 rfl divOne))

theorem cap10343426480643 : Cap 10343426480643 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime3447808826881 rfl divOne))

theorem cap10343426480644 : Cap 10343426480644 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime2585856620161 rfl divOne))

theorem cap10343426480645 : Cap 10343426480645 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime2068685296129 rfl divOne))

theorem cap10343426480646 : Cap 10343426480646 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime246272059063 rfl divOne))))

theorem cap10343426480647 : Cap 10343426480647 12 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime29 rfl (divStep 1 prime1277 rfl (divStep 1 prime21484843 rfl divOne))))

theorem cap10343426480648 : Cap 10343426480648 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime397 rfl (divStep 1 prime3256746373 rfl divOne)))

theorem cap10343426480649 : Cap 10343426480649 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime1217 rfl (divStep 1 prime944346433 rfl divOne)))

theorem cap10343426480650 : Cap 10343426480650 18 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime41 rfl (divStep 1 prime5045573893 rfl divOne))))

theorem cap10343426480651 : Cap 10343426480651 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime17 rfl (divStep 1 prime103 rfl (divStep 1 prime537013991 rfl divOne))))

theorem cap10343426480652 : Cap 10343426480652 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1483 rfl (divStep 1 prime581221987 rfl divOne))))

theorem cap10343426480653 : Cap 10343426480653 28 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime23 rfl (divStep 1 prime53 rfl (divStep 1 prime157 rfl (divStep 1 prime7720813 rfl divOne)))))

theorem cap10343426480654 : Cap 10343426480654 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime619681 rfl (divStep 1 prime8345767 rfl divOne)))

theorem cap10343426480655 : Cap 10343426480655 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime676717 rfl (divStep 1 prime1018981 rfl divOne))))

theorem cap10343426480656 : Cap 10343426480656 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime743 rfl (divStep 1 prime870072887 rfl divOne)))

theorem cap10343426480657 : Cap 10343426480657 13 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime233 rfl (divStep 1 prime283 rfl (divStep 1 prime8255977 rfl divOne))))

theorem cap10343426480658 : Cap 10343426480658 12 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 4 prime3 rfl (divStep 1 prime63848311609 rfl divOne)))

theorem cap10343426480659 : Cap 10343426480659 2 :=
  divisorCap (by decide)
    (divStep 1 prime8641 rfl (divStep 1 prime1197017299 rfl divOne))

theorem cap10343426480660 : Cap 10343426480660 132 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 2 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime337 rfl (divStep 1 prime2409157 rfl divOne))))))

theorem cap10343426480661 : Cap 10343426480661 4 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime111219639577 rfl divOne)))

theorem cap10343426480662 : Cap 10343426480662 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime821 rfl (divStep 1 prime22367 rfl (divStep 1 prime25603 rfl divOne)))))

theorem cap10343426480663 : Cap 10343426480663 2 :=
  divisorCap (by decide)
    (divStep 1 prime1373 rfl (divStep 1 prime7533449731 rfl divOne))

theorem cap10343426480664 : Cap 10343426480664 7 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime430976103361 rfl divOne)))

theorem cap10343426480665 : Cap 10343426480665 29 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime37 rfl (divStep 1 prime1459 rfl (divStep 1 prime5717 rfl (divStep 1 prime6703 rfl divOne)))))

theorem cap10343426480666 : Cap 10343426480666 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1361 rfl (divStep 1 prime3799936253 rfl divOne)))

theorem cap10343426480667 : Cap 10343426480667 18 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime151 rfl (divStep 1 prime1087293859 rfl divOne))))

theorem cap10343426480668 : Cap 10343426480668 91 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime43 rfl (divStep 1 prime47 rfl (divStep 1 prime71 rfl (divStep 1 prime1060061 rfl divOne))))))

theorem total10343426480640 : Cost 10343426480640 28 232116447 :=
    (stepCost (y:=10343426480640) cap10343426480641
    (stepCost (y:=10343426480641) cap10343426480642
    (stepCost (y:=10343426480642) cap10343426480643
    (stepCost (y:=10343426480643) cap10343426480644
    (stepCost (y:=10343426480644) cap10343426480645
    (stepCost (y:=10343426480645) cap10343426480646
    (stepCost (y:=10343426480646) cap10343426480647
    (stepCost (y:=10343426480647) cap10343426480648
    (stepCost (y:=10343426480648) cap10343426480649
    (stepCost (y:=10343426480649) cap10343426480650
    (stepCost (y:=10343426480650) cap10343426480651
    (stepCost (y:=10343426480651) cap10343426480652
    (stepCost (y:=10343426480652) cap10343426480653
    (stepCost (y:=10343426480653) cap10343426480654
    (stepCost (y:=10343426480654) cap10343426480655
    (stepCost (y:=10343426480655) cap10343426480656
    (stepCost (y:=10343426480656) cap10343426480657
    (stepCost (y:=10343426480657) cap10343426480658
    (stepCost (y:=10343426480658) cap10343426480659
    (stepCost (y:=10343426480659) cap10343426480660
    (stepCost (y:=10343426480660) cap10343426480661
    (stepCost (y:=10343426480661) cap10343426480662
    (stepCost (y:=10343426480662) cap10343426480663
    (stepCost (y:=10343426480663) cap10343426480664
    (stepCost (y:=10343426480664) cap10343426480665
    (stepCost (y:=10343426480665) cap10343426480666
    (stepCost (y:=10343426480666) cap10343426480667
    (stepCost (y:=10343426480667) cap10343426480668
    (tailCost (y:=10343426480668) (s:=3216119) (by decide))))))))))))))))))))))))))))))

theorem row10343426480640 : Covered 10343426480640 :=
  cover row5171751010560 (guardCost total10343426480640 (by decide)) (by decide)

theorem cap20686778565601 : Cap 20686778565601 0 :=
  divisorCap (by decide)
    (divStep 1 prime20686778565601 rfl divOne)

theorem cap20686778565602 : Cap 20686778565602 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10343389282801 rfl divOne))

theorem cap20686778565603 : Cap 20686778565603 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime6895592855201 rfl divOne))

theorem cap20686778565604 : Cap 20686778565604 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5171694641401 rfl divOne))

theorem cap20686778565605 : Cap 20686778565605 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime4137355713121 rfl divOne))

theorem cap20686778565606 : Cap 20686778565606 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime1149265475867 rfl divOne)))

theorem cap20686778565607 : Cap 20686778565607 20 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 2 prime547 rfl (divStep 1 prime897899 rfl divOne))))

theorem cap20686778565608 : Cap 20686778565608 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime73 rfl (divStep 1 prime35422566037 rfl divOne)))

theorem cap20686778565609 : Cap 20686778565609 20 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime13 rfl (divStep 1 prime61 rfl (divStep 1 prime668890567 rfl divOne))))

theorem cap20686778565610 : Cap 20686778565610 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime2068677856561 rfl divOne)))

theorem cap20686778565611 : Cap 20686778565611 10 :=
  divisorCap (by decide)
    (divStep 2 prime41 rfl (divStep 1 prime13577 rfl (divStep 1 prime906403 rfl divOne)))

theorem cap20686778565612 : Cap 20686778565612 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1723898213801 rfl divOne)))

theorem cap20686778565613 : Cap 20686778565613 29 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime67 rfl (divStep 1 prime941 rfl (divStep 1 prime2441 rfl (divStep 1 prime7907 rfl divOne)))))

theorem cap20686778565614 : Cap 20686778565614 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime1151 rfl (divStep 1 prime1283776751 rfl divOne))))

theorem cap20686778565615 : Cap 20686778565615 90 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime37 rfl (divStep 1 prime601 rfl (divStep 1 prime937 rfl (divStep 1 prime22063 rfl divOne))))))

theorem cap20686778565616 : Cap 20686778565616 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime367 rfl (divStep 1 prime3522952753 rfl divOne)))

theorem cap20686778565617 : Cap 20686778565617 29 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime43 rfl (divStep 1 prime193 rfl (divStep 1 prime967 rfl (divStep 1 prime135671 rfl divOne)))))

theorem cap20686778565618 : Cap 20686778565618 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime313436038873 rfl divOne))))

theorem cap20686778565619 : Cap 20686778565619 6 :=
  divisorCap (by decide)
    (divStep 1 prime71 rfl (divStep 1 prime241 rfl (divStep 1 prime1208975429 rfl divOne)))

theorem cap20686778565620 : Cap 20686778565620 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime1034338928281 rfl divOne)))

theorem cap20686778565621 : Cap 20686778565621 58 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime23 rfl (divStep 1 prime59 rfl (divStep 1 prime3947 rfl (divStep 1 prime183919 rfl divOne))))))

theorem cap20686778565622 : Cap 20686778565622 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime29 rfl (divStep 1 prime1621 rfl (divStep 1 prime16925383 rfl divOne)))))

theorem cap20686778565623 : Cap 20686778565623 2 :=
  divisorCap (by decide)
    (divStep 1 prime263 rfl (divStep 1 prime78656952721 rfl divOne))

theorem cap20686778565624 : Cap 20686778565624 52 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime5743 rfl (divStep 1 prime16676323 rfl divOne))))

theorem cap20686778565625 : Cap 20686778565625 8 :=
  divisorCap (by decide)
    (divStep 5 prime5 rfl (divStep 1 prime6619769141 rfl divOne))

theorem cap20686778565626 : Cap 20686778565626 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime107 rfl (divStep 1 prime347 rfl (divStep 1 prime1039 rfl (divStep 1 prime268123 rfl divOne)))))

theorem cap20686778565627 : Cap 20686778565627 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime2633 rfl (divStep 1 prime16183 rfl (divStep 1 prime161831 rfl divOne))))

theorem cap20686778565628 : Cap 20686778565628 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime239 rfl (divStep 1 prime3091269959 rfl divOne))))

theorem cap20686778565629 : Cap 20686778565629 13 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime641 rfl (divStep 1 prime733 rfl (divStep 1 prime4002563 rfl divOne))))

theorem cap20686778565630 : Cap 20686778565630 118 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 3 prime17 rfl (divStep 1 prime53 rfl (divStep 1 prime2648189 rfl divOne))))))

theorem total20686778565600 : Cost 20686778565600 30 936993138 :=
    (stepCost (y:=20686778565600) cap20686778565601
    (stepCost (y:=20686778565601) cap20686778565602
    (stepCost (y:=20686778565602) cap20686778565603
    (stepCost (y:=20686778565603) cap20686778565604
    (stepCost (y:=20686778565604) cap20686778565605
    (stepCost (y:=20686778565605) cap20686778565606
    (stepCost (y:=20686778565606) cap20686778565607
    (stepCost (y:=20686778565607) cap20686778565608
    (stepCost (y:=20686778565608) cap20686778565609
    (stepCost (y:=20686778565609) cap20686778565610
    (stepCost (y:=20686778565610) cap20686778565611
    (stepCost (y:=20686778565611) cap20686778565612
    (stepCost (y:=20686778565612) cap20686778565613
    (stepCost (y:=20686778565613) cap20686778565614
    (stepCost (y:=20686778565614) cap20686778565615
    (stepCost (y:=20686778565615) cap20686778565616
    (stepCost (y:=20686778565616) cap20686778565617
    (stepCost (y:=20686778565617) cap20686778565618
    (stepCost (y:=20686778565618) cap20686778565619
    (stepCost (y:=20686778565619) cap20686778565620
    (stepCost (y:=20686778565620) cap20686778565621
    (stepCost (y:=20686778565621) cap20686778565622
    (stepCost (y:=20686778565622) cap20686778565623
    (stepCost (y:=20686778565623) cap20686778565624
    (stepCost (y:=20686778565624) cap20686778565625
    (stepCost (y:=20686778565625) cap20686778565626
    (stepCost (y:=20686778565626) cap20686778565627
    (stepCost (y:=20686778565627) cap20686778565628
    (stepCost (y:=20686778565628) cap20686778565629
    (stepCost (y:=20686778565629) cap20686778565630
    (tailCost (y:=20686778565630) (s:=4548272) (by decide))))))))))))))))))))))))))))))))

theorem row20686778565600 : Covered 20686778565600 :=
  cover row10343426480640 (guardCost total20686778565600 (by decide)) (by decide)

theorem cap41373251269561 : Cap 41373251269561 0 :=
  divisorCap (by decide)
    (divStep 1 prime41373251269561 rfl divOne)

theorem cap41373251269562 : Cap 41373251269562 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime20686625634781 rfl divOne))

theorem cap41373251269563 : Cap 41373251269563 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime13791083756521 rfl divOne))

theorem cap41373251269564 : Cap 41373251269564 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime10343312817391 rfl divOne))

theorem cap41373251269565 : Cap 41373251269565 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime8274650253913 rfl divOne))

theorem cap41373251269566 : Cap 41373251269566 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1710161 rfl (divStep 1 prime4032101 rfl divOne))))

theorem cap41373251269567 : Cap 41373251269567 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime249727 rfl (divStep 1 prime23667703 rfl divOne)))

theorem cap41373251269568 : Cap 41373251269568 21 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime43 rfl (divStep 1 prime15033884909 rfl divOne)))

theorem cap41373251269569 : Cap 41373251269569 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime13003 rfl (divStep 1 prime353535947 rfl divOne)))

theorem cap41373251269570 : Cap 41373251269570 25 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime1321 rfl (divStep 1 prime284724047 rfl divOne)))))

theorem cap41373251269571 : Cap 41373251269571 5 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime13217 rfl (divStep 1 prime240792751 rfl divOne)))

theorem cap41373251269572 : Cap 41373251269572 88 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime239 rfl (divStep 1 prime22639 rfl (divStep 1 prime37483 rfl divOne))))))

theorem cap41373251269573 : Cap 41373251269573 14 :=
  divisorCap (by decide)
    (divStep 1 prime79 rfl (divStep 1 prime827 rfl (divStep 1 prime4889 rfl (divStep 1 prime129529 rfl divOne))))

theorem cap41373251269574 : Cap 41373251269574 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime7 rfl (divStep 1 prime1811 rfl (divStep 1 prime33302519 rfl divOne))))

theorem cap41373251269575 : Cap 41373251269575 18 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime2707 rfl (divStep 1 prime203784023 rfl divOne))))

theorem cap41373251269576 : Cap 41373251269576 57 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime31 rfl (divStep 1 prime1013 rfl (divStep 1 prime8667721 rfl divOne)))))

theorem cap41373251269577 : Cap 41373251269577 2 :=
  divisorCap (by decide)
    (divStep 1 prime89 rfl (divStep 1 prime464867991793 rfl divOne))

theorem cap41373251269578 : Cap 41373251269578 119 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime59 rfl (divStep 1 prime13691 rfl (divStep 1 prime32707 rfl divOne))))))

theorem cap41373251269579 : Cap 41373251269579 0 :=
  divisorCap (by decide)
    (divStep 1 prime41373251269579 rfl divOne)

theorem cap41373251269580 : Cap 41373251269580 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime2089 rfl (divStep 1 prime7547 rfl (divStep 1 prime131213 rfl divOne)))))

theorem cap41373251269581 : Cap 41373251269581 58 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime881 rfl (divStep 1 prime7069 rfl (divStep 1 prime28759 rfl divOne))))))

theorem cap41373251269582 : Cap 41373251269582 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime41 rfl (divStep 1 prime47 rfl (divStep 1 prime10735145633 rfl divOne))))

theorem cap41373251269583 : Cap 41373251269583 29 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime37 rfl (divStep 1 prime103 rfl (divStep 1 prime271 rfl (divStep 1 prime1741741 rfl divOne)))))

theorem cap41373251269584 : Cap 41373251269584 68 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime101 rfl (divStep 1 prime656468191 rfl divOne)))))

theorem cap41373251269585 : Cap 41373251269585 21 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime53 rfl (divStep 2 prime109 rfl (divStep 1 prime13140769 rfl divOne))))

theorem cap41373251269586 : Cap 41373251269586 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10429 rfl (divStep 1 prime1983567517 rfl divOne)))

theorem cap41373251269587 : Cap 41373251269587 44 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime179 rfl (divStep 1 prime181 rfl (divStep 1 prime6737 rfl (divStep 1 prime21061 rfl divOne)))))

theorem cap41373251269588 : Cap 41373251269588 89 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime97 rfl (divStep 1 prime127 rfl (divStep 1 prime797 rfl (divStep 1 prime150497 rfl divOne))))))

theorem cap41373251269589 : Cap 41373251269589 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime2433720662917 rfl divOne))

theorem total41373251269560 : Cost 41373251269560 29 492562617 :=
    (stepCost (y:=41373251269560) cap41373251269561
    (stepCost (y:=41373251269561) cap41373251269562
    (stepCost (y:=41373251269562) cap41373251269563
    (stepCost (y:=41373251269563) cap41373251269564
    (stepCost (y:=41373251269564) cap41373251269565
    (stepCost (y:=41373251269565) cap41373251269566
    (stepCost (y:=41373251269566) cap41373251269567
    (stepCost (y:=41373251269567) cap41373251269568
    (stepCost (y:=41373251269568) cap41373251269569
    (stepCost (y:=41373251269569) cap41373251269570
    (stepCost (y:=41373251269570) cap41373251269571
    (stepCost (y:=41373251269571) cap41373251269572
    (stepCost (y:=41373251269572) cap41373251269573
    (stepCost (y:=41373251269573) cap41373251269574
    (stepCost (y:=41373251269574) cap41373251269575
    (stepCost (y:=41373251269575) cap41373251269576
    (stepCost (y:=41373251269576) cap41373251269577
    (stepCost (y:=41373251269577) cap41373251269578
    (stepCost (y:=41373251269578) cap41373251269579
    (stepCost (y:=41373251269579) cap41373251269580
    (stepCost (y:=41373251269580) cap41373251269581
    (stepCost (y:=41373251269581) cap41373251269582
    (stepCost (y:=41373251269582) cap41373251269583
    (stepCost (y:=41373251269583) cap41373251269584
    (stepCost (y:=41373251269584) cap41373251269585
    (stepCost (y:=41373251269585) cap41373251269586
    (stepCost (y:=41373251269586) cap41373251269587
    (stepCost (y:=41373251269587) cap41373251269588
    (stepCost (y:=41373251269588) cap41373251269589
    (tailCost (y:=41373251269589) (s:=6432204) (by decide)))))))))))))))))))))))))))))))

theorem row41373251269560 : Covered 41373251269560 :=
  cover row20686778565600 (guardCost total41373251269560 (by decide)) (by decide)

theorem cap82746254627401 : Cap 82746254627401 0 :=
  divisorCap (by decide)
    (divStep 1 prime82746254627401 rfl divOne)

theorem cap82746254627402 : Cap 82746254627402 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime41373127313701 rfl divOne))

theorem cap82746254627403 : Cap 82746254627403 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime27582084875801 rfl divOne))

theorem cap82746254627404 : Cap 82746254627404 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime20686563656851 rfl divOne))

theorem cap82746254627405 : Cap 82746254627405 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime16549250925481 rfl divOne))

theorem cap82746254627406 : Cap 82746254627406 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime4597014145967 rfl divOne)))

theorem cap82746254627407 : Cap 82746254627407 12 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime29 rfl (divStep 1 prime36791 rfl (divStep 1 prime11079259 rfl divOne))))

theorem cap82746254627408 : Cap 82746254627408 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime909971 rfl (divStep 1 prime5683303 rfl divOne)))

theorem cap82746254627409 : Cap 82746254627409 60 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime43 rfl (divStep 1 prime283 rfl (divStep 1 prime1613 rfl (divStep 1 prime45329 rfl divOne))))))

theorem cap82746254627410 : Cap 82746254627410 56 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime23 rfl (divStep 1 prime59 rfl (divStep 1 prime554339483 rfl divOne))))))

theorem cap82746254627411 : Cap 82746254627411 2 :=
  divisorCap (by decide)
    (divStep 1 prime1142159 rfl (divStep 1 prime72447229 rfl divOne))

theorem cap82746254627412 : Cap 82746254627412 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime149 rfl (divStep 1 prime727 rfl (divStep 1 prime63657037 rfl divOne)))))

theorem cap82746254627413 : Cap 82746254627413 4 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime17 rfl (divStep 1 prime374417441753 rfl divOne)))

theorem cap82746254627414 : Cap 82746254627414 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime457 rfl (divStep 1 prime12933143893 rfl divOne))))

theorem cap82746254627415 : Cap 82746254627415 6 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime1838805658387 rfl divOne)))

theorem cap82746254627416 : Cap 82746254627416 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime41 rfl (divStep 1 prime252275166547 rfl divOne)))

theorem cap82746254627417 : Cap 82746254627417 14 :=
  divisorCap (by decide)
    (divStep 1 prime1871 rfl (divStep 1 prime2423 rfl (divStep 1 prime2683 rfl (divStep 1 prime6803 rfl divOne))))

theorem cap82746254627418 : Cap 82746254627418 42 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 2 prime19 rfl (divStep 1 prime47 rfl (divStep 1 prime812815609 rfl divOne)))))

theorem cap82746254627419 : Cap 82746254627419 2 :=
  divisorCap (by decide)
    (divStep 1 prime916109 rfl (divStep 1 prime90323591 rfl divOne))

theorem cap82746254627420 : Cap 82746254627420 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime71 rfl (divStep 1 prime1291 rfl (divStep 1 prime45137111 rfl divOne)))))

theorem cap82746254627421 : Cap 82746254627421 18 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime51172699213 rfl divOne))))

theorem cap82746254627422 : Cap 82746254627422 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime41373127313711 rfl divOne))

theorem cap82746254627423 : Cap 82746254627423 2 :=
  divisorCap (by decide)
    (divStep 1 prime3529 rfl (divStep 1 prime23447507687 rfl divOne))

theorem cap82746254627424 : Cap 82746254627424 58 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 5 prime3 rfl (divStep 1 prime10641236449 rfl divOne)))

theorem cap82746254627425 : Cap 82746254627425 8 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime331 rfl (divStep 1 prime9999547387 rfl divOne)))

theorem cap82746254627426 : Cap 82746254627426 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime73 rfl (divStep 1 prime157 rfl (divStep 1 prime277685041 rfl divOne)))))

theorem cap82746254627427 : Cap 82746254627427 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime482767 rfl (divStep 1 prime57133327 rfl divOne)))

theorem cap82746254627428 : Cap 82746254627428 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime2955223379551 rfl divOne)))

theorem cap82746254627429 : Cap 82746254627429 30 :=
  divisorCap (by decide)
    (divStep 1 prime79 rfl (divStep 1 prime89 rfl (divStep 1 prime127 rfl (divStep 1 prime593 rfl (divStep 1 prime156269 rfl divOne)))))

theorem cap82746254627430 : Cap 82746254627430 246 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime17 rfl (divStep 1 prime53 rfl (divStep 1 prime499 rfl (divStep 1 prime1907 rfl (divStep 1 prime3217 rfl divOne))))))))

theorem total82746254627400 : Cost 82746254627400 30 1030203140 :=
    (stepCost (y:=82746254627400) cap82746254627401
    (stepCost (y:=82746254627401) cap82746254627402
    (stepCost (y:=82746254627402) cap82746254627403
    (stepCost (y:=82746254627403) cap82746254627404
    (stepCost (y:=82746254627404) cap82746254627405
    (stepCost (y:=82746254627405) cap82746254627406
    (stepCost (y:=82746254627406) cap82746254627407
    (stepCost (y:=82746254627407) cap82746254627408
    (stepCost (y:=82746254627408) cap82746254627409
    (stepCost (y:=82746254627409) cap82746254627410
    (stepCost (y:=82746254627410) cap82746254627411
    (stepCost (y:=82746254627411) cap82746254627412
    (stepCost (y:=82746254627412) cap82746254627413
    (stepCost (y:=82746254627413) cap82746254627414
    (stepCost (y:=82746254627414) cap82746254627415
    (stepCost (y:=82746254627415) cap82746254627416
    (stepCost (y:=82746254627416) cap82746254627417
    (stepCost (y:=82746254627417) cap82746254627418
    (stepCost (y:=82746254627418) cap82746254627419
    (stepCost (y:=82746254627419) cap82746254627420
    (stepCost (y:=82746254627420) cap82746254627421
    (stepCost (y:=82746254627421) cap82746254627422
    (stepCost (y:=82746254627422) cap82746254627423
    (stepCost (y:=82746254627423) cap82746254627424
    (stepCost (y:=82746254627424) cap82746254627425
    (stepCost (y:=82746254627425) cap82746254627426
    (stepCost (y:=82746254627426) cap82746254627427
    (stepCost (y:=82746254627427) cap82746254627428
    (stepCost (y:=82746254627428) cap82746254627429
    (stepCost (y:=82746254627429) cap82746254627430
    (tailCost (y:=82746254627430) (s:=9096496) (by decide))))))))))))))))))))))))))))))))

theorem row82746254627400 : Covered 82746254627400 :=
  cover row41373251269560 (guardCost total82746254627400 (by decide)) (by decide)

theorem cap165492497901361 : Cap 165492497901361 0 :=
  divisorCap (by decide)
    (divStep 1 prime165492497901361 rfl divOne)

theorem cap165492497901362 : Cap 165492497901362 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime82746248950681 rfl divOne))

theorem cap165492497901363 : Cap 165492497901363 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime55164165967121 rfl divOne))

theorem cap165492497901364 : Cap 165492497901364 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime41373124475341 rfl divOne))

theorem cap165492497901365 : Cap 165492497901365 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime33098499580273 rfl divOne))

theorem cap165492497901366 : Cap 165492497901366 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime9194027661187 rfl divOne)))

theorem cap165492497901367 : Cap 165492497901367 27 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime19 rfl (divStep 1 prime109609 rfl (divStep 1 prime873247 rfl divOne)))))

theorem cap165492497901368 : Cap 165492497901368 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime1880596567061 rfl divOne)))

theorem cap165492497901369 : Cap 165492497901369 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime856897 rfl (divStep 1 prime64376659 rfl divOne)))

theorem cap165492497901370 : Cap 165492497901370 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime67 rfl (divStep 1 prime247003728211 rfl divOne))))

theorem cap165492497901371 : Cap 165492497901371 2 :=
  divisorCap (by decide)
    (divStep 1 prime11939821 rfl (divStep 1 prime13860551 rfl divOne))

theorem cap165492497901372 : Cap 165492497901372 376 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime71 rfl (divStep 1 prime83 rfl (divStep 1 prime313 rfl (divStep 1 prime347 rfl (divStep 1 prime743 rfl divOne))))))))

theorem cap165492497901373 : Cap 165492497901373 6 :=
  divisorCap (by decide)
    (divStep 1 prime79 rfl (divStep 1 prime280817 rfl (divStep 1 prime7459811 rfl divOne)))

theorem cap165492497901374 : Cap 165492497901374 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime88003 rfl (divStep 1 prime134323747 rfl divOne))))

theorem cap165492497901375 : Cap 165492497901375 248 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 3 prime5 rfl (divStep 1 prime47 rfl (divStep 1 prime61 rfl (divStep 1 prime811 rfl (divStep 1 prime21089 rfl divOne))))))

theorem cap165492497901376 : Cap 165492497901376 103 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime23 rfl (divStep 1 prime173 rfl (divStep 1 prime38227463 rfl divOne)))))

theorem cap165492497901377 : Cap 165492497901377 6 :=
  divisorCap (by decide)
    (divStep 1 prime1373 rfl (divStep 1 prime74021 rfl (divStep 1 prime1628369 rfl divOne)))

theorem cap165492497901378 : Cap 165492497901378 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime106867 rfl (divStep 1 prime8325719 rfl divOne)))))

theorem cap165492497901379 : Cap 165492497901379 1 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime15044772536489 rfl divOne))

theorem cap165492497901380 : Cap 165492497901380 87 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime2293 rfl (divStep 1 prime11657 rfl (divStep 1 prime23813 rfl divOne))))))

theorem cap165492497901381 : Cap 165492497901381 27 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime73 rfl (divStep 1 prime2113 rfl (divStep 1 prime51090089 rfl divOne)))))

theorem cap165492497901382 : Cap 165492497901382 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime101 rfl (divStep 1 prime18041 rfl (divStep 1 prime45411551 rfl divOne))))

theorem cap165492497901383 : Cap 165492497901383 6 :=
  divisorCap (by decide)
    (divStep 1 prime7433 rfl (divStep 1 prime111427 rfl (divStep 1 prime199813 rfl divOne)))

theorem cap165492497901384 : Cap 165492497901384 37 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime163 rfl (divStep 1 prime14101269419 rfl divOne))))

theorem cap165492497901385 : Cap 165492497901385 13 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime2281 rfl (divStep 1 prime2549 rfl (divStep 1 prime5692633 rfl divOne))))

theorem cap165492497901386 : Cap 165492497901386 8 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime19 rfl (divStep 1 prime229213986013 rfl divOne)))

theorem cap165492497901387 : Cap 165492497901387 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime37 rfl (divStep 1 prime1044833 rfl (divStep 1 prime1426949 rfl divOne))))

theorem cap165492497901388 : Cap 165492497901388 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime103 rfl (divStep 1 prime57382974307 rfl divOne))))

theorem cap165492497901389 : Cap 165492497901389 2 :=
  divisorCap (by decide)
    (divStep 1 prime887 rfl (divStep 1 prime186575533147 rfl divOne))

theorem cap165492497901390 : Cap 165492497901390 53 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime619 rfl (divStep 1 prime810165457 rfl divOne))))))

theorem cap165492497901391 : Cap 165492497901391 6 :=
  divisorCap (by decide)
    (divStep 1 prime59 rfl (divStep 1 prime17903 rfl (divStep 1 prime156675283 rfl divOne)))

theorem cap165492497901392 : Cap 165492497901392 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime20681 rfl (divStep 1 prime500134477 rfl divOne)))

theorem cap165492497901393 : Cap 165492497901393 42 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime17 rfl (divStep 1 prime7753 rfl (divStep 1 prime10731829 rfl divOne)))))

theorem total165492497901360 : Cost 165492497901360 33 8439941524 :=
    (stepCost (y:=165492497901360) cap165492497901361
    (stepCost (y:=165492497901361) cap165492497901362
    (stepCost (y:=165492497901362) cap165492497901363
    (stepCost (y:=165492497901363) cap165492497901364
    (stepCost (y:=165492497901364) cap165492497901365
    (stepCost (y:=165492497901365) cap165492497901366
    (stepCost (y:=165492497901366) cap165492497901367
    (stepCost (y:=165492497901367) cap165492497901368
    (stepCost (y:=165492497901368) cap165492497901369
    (stepCost (y:=165492497901369) cap165492497901370
    (stepCost (y:=165492497901370) cap165492497901371
    (stepCost (y:=165492497901371) cap165492497901372
    (stepCost (y:=165492497901372) cap165492497901373
    (stepCost (y:=165492497901373) cap165492497901374
    (stepCost (y:=165492497901374) cap165492497901375
    (stepCost (y:=165492497901375) cap165492497901376
    (stepCost (y:=165492497901376) cap165492497901377
    (stepCost (y:=165492497901377) cap165492497901378
    (stepCost (y:=165492497901378) cap165492497901379
    (stepCost (y:=165492497901379) cap165492497901380
    (stepCost (y:=165492497901380) cap165492497901381
    (stepCost (y:=165492497901381) cap165492497901382
    (stepCost (y:=165492497901382) cap165492497901383
    (stepCost (y:=165492497901383) cap165492497901384
    (stepCost (y:=165492497901384) cap165492497901385
    (stepCost (y:=165492497901385) cap165492497901386
    (stepCost (y:=165492497901386) cap165492497901387
    (stepCost (y:=165492497901387) cap165492497901388
    (stepCost (y:=165492497901388) cap165492497901389
    (stepCost (y:=165492497901389) cap165492497901390
    (stepCost (y:=165492497901390) cap165492497901391
    (stepCost (y:=165492497901391) cap165492497901392
    (stepCost (y:=165492497901392) cap165492497901393
    (tailCost (y:=165492497901393) (s:=12864388) (by decide)))))))))))))))))))))))))))))))))))

theorem row165492497901360 : Covered 165492497901360 :=
  cover row82746254627400 (guardCost total165492497901360 (by decide)) (by decide)

theorem cap330984935106841 : Cap 330984935106841 0 :=
  divisorCap (by decide)
    (divStep 1 prime330984935106841 rfl divOne)

theorem cap330984935106842 : Cap 330984935106842 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime165492467553421 rfl divOne))

theorem cap330984935106843 : Cap 330984935106843 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime110328311702281 rfl divOne))

theorem cap330984935106844 : Cap 330984935106844 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime82746233776711 rfl divOne))

theorem cap330984935106845 : Cap 330984935106845 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime66196987021369 rfl divOne))

theorem cap330984935106846 : Cap 330984935106846 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime1902212270729 rfl divOne))))

theorem cap330984935106847 : Cap 330984935106847 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime479 rfl (divStep 1 prime98713073399 rfl divOne)))

theorem cap330984935106848 : Cap 330984935106848 15 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime940298111099 rfl divOne)))

theorem cap330984935106849 : Cap 330984935106849 44 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime41 rfl (divStep 1 prime1993 rfl (divStep 1 prime12157 rfl (divStep 1 prime37021 rfl divOne)))))

theorem cap330984935106850 : Cap 330984935106850 18 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime9221 rfl (divStep 1 prime717893797 rfl divOne))))

theorem cap330984935106851 : Cap 330984935106851 0 :=
  divisorCap (by decide)
    (divStep 1 prime330984935106851 rfl divOne)

theorem cap330984935106852 : Cap 330984935106852 39 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime239 rfl (divStep 1 prime8877398753 rfl divOne)))))

theorem cap330984935106853 : Cap 330984935106853 13 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime53 rfl (divStep 1 prime3001 rfl (divStep 1 prime122410153 rfl divOne))))

theorem cap330984935106854 : Cap 330984935106854 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime19 rfl (divStep 1 prime1244304267319 rfl divOne))))

theorem cap330984935106855 : Cap 330984935106855 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime643 rfl (divStep 1 prime34316737699 rfl divOne))))

theorem cap330984935106856 : Cap 330984935106856 58 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime47 rfl (divStep 1 prime52691 rfl (divStep 1 prime726367 rfl divOne)))))

theorem cap330984935106857 : Cap 330984935106857 6 :=
  divisorCap (by decide)
    (divStep 1 prime251 rfl (divStep 1 prime266177 rfl (divStep 1 prime4954091 rfl divOne)))

theorem cap330984935106858 : Cap 330984935106858 56 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime229 rfl (divStep 1 prime41759 rfl (divStep 1 prime640957 rfl divOne)))))

theorem cap330984935106859 : Cap 330984935106859 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime17011 rfl (divStep 1 prime1768828379 rfl divOne)))

theorem cap330984935106860 : Cap 330984935106860 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime359 rfl (divStep 1 prime499 rfl (divStep 1 prime92381123 rfl divOne)))))

theorem cap330984935106861 : Cap 330984935106861 27 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime179 rfl (divStep 1 prime467 rfl (divStep 1 prime188546737 rfl divOne)))))

theorem cap330984935106862 : Cap 330984935106862 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2543 rfl (divStep 1 prime65077651417 rfl divOne)))

theorem cap330984935106863 : Cap 330984935106863 2 :=
  divisorCap (by decide)
    (divStep 1 prime15065683 rfl (divStep 1 prime21969461 rfl divOne))

theorem cap330984935106864 : Cap 330984935106864 69 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime37 rfl (divStep 1 prime6011786819 rfl divOne)))))

theorem cap330984935106865 : Cap 330984935106865 28 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime349 rfl (divStep 1 prime1987 rfl (divStep 1 prime7342967 rfl divOne)))))

theorem cap330984935106866 : Cap 330984935106866 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime199 rfl (divStep 1 prime1609 rfl (divStep 1 prime3719 rfl (divStep 1 prime138977 rfl divOne)))))

theorem cap330984935106867 : Cap 330984935106867 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime2919107 rfl (divStep 1 prime12598409 rfl divOne)))

theorem cap330984935106868 : Cap 330984935106868 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime97 rfl (divStep 1 prime121864850923 rfl divOne))))

theorem cap330984935106869 : Cap 330984935106869 6 :=
  divisorCap (by decide)
    (divStep 1 prime137 rfl (divStep 1 prime15413 rfl (divStep 1 prime156747449 rfl divOne)))

theorem cap330984935106870 : Cap 330984935106870 116 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime17 rfl (divStep 1 prime877 rfl (divStep 1 prime67273771 rfl divOne)))))))

theorem total330984935106840 : Cost 330984935106840 30 1004835928 :=
    (stepCost (y:=330984935106840) cap330984935106841
    (stepCost (y:=330984935106841) cap330984935106842
    (stepCost (y:=330984935106842) cap330984935106843
    (stepCost (y:=330984935106843) cap330984935106844
    (stepCost (y:=330984935106844) cap330984935106845
    (stepCost (y:=330984935106845) cap330984935106846
    (stepCost (y:=330984935106846) cap330984935106847
    (stepCost (y:=330984935106847) cap330984935106848
    (stepCost (y:=330984935106848) cap330984935106849
    (stepCost (y:=330984935106849) cap330984935106850
    (stepCost (y:=330984935106850) cap330984935106851
    (stepCost (y:=330984935106851) cap330984935106852
    (stepCost (y:=330984935106852) cap330984935106853
    (stepCost (y:=330984935106853) cap330984935106854
    (stepCost (y:=330984935106854) cap330984935106855
    (stepCost (y:=330984935106855) cap330984935106856
    (stepCost (y:=330984935106856) cap330984935106857
    (stepCost (y:=330984935106857) cap330984935106858
    (stepCost (y:=330984935106858) cap330984935106859
    (stepCost (y:=330984935106859) cap330984935106860
    (stepCost (y:=330984935106860) cap330984935106861
    (stepCost (y:=330984935106861) cap330984935106862
    (stepCost (y:=330984935106862) cap330984935106863
    (stepCost (y:=330984935106863) cap330984935106864
    (stepCost (y:=330984935106864) cap330984935106865
    (stepCost (y:=330984935106865) cap330984935106866
    (stepCost (y:=330984935106866) cap330984935106867
    (stepCost (y:=330984935106867) cap330984935106868
    (stepCost (y:=330984935106868) cap330984935106869
    (stepCost (y:=330984935106869) cap330984935106870
    (tailCost (y:=330984935106870) (s:=18192991) (by decide))))))))))))))))))))))))))))))))

theorem row330984935106840 : Covered 330984935106840 :=
  cover row165492497901360 (guardCost total330984935106840 (by decide)) (by decide)

theorem cap661969296928801 : Cap 661969296928801 0 :=
  divisorCap (by decide)
    (divStep 1 prime661969296928801 rfl divOne)

theorem cap661969296928802 : Cap 661969296928802 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime330984648464401 rfl divOne))

theorem cap661969296928803 : Cap 661969296928803 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime220656432309601 rfl divOne))

theorem cap661969296928804 : Cap 661969296928804 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime165492324232201 rfl divOne))

theorem cap661969296928805 : Cap 661969296928805 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime132393859385761 rfl divOne))

theorem cap661969296928806 : Cap 661969296928806 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime3558974714671 rfl divOne))))

theorem cap661969296928807 : Cap 661969296928807 21 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime89 rfl (divStep 1 prime127951 rfl (divStep 1 prime1186337 rfl divOne))))

theorem cap661969296928808 : Cap 661969296928808 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime7522378374191 rfl divOne)))

theorem cap661969296928809 : Cap 661969296928809 19 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime37 rfl (divStep 1 prime116935046269 rfl divOne))))

theorem cap661969296928810 : Cap 661969296928810 25 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime4111 rfl (divStep 1 prime1238645467 rfl divOne)))))

theorem cap661969296928811 : Cap 661969296928811 14 :=
  divisorCap (by decide)
    (divStep 1 prime179 rfl (divStep 1 prime3457 rfl (divStep 1 prime3851 rfl (divStep 1 prime277787 rfl divOne))))

theorem cap661969296928812 : Cap 661969296928812 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime55164108077401 rfl divOne)))

theorem cap661969296928813 : Cap 661969296928813 2 :=
  divisorCap (by decide)
    (divStep 1 prime13361977 rfl (divStep 1 prime49541269 rfl divOne))

theorem cap661969296928814 : Cap 661969296928814 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime43 rfl (divStep 1 prime434743 rfl (divStep 1 prime2529349 rfl divOne)))))

theorem cap661969296928815 : Cap 661969296928815 59 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime47 rfl (divStep 1 prime3923 rfl (divStep 1 prime5209 rfl (divStep 1 prime45949 rfl divOne))))))

theorem cap661969296928816 : Cap 661969296928816 13 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime1426657967519 rfl divOne)))

theorem cap661969296928817 : Cap 661969296928817 1 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime34840489312043 rfl divOne))

theorem cap661969296928818 : Cap 661969296928818 56 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime53 rfl (divStep 1 prime2459 rfl (divStep 1 prime94061021 rfl divOne)))))

theorem cap661969296928819 : Cap 661969296928819 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime1187 rfl (divStep 1 prime50698422067 rfl divOne)))

theorem cap661969296928820 : Cap 661969296928820 185 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime41 rfl (divStep 1 prime107 rfl (divStep 1 prime1409 rfl (divStep 1 prime1637 rfl (divStep 1 prime3271 rfl divOne)))))))

theorem cap661969296928821 : Cap 661969296928821 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime1097 rfl (divStep 1 prime28735047833 rfl divOne))))

theorem cap661969296928822 : Cap 661969296928822 4 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime14390636889757 rfl divOne)))

theorem cap661969296928823 : Cap 661969296928823 5 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime108887 rfl (divStep 1 prime467647333 rfl divOne)))

theorem cap661969296928824 : Cap 661969296928824 23 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime4130573 rfl (divStep 1 prime6677537 rfl divOne))))

theorem cap661969296928825 : Cap 661969296928825 8 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime3793 rfl (divStep 1 prime6980957521 rfl divOne)))

theorem cap661969296928826 : Cap 661969296928826 28 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime59 rfl (divStep 1 prime7417 rfl (divStep 1 prime44491663 rfl divOne)))))

theorem cap661969296928827 : Cap 661969296928827 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime73552144103203 rfl divOne))

theorem cap661969296928828 : Cap 661969296928828 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime4521761 rfl (divStep 1 prime5228441 rfl divOne))))

theorem cap661969296928829 : Cap 661969296928829 0 :=
  divisorCap (by decide)
    (divStep 1 prime661969296928829 rfl divOne)

theorem cap661969296928830 : Cap 661969296928830 53 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime353 rfl (divStep 1 prime5682627667 rfl divOne))))))

theorem cap661969296928831 : Cap 661969296928831 2 :=
  divisorCap (by decide)
    (divStep 1 prime4663793 rfl (divStep 1 prime141937967 rfl divOne))

theorem cap661969296928832 : Cap 661969296928832 7 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime10343270264513 rfl divOne))

theorem cap661969296928833 : Cap 661969296928833 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime220656432309611 rfl divOne))

theorem total661969296928800 : Cost 661969296928800 33 8303000155 :=
    (stepCost (y:=661969296928800) cap661969296928801
    (stepCost (y:=661969296928801) cap661969296928802
    (stepCost (y:=661969296928802) cap661969296928803
    (stepCost (y:=661969296928803) cap661969296928804
    (stepCost (y:=661969296928804) cap661969296928805
    (stepCost (y:=661969296928805) cap661969296928806
    (stepCost (y:=661969296928806) cap661969296928807
    (stepCost (y:=661969296928807) cap661969296928808
    (stepCost (y:=661969296928808) cap661969296928809
    (stepCost (y:=661969296928809) cap661969296928810
    (stepCost (y:=661969296928810) cap661969296928811
    (stepCost (y:=661969296928811) cap661969296928812
    (stepCost (y:=661969296928812) cap661969296928813
    (stepCost (y:=661969296928813) cap661969296928814
    (stepCost (y:=661969296928814) cap661969296928815
    (stepCost (y:=661969296928815) cap661969296928816
    (stepCost (y:=661969296928816) cap661969296928817
    (stepCost (y:=661969296928817) cap661969296928818
    (stepCost (y:=661969296928818) cap661969296928819
    (stepCost (y:=661969296928819) cap661969296928820
    (stepCost (y:=661969296928820) cap661969296928821
    (stepCost (y:=661969296928821) cap661969296928822
    (stepCost (y:=661969296928822) cap661969296928823
    (stepCost (y:=661969296928823) cap661969296928824
    (stepCost (y:=661969296928824) cap661969296928825
    (stepCost (y:=661969296928825) cap661969296928826
    (stepCost (y:=661969296928826) cap661969296928827
    (stepCost (y:=661969296928827) cap661969296928828
    (stepCost (y:=661969296928828) cap661969296928829
    (stepCost (y:=661969296928829) cap661969296928830
    (stepCost (y:=661969296928830) cap661969296928831
    (stepCost (y:=661969296928831) cap661969296928832
    (stepCost (y:=661969296928832) cap661969296928833
    (tailCost (y:=661969296928833) (s:=25728763) (by decide)))))))))))))))))))))))))))))))))))

theorem row661969296928800 : Covered 661969296928800 :=
  cover row330984935106840 (guardCost total661969296928800 (by decide)) (by decide)

theorem cap1323938390682601 : Cap 1323938390682601 0 :=
  divisorCap (by decide)
    (divStep 1 prime1323938390682601 rfl divOne)

theorem cap1323938390682602 : Cap 1323938390682602 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime661969195341301 rfl divOne))

theorem cap1323938390682603 : Cap 1323938390682603 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime441312796894201 rfl divOne))

theorem cap1323938390682604 : Cap 1323938390682604 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime330984597670651 rfl divOne))

theorem cap1323938390682605 : Cap 1323938390682605 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime264787678136521 rfl divOne))

theorem cap1323938390682606 : Cap 1323938390682606 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime220656398447101 rfl divOne)))

theorem cap1323938390682607 : Cap 1323938390682607 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime40483 rfl (divStep 1 prime4671937747 rfl divOne)))

theorem cap1323938390682608 : Cap 1323938390682608 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime743 rfl (divStep 1 prime111367630441 rfl divOne)))

theorem cap1323938390682609 : Cap 1323938390682609 34 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime71 rfl (divStep 1 prime17708470643 rfl divOne))))

theorem cap1323938390682610 : Cap 1323938390682610 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime5309 rfl (divStep 1 prime24937622729 rfl divOne))))

theorem cap1323938390682611 : Cap 1323938390682611 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime17 rfl (divStep 1 prime79 rfl (divStep 1 prime89618790407 rfl divOne))))

theorem cap1323938390682612 : Cap 1323938390682612 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime416159 rfl (divStep 1 prime265110689 rfl divOne))))

theorem cap1323938390682613 : Cap 1323938390682613 5 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime53 rfl (divStep 1 prime1086085636327 rfl divOne)))

theorem cap1323938390682614 : Cap 1323938390682614 59 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime73 rfl (divStep 1 prime271 rfl (divStep 1 prime883 rfl (divStep 1 prime5413609 rfl divOne))))))

theorem cap1323938390682615 : Cap 1323938390682615 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime125693 rfl (divStep 1 prime702207437 rfl divOne))))

theorem cap1323938390682616 : Cap 1323938390682616 26 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime107 rfl (divStep 1 prime81402999919 rfl divOne))))

theorem cap1323938390682617 : Cap 1323938390682617 13 :=
  divisorCap (by decide)
    (divStep 1 prime29 rfl (divStep 1 prime397 rfl (divStep 1 prime521 rfl (divStep 1 prime220719929 rfl divOne))))

theorem cap1323938390682618 : Cap 1323938390682618 41 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime157 rfl (divStep 1 prime919 rfl (divStep 1 prime509776847 rfl divOne)))))

theorem cap1323938390682619 : Cap 1323938390682619 2 :=
  divisorCap (by decide)
    (divStep 1 prime858821 rfl (divStep 1 prime1541576639 rfl divOne))

theorem cap1323938390682620 : Cap 1323938390682620 40 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime31 rfl (divStep 1 prime28027 rfl (divStep 1 prime76190263 rfl divOne)))))

theorem cap1323938390682621 : Cap 1323938390682621 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime63044685270601 rfl divOne)))

theorem cap1323938390682622 : Cap 1323938390682622 57 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime113 rfl (divStep 1 prime56893 rfl (divStep 1 prime720053 rfl divOne))))))

theorem cap1323938390682623 : Cap 1323938390682623 2 :=
  divisorCap (by decide)
    (divStep 1 prime168737 rfl (divStep 1 prime7846165279 rfl divOne))

theorem cap1323938390682624 : Cap 1323938390682624 165 :=
  divisorCap (by decide)
    (divStep 10 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime139 rfl (divStep 1 prime4801 rfl (divStep 1 prime645803 rfl divOne)))))

theorem cap1323938390682625 : Cap 1323938390682625 12 :=
  divisorCap (by decide)
    (divStep 3 prime5 rfl (divStep 1 prime131 rfl (divStep 1 prime80851199431 rfl divOne)))

theorem cap1323938390682626 : Cap 1323938390682626 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime37 rfl (divStep 1 prime193 rfl (divStep 1 prime313 rfl (divStep 1 prime296165461 rfl divOne)))))

theorem cap1323938390682627 : Cap 1323938390682627 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime37039 rfl (divStep 1 prime3971604677 rfl divOne)))

theorem cap1323938390682628 : Cap 1323938390682628 88 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime43 rfl (divStep 1 prime1087 rfl (divStep 1 prime59506283 rfl divOne))))))

theorem cap1323938390682629 : Cap 1323938390682629 2 :=
  divisorCap (by decide)
    (divStep 1 prime89 rfl (divStep 1 prime14875712254861 rfl divOne))

theorem cap1323938390682630 : Cap 1323938390682630 7 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime44131279689421 rfl divOne))))

theorem total1323938390682600 : Cost 1323938390682600 30 893433753 :=
    (stepCost (y:=1323938390682600) cap1323938390682601
    (stepCost (y:=1323938390682601) cap1323938390682602
    (stepCost (y:=1323938390682602) cap1323938390682603
    (stepCost (y:=1323938390682603) cap1323938390682604
    (stepCost (y:=1323938390682604) cap1323938390682605
    (stepCost (y:=1323938390682605) cap1323938390682606
    (stepCost (y:=1323938390682606) cap1323938390682607
    (stepCost (y:=1323938390682607) cap1323938390682608
    (stepCost (y:=1323938390682608) cap1323938390682609
    (stepCost (y:=1323938390682609) cap1323938390682610
    (stepCost (y:=1323938390682610) cap1323938390682611
    (stepCost (y:=1323938390682611) cap1323938390682612
    (stepCost (y:=1323938390682612) cap1323938390682613
    (stepCost (y:=1323938390682613) cap1323938390682614
    (stepCost (y:=1323938390682614) cap1323938390682615
    (stepCost (y:=1323938390682615) cap1323938390682616
    (stepCost (y:=1323938390682616) cap1323938390682617
    (stepCost (y:=1323938390682617) cap1323938390682618
    (stepCost (y:=1323938390682618) cap1323938390682619
    (stepCost (y:=1323938390682619) cap1323938390682620
    (stepCost (y:=1323938390682620) cap1323938390682621
    (stepCost (y:=1323938390682621) cap1323938390682622
    (stepCost (y:=1323938390682622) cap1323938390682623
    (stepCost (y:=1323938390682623) cap1323938390682624
    (stepCost (y:=1323938390682624) cap1323938390682625
    (stepCost (y:=1323938390682625) cap1323938390682626
    (stepCost (y:=1323938390682626) cap1323938390682627
    (stepCost (y:=1323938390682627) cap1323938390682628
    (stepCost (y:=1323938390682628) cap1323938390682629
    (stepCost (y:=1323938390682629) cap1323938390682630
    (tailCost (y:=1323938390682630) (s:=36385964) (by decide))))))))))))))))))))))))))))))))

theorem row1323938390682600 : Covered 1323938390682600 :=
  cover row661969296928800 (guardCost total1323938390682600 (by decide)) (by decide)

theorem cap2647876736875441 : Cap 2647876736875441 0 :=
  divisorCap (by decide)
    (divStep 1 prime2647876736875441 rfl divOne)

theorem cap2647876736875442 : Cap 2647876736875442 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime1323938368437721 rfl divOne))

theorem cap2647876736875443 : Cap 2647876736875443 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime882625578958481 rfl divOne))

theorem cap2647876736875444 : Cap 2647876736875444 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime661969184218861 rfl divOne))

theorem cap2647876736875445 : Cap 2647876736875445 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime529575347375089 rfl divOne))

theorem cap2647876736875446 : Cap 2647876736875446 17 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime1889 rfl (divStep 1 prime77874146723 rfl divOne))))

theorem cap2647876736875447 : Cap 2647876736875447 4 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime34388009569811 rfl divOne)))

theorem cap2647876736875448 : Cap 2647876736875448 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime25460353239187 rfl divOne)))

theorem cap2647876736875449 : Cap 2647876736875449 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime113 rfl (divStep 1 prime7810845831491 rfl divOne)))

theorem cap2647876736875450 : Cap 2647876736875450 18 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime1359719 rfl (divStep 1 prime38947411 rfl divOne))))

theorem cap2647876736875451 : Cap 2647876736875451 6 :=
  divisorCap (by decide)
    (divStep 1 prime73 rfl (divStep 1 prime16229 rfl (divStep 1 prime2235028903 rfl divOne)))

theorem cap2647876736875452 : Cap 2647876736875452 40 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime23 rfl (divStep 1 prime436529 rfl (divStep 1 prime21977363 rfl divOne)))))

theorem cap2647876736875453 : Cap 2647876736875453 6 :=
  divisorCap (by decide)
    (divStep 1 prime37 rfl (divStep 1 prime1367 rfl (divStep 1 prime52351306607 rfl divOne)))

theorem cap2647876736875454 : Cap 2647876736875454 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime61 rfl (divStep 1 prime3100558239901 rfl divOne))))

theorem cap2647876736875455 : Cap 2647876736875455 57 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime1567 rfl (divStep 1 prime7193 rfl (divStep 1 prime1740143 rfl divOne)))))

theorem cap2647876736875456 : Cap 2647876736875456 7 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime41373074013679 rfl divOne))

theorem cap2647876736875457 : Cap 2647876736875457 5 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime676009 rfl (divStep 1 prime230407369 rfl divOne)))

theorem cap2647876736875458 : Cap 2647876736875458 57 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime67 rfl (divStep 1 prime223 rfl (divStep 1 prime2685184693 rfl divOne))))))

theorem cap2647876736875459 : Cap 2647876736875459 5 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime33199 rfl (divStep 1 prime4197775039 rfl divOne)))

theorem cap2647876736875460 : Cap 2647876736875460 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime283 rfl (divStep 1 prime4679 rfl (divStep 1 prime99983489 rfl divOne)))))

theorem cap2647876736875461 : Cap 2647876736875461 26 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime211 rfl (divStep 1 prime45967688087 rfl divOne)))))

theorem cap2647876736875462 : Cap 2647876736875462 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime179 rfl (divStep 1 prime7396303734289 rfl divOne)))

theorem cap2647876736875463 : Cap 2647876736875463 2 :=
  divisorCap (by decide)
    (divStep 1 prime9203 rfl (divStep 1 prime287718867421 rfl divOne))

theorem cap2647876736875464 : Cap 2647876736875464 84 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime1237 rfl (divStep 1 prime1025173969 rfl divOne)))))

theorem cap2647876736875465 : Cap 2647876736875465 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime529575347375093 rfl divOne))

theorem cap2647876736875466 : Cap 2647876736875466 28 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime31 rfl (divStep 1 prime4421 rfl (divStep 1 prime31259 rfl (divStep 1 prime309037 rfl divOne)))))

theorem cap2647876736875467 : Cap 2647876736875467 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime41 rfl (divStep 1 prime2749 rfl (divStep 1 prime7831012421 rfl divOne))))

theorem cap2647876736875468 : Cap 2647876736875468 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime47 rfl (divStep 1 prime2012064389723 rfl divOne))))

theorem cap2647876736875469 : Cap 2647876736875469 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime3001 rfl (divStep 1 prime80211951679 rfl divOne)))

theorem cap2647876736875470 : Cap 2647876736875470 7 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime88262557895849 rfl divOne))))

theorem cap2647876736875471 : Cap 2647876736875471 6 :=
  divisorCap (by decide)
    (divStep 1 prime193 rfl (divStep 1 prime593 rfl (divStep 1 prime23135866079 rfl divOne)))

theorem cap2647876736875472 : Cap 2647876736875472 14 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime473761 rfl (divStep 1 prime349315997 rfl divOne)))

theorem total2647876736875440 : Cost 2647876736875440 32 3997995642 :=
    (stepCost (y:=2647876736875440) cap2647876736875441
    (stepCost (y:=2647876736875441) cap2647876736875442
    (stepCost (y:=2647876736875442) cap2647876736875443
    (stepCost (y:=2647876736875443) cap2647876736875444
    (stepCost (y:=2647876736875444) cap2647876736875445
    (stepCost (y:=2647876736875445) cap2647876736875446
    (stepCost (y:=2647876736875446) cap2647876736875447
    (stepCost (y:=2647876736875447) cap2647876736875448
    (stepCost (y:=2647876736875448) cap2647876736875449
    (stepCost (y:=2647876736875449) cap2647876736875450
    (stepCost (y:=2647876736875450) cap2647876736875451
    (stepCost (y:=2647876736875451) cap2647876736875452
    (stepCost (y:=2647876736875452) cap2647876736875453
    (stepCost (y:=2647876736875453) cap2647876736875454
    (stepCost (y:=2647876736875454) cap2647876736875455
    (stepCost (y:=2647876736875455) cap2647876736875456
    (stepCost (y:=2647876736875456) cap2647876736875457
    (stepCost (y:=2647876736875457) cap2647876736875458
    (stepCost (y:=2647876736875458) cap2647876736875459
    (stepCost (y:=2647876736875459) cap2647876736875460
    (stepCost (y:=2647876736875460) cap2647876736875461
    (stepCost (y:=2647876736875461) cap2647876736875462
    (stepCost (y:=2647876736875462) cap2647876736875463
    (stepCost (y:=2647876736875463) cap2647876736875464
    (stepCost (y:=2647876736875464) cap2647876736875465
    (stepCost (y:=2647876736875465) cap2647876736875466
    (stepCost (y:=2647876736875466) cap2647876736875467
    (stepCost (y:=2647876736875467) cap2647876736875468
    (stepCost (y:=2647876736875468) cap2647876736875469
    (stepCost (y:=2647876736875469) cap2647876736875470
    (stepCost (y:=2647876736875470) cap2647876736875471
    (stepCost (y:=2647876736875471) cap2647876736875472
    (tailCost (y:=2647876736875472) (s:=51457523) (by decide))))))))))))))))))))))))))))))))))

theorem row2647876736875440 : Covered 2647876736875440 :=
  cover row1323938390682600 (guardCost total2647876736875440 (by decide)) (by decide)

theorem cap5295753388393561 : Cap 5295753388393561 0 :=
  divisorCap (by decide)
    (divStep 1 prime5295753388393561 rfl divOne)

theorem cap5295753388393562 : Cap 5295753388393562 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime2647876694196781 rfl divOne))

theorem cap5295753388393563 : Cap 5295753388393563 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1765251129464521 rfl divOne))

theorem cap5295753388393564 : Cap 5295753388393564 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime1323938347098391 rfl divOne))

theorem cap5295753388393565 : Cap 5295753388393565 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime1059150677678713 rfl divOne))

theorem cap5295753388393566 : Cap 5295753388393566 16 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime18012766627189 rfl divOne))))

theorem cap5295753388393567 : Cap 5295753388393567 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime41 rfl (divStep 1 prime11742246980917 rfl divOne)))

theorem cap5295753388393568 : Cap 5295753388393568 5 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime165492293387299 rfl divOne))

theorem cap5295753388393569 : Cap 5295753388393569 5 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime65379671461649 rfl divOne))

theorem cap5295753388393570 : Cap 5295753388393570 10 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime27872386254703 rfl divOne))))

theorem cap5295753388393571 : Cap 5295753388393571 6 :=
  divisorCap (by decide)
    (divStep 1 prime37 rfl (divStep 1 prime39443 rfl (divStep 1 prime3628741981 rfl divOne)))

theorem cap5295753388393572 : Cap 5295753388393572 39 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime17683 rfl (divStep 1 prime1919761189 rfl divOne)))))

theorem cap5295753388393573 : Cap 5295753388393573 29 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime313 rfl (divStep 1 prime353 rfl (divStep 1 prime587 rfl (divStep 1 prime11664673 rfl divOne)))))

theorem cap5295753388393574 : Cap 5295753388393574 12 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime28549 rfl (divStep 1 prime5455793639 rfl divOne))))

theorem cap5295753388393575 : Cap 5295753388393575 89 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime5 rfl (divStep 1 prime29 rfl (divStep 1 prime337 rfl (divStep 1 prime929 rfl (divStep 1 prime7777193 rfl divOne))))))

theorem cap5295753388393576 : Cap 5295753388393576 3 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime661969173549197 rfl divOne))

theorem cap5295753388393577 : Cap 5295753388393577 2 :=
  divisorCap (by decide)
    (divStep 1 prime53 rfl (divStep 1 prime99919875252709 rfl divOne))

theorem cap5295753388393578 : Cap 5295753388393578 87 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime47 rfl (divStep 1 prime89 rfl (divStep 1 prime6394030417 rfl divOne))))))

theorem cap5295753388393579 : Cap 5295753388393579 1 :=
  divisorCap (by decide)
    (divStep 1 prime31 rfl (divStep 1 prime170830754464309 rfl divOne))

theorem cap5295753388393580 : Cap 5295753388393580 85 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime23 rfl (divStep 1 prime8699 rfl (divStep 1 prime189061261 rfl divOne))))))

theorem cap5295753388393581 : Cap 5295753388393581 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime4909 rfl (divStep 1 prime359594852203 rfl divOne)))

theorem cap5295753388393582 : Cap 5295753388393582 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime461 rfl (divStep 1 prime933403 rfl (divStep 1 prime6153577 rfl divOne))))

theorem cap5295753388393583 : Cap 5295753388393583 14 :=
  divisorCap (by decide)
    (divStep 1 prime101 rfl (divStep 1 prime227 rfl (divStep 1 prime1319 rfl (divStep 1 prime175119991 rfl divOne))))

theorem cap5295753388393584 : Cap 5295753388393584 10 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime110328195591533 rfl divOne)))

theorem cap5295753388393585 : Cap 5295753388393585 28 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime883 rfl (divStep 1 prime26041 rfl (divStep 1 prime3543203 rfl divOne)))))

theorem cap5295753388393586 : Cap 5295753388393586 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime67 rfl (divStep 1 prime239 rfl (divStep 1 prime11981 rfl (divStep 1 prime13801681 rfl divOne)))))

theorem cap5295753388393587 : Cap 5295753388393587 138 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime7 rfl (divStep 2 prime83 rfl (divStep 1 prime137 rfl (divStep 1 prime5531 rfl (divStep 1 prime16103 rfl divOne))))))

theorem cap5295753388393588 : Cap 5295753388393588 8 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime36151 rfl (divStep 1 prime36622454347 rfl divOne)))

theorem cap5295753388393589 : Cap 5295753388393589 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime19 rfl (divStep 1 prime59 rfl (divStep 1 prime429466660319 rfl divOne))))

theorem cap5295753388393590 : Cap 5295753388393590 23 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime157 rfl (divStep 1 prime1124363776729 rfl divOne)))))

theorem cap5295753388393591 : Cap 5295753388393591 13 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime43 rfl (divStep 1 prime909133 rfl (divStep 1 prime7968617 rfl divOne))))

theorem cap5295753388393592 : Cap 5295753388393592 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime283 rfl (divStep 1 prime17383 rfl (divStep 1 prime134563291 rfl divOne))))

theorem total5295753388393560 : Cost 5295753388393560 32 3922111653 :=
    (stepCost (y:=5295753388393560) cap5295753388393561
    (stepCost (y:=5295753388393561) cap5295753388393562
    (stepCost (y:=5295753388393562) cap5295753388393563
    (stepCost (y:=5295753388393563) cap5295753388393564
    (stepCost (y:=5295753388393564) cap5295753388393565
    (stepCost (y:=5295753388393565) cap5295753388393566
    (stepCost (y:=5295753388393566) cap5295753388393567
    (stepCost (y:=5295753388393567) cap5295753388393568
    (stepCost (y:=5295753388393568) cap5295753388393569
    (stepCost (y:=5295753388393569) cap5295753388393570
    (stepCost (y:=5295753388393570) cap5295753388393571
    (stepCost (y:=5295753388393571) cap5295753388393572
    (stepCost (y:=5295753388393572) cap5295753388393573
    (stepCost (y:=5295753388393573) cap5295753388393574
    (stepCost (y:=5295753388393574) cap5295753388393575
    (stepCost (y:=5295753388393575) cap5295753388393576
    (stepCost (y:=5295753388393576) cap5295753388393577
    (stepCost (y:=5295753388393577) cap5295753388393578
    (stepCost (y:=5295753388393578) cap5295753388393579
    (stepCost (y:=5295753388393579) cap5295753388393580
    (stepCost (y:=5295753388393580) cap5295753388393581
    (stepCost (y:=5295753388393581) cap5295753388393582
    (stepCost (y:=5295753388393582) cap5295753388393583
    (stepCost (y:=5295753388393583) cap5295753388393584
    (stepCost (y:=5295753388393584) cap5295753388393585
    (stepCost (y:=5295753388393585) cap5295753388393586
    (stepCost (y:=5295753388393586) cap5295753388393587
    (stepCost (y:=5295753388393587) cap5295753388393588
    (stepCost (y:=5295753388393588) cap5295753388393589
    (stepCost (y:=5295753388393589) cap5295753388393590
    (stepCost (y:=5295753388393590) cap5295753388393591
    (stepCost (y:=5295753388393591) cap5295753388393592
    (tailCost (y:=5295753388393592) (s:=72771927) (by decide))))))))))))))))))))))))))))))))))

theorem row5295753388393560 : Covered 5295753388393560 :=
  cover row2647876736875440 (guardCost total5295753388393560 (by decide)) (by decide)

theorem cap10591506057354601 : Cap 10591506057354601 0 :=
  divisorCap (by decide)
    (divStep 1 prime10591506057354601 rfl divOne)

theorem cap10591506057354602 : Cap 10591506057354602 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5295753028677301 rfl divOne))

theorem cap10591506057354603 : Cap 10591506057354603 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime3530502019118201 rfl divOne))

theorem cap10591506057354604 : Cap 10591506057354604 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime2647876514338651 rfl divOne))

theorem cap10591506057354605 : Cap 10591506057354605 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime2118301211470921 rfl divOne))

theorem cap10591506057354606 : Cap 10591506057354606 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime588417003186367 rfl divOne)))

theorem cap10591506057354607 : Cap 10591506057354607 12 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime53 rfl (divStep 1 prime2595321258847 rfl divOne))))

theorem cap10591506057354608 : Cap 10591506057354608 34 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime1279 rfl (divStep 1 prime2141 rfl (divStep 1 prime241741117 rfl divOne))))

theorem cap10591506057354609 : Cap 10591506057354609 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime3530502019118203 rfl divOne))

theorem cap10591506057354610 : Cap 10591506057354610 58 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime571 rfl (divStep 1 prime631 rfl (divStep 1 prime154717219 rfl divOne))))))

theorem cap10591506057354611 : Cap 10591506057354611 1 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime623029768079683 rfl divOne))

theorem cap10591506057354612 : Cap 10591506057354612 86 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime23 rfl (divStep 1 prime43 rfl (divStep 1 prime68649413143 rfl divOne))))))

theorem cap10591506057354613 : Cap 10591506057354613 6 :=
  divisorCap (by decide)
    (divStep 1 prime277 rfl (divStep 1 prime1842889 rfl (divStep 1 prime20748121 rfl divOne)))

theorem cap10591506057354614 : Cap 10591506057354614 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime107 rfl (divStep 1 prime643 rfl (divStep 1 prime10996005101 rfl divOne)))))

theorem cap10591506057354615 : Cap 10591506057354615 33 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime23741 rfl (divStep 1 prime1101548663 rfl divOne))))

theorem cap10591506057354616 : Cap 10591506057354616 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime2789 rfl (divStep 1 prime474699984643 rfl divOne)))

theorem cap10591506057354617 : Cap 10591506057354617 2 :=
  divisorCap (by decide)
    (divStep 1 prime3739 rfl (divStep 1 prime2832710900603 rfl divOne))

theorem cap10591506057354618 : Cap 10591506057354618 57 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime193 rfl (divStep 1 prime1423 rfl (divStep 1 prime584321107 rfl divOne))))))

theorem cap10591506057354619 : Cap 10591506057354619 30 :=
  divisorCap (by decide)
    (divStep 1 prime61 rfl (divStep 1 prime157 rfl (divStep 1 prime653 rfl (divStep 1 prime1427 rfl (divStep 1 prime1186837 rfl divOne)))))

theorem cap10591506057354620 : Cap 10591506057354620 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime21905203 rfl (divStep 1 prime24175777 rfl divOne))))

theorem cap10591506057354621 : Cap 10591506057354621 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime504357431302601 rfl divOne)))

theorem cap10591506057354622 : Cap 10591506057354622 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime71 rfl (divStep 1 prime1823 rfl (divStep 1 prime2477 rfl (divStep 1 prime16517971 rfl divOne)))))

theorem cap10591506057354623 : Cap 10591506057354623 30 :=
  divisorCap (by decide)
    (divStep 1 prime73 rfl (divStep 1 prime181 rfl (divStep 1 prime229 rfl (divStep 1 prime11593 rfl (divStep 1 prime301943 rfl divOne)))))

theorem cap10591506057354624 : Cap 10591506057354624 35 :=
  divisorCap (by decide)
    (divStep 7 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime9194015674787 rfl divOne)))

theorem cap10591506057354625 : Cap 10591506057354625 11 :=
  divisorCap (by decide)
    (divStep 3 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime6517849881449 rfl divOne)))

theorem cap10591506057354626 : Cap 10591506057354626 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5295753028677313 rfl divOne))

theorem cap10591506057354627 : Cap 10591506057354627 28 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime109 rfl (divStep 1 prime242093 rfl (divStep 1 prime4315847 rfl divOne)))))

theorem cap10591506057354628 : Cap 10591506057354628 279 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime29 rfl (divStep 1 prime37 rfl (divStep 1 prime83 rfl (divStep 1 prime35692331 rfl divOne)))))))

theorem cap10591506057354629 : Cap 10591506057354629 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime19 rfl (divStep 1 prime547 rfl (divStep 1 prime92645452423 rfl divOne))))

theorem cap10591506057354630 : Cap 10591506057354630 55 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime59 rfl (divStep 1 prime239 rfl (divStep 1 prime25037245721 rfl divOne))))))

theorem cap10591506057354631 : Cap 10591506057354631 6 :=
  divisorCap (by decide)
    (divStep 1 prime47 rfl (divStep 1 prime886453 rfl (divStep 1 prime254216741 rfl divOne)))

theorem cap10591506057354632 : Cap 10591506057354632 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime197 rfl (divStep 1 prime6720498767357 rfl divOne)))

theorem cap10591506057354633 : Cap 10591506057354633 20 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime877 rfl (divStep 1 prime1000199 rfl (divStep 1 prime1341619 rfl divOne))))

theorem cap10591506057354634 : Cap 10591506057354634 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime6427 rfl (divStep 1 prime823985223071 rfl divOne)))

theorem total10591506057354600 : Cost 10591506057354600 34 16009466883 :=
    (stepCost (y:=10591506057354600) cap10591506057354601
    (stepCost (y:=10591506057354601) cap10591506057354602
    (stepCost (y:=10591506057354602) cap10591506057354603
    (stepCost (y:=10591506057354603) cap10591506057354604
    (stepCost (y:=10591506057354604) cap10591506057354605
    (stepCost (y:=10591506057354605) cap10591506057354606
    (stepCost (y:=10591506057354606) cap10591506057354607
    (stepCost (y:=10591506057354607) cap10591506057354608
    (stepCost (y:=10591506057354608) cap10591506057354609
    (stepCost (y:=10591506057354609) cap10591506057354610
    (stepCost (y:=10591506057354610) cap10591506057354611
    (stepCost (y:=10591506057354611) cap10591506057354612
    (stepCost (y:=10591506057354612) cap10591506057354613
    (stepCost (y:=10591506057354613) cap10591506057354614
    (stepCost (y:=10591506057354614) cap10591506057354615
    (stepCost (y:=10591506057354615) cap10591506057354616
    (stepCost (y:=10591506057354616) cap10591506057354617
    (stepCost (y:=10591506057354617) cap10591506057354618
    (stepCost (y:=10591506057354618) cap10591506057354619
    (stepCost (y:=10591506057354619) cap10591506057354620
    (stepCost (y:=10591506057354620) cap10591506057354621
    (stepCost (y:=10591506057354621) cap10591506057354622
    (stepCost (y:=10591506057354622) cap10591506057354623
    (stepCost (y:=10591506057354623) cap10591506057354624
    (stepCost (y:=10591506057354624) cap10591506057354625
    (stepCost (y:=10591506057354625) cap10591506057354626
    (stepCost (y:=10591506057354626) cap10591506057354627
    (stepCost (y:=10591506057354627) cap10591506057354628
    (stepCost (y:=10591506057354628) cap10591506057354629
    (stepCost (y:=10591506057354629) cap10591506057354630
    (stepCost (y:=10591506057354630) cap10591506057354631
    (stepCost (y:=10591506057354631) cap10591506057354632
    (stepCost (y:=10591506057354632) cap10591506057354633
    (stepCost (y:=10591506057354633) cap10591506057354634
    (tailCost (y:=10591506057354634) (s:=102915042) (by decide))))))))))))))))))))))))))))))))))))

theorem row10591506057354600 : Covered 10591506057354600 :=
  cover row5295753388393560 (guardCost total10591506057354600 (by decide)) (by decide)

theorem cap21183011865079681 : Cap 21183011865079681 0 :=
  divisorCap (by decide)
    (divStep 1 prime21183011865079681 rfl divOne)

theorem cap21183011865079682 : Cap 21183011865079682 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime10591505932539841 rfl divOne))

theorem cap21183011865079683 : Cap 21183011865079683 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7061003955026561 rfl divOne))

theorem cap21183011865079684 : Cap 21183011865079684 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5295752966269921 rfl divOne))

theorem cap21183011865079685 : Cap 21183011865079685 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime4236602373015937 rfl divOne))

theorem cap21183011865079686 : Cap 21183011865079686 17 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime69259 rfl (divStep 1 prime16991784353 rfl divOne))))

theorem cap21183011865079687 : Cap 21183011865079687 9 :=
  divisorCap (by decide)
    (divStep 2 prime7 rfl (divStep 1 prime73 rfl (divStep 1 prime5922004994431 rfl divOne)))

theorem cap21183011865079688 : Cap 21183011865079688 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime203682806394997 rfl divOne)))

theorem cap21183011865079689 : Cap 21183011865079689 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime79757 rfl (divStep 1 prime88531463759 rfl divOne)))

theorem cap21183011865079690 : Cap 21183011865079690 26 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime23 rfl (divStep 1 prime43 rfl (divStep 1 prime2141861664821 rfl divOne)))))

theorem cap21183011865079691 : Cap 21183011865079691 29 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime37 rfl (divStep 1 prime53 rfl (divStep 1 prime907 rfl (divStep 1 prime1082705003 rfl divOne)))))

theorem cap21183011865079692 : Cap 21183011865079692 39 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime29 rfl (divStep 1 prime3580630808837 rfl divOne)))))

theorem cap21183011865079693 : Cap 21183011865079693 2 :=
  divisorCap (by decide)
    (divStep 1 prime22691 rfl (divStep 1 prime933542455823 rfl divOne))

theorem cap21183011865079694 : Cap 21183011865079694 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime173 rfl (divStep 1 prime8746082520677 rfl divOne))))

theorem cap21183011865079695 : Cap 21183011865079695 18 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime3304297 rfl (divStep 1 prime142461043 rfl divOne))))

theorem cap21183011865079696 : Cap 21183011865079696 73 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime727 rfl (divStep 1 prime299891 rfl (divStep 1 prime319607 rfl divOne)))))

theorem cap21183011865079697 : Cap 21183011865079697 14 :=
  divisorCap (by decide)
    (divStep 1 prime139 rfl (divStep 1 prime1627 rfl (divStep 1 prime52859 rfl (divStep 1 prime1772011 rfl divOne))))

theorem cap21183011865079698 : Cap 21183011865079698 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime3530501977513283 rfl divOne)))

theorem cap21183011865079699 : Cap 21183011865079699 0 :=
  divisorCap (by decide)
    (divStep 1 prime21183011865079699 rfl divOne)

theorem cap21183011865079700 : Cap 21183011865079700 64 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime739 rfl (divStep 1 prime15497 rfl (divStep 1 prime18496759 rfl divOne)))))

theorem cap21183011865079701 : Cap 21183011865079701 58 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime83 rfl (divStep 1 prime10597 rfl (divStep 1 prime88219387 rfl divOne))))))

theorem cap21183011865079702 : Cap 21183011865079702 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime1727483 rfl (divStep 1 prime557379827 rfl divOne))))

theorem cap21183011865079703 : Cap 21183011865079703 6 :=
  divisorCap (by decide)
    (divStep 1 prime10867 rfl (divStep 1 prime1140721 rfl (divStep 1 prime1708829 rfl divOne)))

theorem cap21183011865079704 : Cap 21183011865079704 308 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 4 prime3 rfl (divStep 1 prime1693 rfl (divStep 1 prime2083 rfl (divStep 1 prime2521 rfl (divStep 1 prime3677 rfl divOne))))))

theorem cap21183011865079705 : Cap 21183011865079705 29 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime71 rfl (divStep 1 prime401 rfl (divStep 1 prime1117 rfl (divStep 1 prime133217663 rfl divOne)))))

theorem cap21183011865079706 : Cap 21183011865079706 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime331 rfl (divStep 1 prime397 rfl (divStep 1 prime80600774179 rfl divOne))))

theorem cap21183011865079707 : Cap 21183011865079707 29 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime1249 rfl (divStep 1 prime2437 rfl (divStep 1 prime18859 rfl (divStep 1 prime123007 rfl divOne)))))

theorem cap21183011865079708 : Cap 21183011865079708 88 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime31 rfl (divStep 1 prime257 rfl (divStep 1 prime1367 rfl (divStep 1 prime69465049 rfl divOne))))))

theorem cap21183011865079709 : Cap 21183011865079709 13 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime157 rfl (divStep 1 prime167 rfl (divStep 1 prime47525058983 rfl divOne))))

theorem cap21183011865079710 : Cap 21183011865079710 23 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime223 rfl (divStep 1 prime3166369486559 rfl divOne)))))

theorem cap21183011865079711 : Cap 21183011865079711 0 :=
  divisorCap (by decide)
    (divStep 1 prime21183011865079711 rfl divOne)

theorem cap21183011865079712 : Cap 21183011865079712 41 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime163 rfl (divStep 1 prime3701 rfl (divStep 1 prime1097314307 rfl divOne))))

theorem cap21183011865079713 : Cap 21183011865079713 90 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime23 rfl (divStep 1 prime47 rfl (divStep 1 prime11927 rfl (divStep 1 prime16595701 rfl divOne))))))

theorem cap21183011865079714 : Cap 21183011865079714 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime41 rfl (divStep 1 prime779707 rfl (divStep 1 prime25485847 rfl divOne)))))

theorem cap21183011865079715 : Cap 21183011865079715 11 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime19 rfl (divStep 1 prime31854153180571 rfl divOne))))

theorem cap21183011865079716 : Cap 21183011865079716 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime34157 rfl (divStep 1 prime140731 rfl (divStep 1 prime367229 rfl divOne)))))

theorem total21183011865079680 : Cost 21183011865079680 36 66536023457 :=
    (stepCost (y:=21183011865079680) cap21183011865079681
    (stepCost (y:=21183011865079681) cap21183011865079682
    (stepCost (y:=21183011865079682) cap21183011865079683
    (stepCost (y:=21183011865079683) cap21183011865079684
    (stepCost (y:=21183011865079684) cap21183011865079685
    (stepCost (y:=21183011865079685) cap21183011865079686
    (stepCost (y:=21183011865079686) cap21183011865079687
    (stepCost (y:=21183011865079687) cap21183011865079688
    (stepCost (y:=21183011865079688) cap21183011865079689
    (stepCost (y:=21183011865079689) cap21183011865079690
    (stepCost (y:=21183011865079690) cap21183011865079691
    (stepCost (y:=21183011865079691) cap21183011865079692
    (stepCost (y:=21183011865079692) cap21183011865079693
    (stepCost (y:=21183011865079693) cap21183011865079694
    (stepCost (y:=21183011865079694) cap21183011865079695
    (stepCost (y:=21183011865079695) cap21183011865079696
    (stepCost (y:=21183011865079696) cap21183011865079697
    (stepCost (y:=21183011865079697) cap21183011865079698
    (stepCost (y:=21183011865079698) cap21183011865079699
    (stepCost (y:=21183011865079699) cap21183011865079700
    (stepCost (y:=21183011865079700) cap21183011865079701
    (stepCost (y:=21183011865079701) cap21183011865079702
    (stepCost (y:=21183011865079702) cap21183011865079703
    (stepCost (y:=21183011865079703) cap21183011865079704
    (stepCost (y:=21183011865079704) cap21183011865079705
    (stepCost (y:=21183011865079705) cap21183011865079706
    (stepCost (y:=21183011865079706) cap21183011865079707
    (stepCost (y:=21183011865079707) cap21183011865079708
    (stepCost (y:=21183011865079708) cap21183011865079709
    (stepCost (y:=21183011865079709) cap21183011865079710
    (stepCost (y:=21183011865079710) cap21183011865079711
    (stepCost (y:=21183011865079711) cap21183011865079712
    (stepCost (y:=21183011865079712) cap21183011865079713
    (stepCost (y:=21183011865079713) cap21183011865079714
    (stepCost (y:=21183011865079714) cap21183011865079715
    (stepCost (y:=21183011865079715) cap21183011865079716
    (tailCost (y:=21183011865079716) (s:=145543848) (by decide))))))))))))))))))))))))))))))))))))))

theorem row21183011865079680 : Covered 21183011865079680 :=
  cover row10591506057354600 (guardCost total21183011865079680 (by decide)) (by decide)

theorem cap42366021296949001 : Cap 42366021296949001 0 :=
  divisorCap (by decide)
    (divStep 1 prime42366021296949001 rfl divOne)

theorem cap42366021296949002 : Cap 42366021296949002 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime21183010648474501 rfl divOne))

theorem cap42366021296949003 : Cap 42366021296949003 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime14122007098983001 rfl divOne))

theorem cap42366021296949004 : Cap 42366021296949004 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime10591505324237251 rfl divOne))

theorem cap42366021296949005 : Cap 42366021296949005 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime8473204259389801 rfl divOne))

theorem cap42366021296949006 : Cap 42366021296949006 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime61 rfl (divStep 1 prime115754156549041 rfl divOne))))

theorem cap42366021296949007 : Cap 42366021296949007 13 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime349 rfl (divStep 1 prime268819 rfl (divStep 1 prime64511071 rfl divOne))))

theorem cap42366021296949008 : Cap 42366021296949008 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime2647876331059313 rfl divOne))

theorem cap42366021296949009 : Cap 42366021296949009 19 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime12269 rfl (divStep 1 prime34879746439 rfl divOne))))

theorem cap42366021296949010 : Cap 42366021296949010 57 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime17 rfl (divStep 1 prime29 rfl (divStep 1 prime942637 rfl (divStep 1 prime9116461 rfl divOne))))))

theorem cap42366021296949011 : Cap 42366021296949011 6 :=
  divisorCap (by decide)
    (divStep 1 prime71 rfl (divStep 1 prime3545947 rfl (divStep 1 prime168277903 rfl divOne)))

theorem cap42366021296949012 : Cap 42366021296949012 15 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime271577059595827 rfl divOne))))

theorem cap42366021296949013 : Cap 42366021296949013 6 :=
  divisorCap (by decide)
    (divStep 1 prime59 rfl (divStep 1 prime12152167 rfl (divStep 1 prime59089721 rfl divOne)))

theorem cap42366021296949014 : Cap 42366021296949014 3 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime3026144378353501 rfl divOne)))

theorem cap42366021296949015 : Cap 42366021296949015 26 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime23 rfl (divStep 1 prime241 rfl (divStep 1 prime509543824607 rfl divOne)))))

theorem cap42366021296949016 : Cap 42366021296949016 26 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime2617 rfl (divStep 1 prime106505091449 rfl divOne))))

theorem cap42366021296949017 : Cap 42366021296949017 0 :=
  divisorCap (by decide)
    (divStep 1 prime42366021296949017 rfl divOne)

theorem cap42366021296949018 : Cap 42366021296949018 40 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime211639 rfl (divStep 1 prime358746589 rfl divOne)))))

theorem cap42366021296949019 : Cap 42366021296949019 6 :=
  divisorCap (by decide)
    (divStep 1 prime9931 rfl (divStep 1 prime39521 rfl (divStep 1 prime107943569 rfl divOne)))

theorem cap42366021296949020 : Cap 42366021296949020 15 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime192572824077041 rfl divOne))))

theorem cap42366021296949021 : Cap 42366021296949021 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime24850349 rfl (divStep 1 prime81183149 rfl divOne))))

theorem cap42366021296949022 : Cap 42366021296949022 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime67 rfl (divStep 1 prime9631 rfl (divStep 1 prime32827778843 rfl divOne))))

theorem cap42366021296949023 : Cap 42366021296949023 0 :=
  divisorCap (by decide)
    (divStep 1 prime42366021296949023 rfl divOne)

theorem cap42366021296949024 : Cap 42366021296949024 85 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime197 rfl (divStep 1 prime991 rfl (divStep 1 prime2260510697 rfl divOne)))))

theorem cap42366021296949025 : Cap 42366021296949025 43 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime919 rfl (divStep 1 prime19891 rfl (divStep 1 prime7131193 rfl divOne)))))

theorem cap42366021296949026 : Cap 42366021296949026 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime21183010648474513 rfl divOne))

theorem cap42366021296949027 : Cap 42366021296949027 10 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime92300699993353 rfl divOne)))

theorem cap42366021296949028 : Cap 42366021296949028 65 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime37 rfl (divStep 1 prime47 rfl (divStep 1 prime124297394987 rfl divOne)))))

theorem cap42366021296949029 : Cap 42366021296949029 2 :=
  divisorCap (by decide)
    (divStep 1 prime499 rfl (divStep 1 prime84901846286471 rfl divOne))

theorem cap42366021296949030 : Cap 42366021296949030 55 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime103 rfl (divStep 1 prime3451453 rfl (divStep 1 prime3972439 rfl divOne))))))

theorem cap42366021296949031 : Cap 42366021296949031 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime271 rfl (divStep 1 prime14212016537051 rfl divOne)))

theorem cap42366021296949032 : Cap 42366021296949032 11 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime222073 rfl (divStep 1 prime23846900173 rfl divOne)))

theorem cap42366021296949033 : Cap 42366021296949033 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime41 rfl (divStep 1 prime283 rfl (divStep 1 prime1217099637937 rfl divOne))))

theorem cap42366021296949034 : Cap 42366021296949034 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime21183010648474517 rfl divOne))

theorem cap42366021296949035 : Cap 42366021296949035 27 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime19 rfl (divStep 1 prime101 rfl (divStep 1 prime630775274279 rfl divOne)))))

theorem total42366021296949000 : Cost 42366021296949000 35 32090544219 :=
    (stepCost (y:=42366021296949000) cap42366021296949001
    (stepCost (y:=42366021296949001) cap42366021296949002
    (stepCost (y:=42366021296949002) cap42366021296949003
    (stepCost (y:=42366021296949003) cap42366021296949004
    (stepCost (y:=42366021296949004) cap42366021296949005
    (stepCost (y:=42366021296949005) cap42366021296949006
    (stepCost (y:=42366021296949006) cap42366021296949007
    (stepCost (y:=42366021296949007) cap42366021296949008
    (stepCost (y:=42366021296949008) cap42366021296949009
    (stepCost (y:=42366021296949009) cap42366021296949010
    (stepCost (y:=42366021296949010) cap42366021296949011
    (stepCost (y:=42366021296949011) cap42366021296949012
    (stepCost (y:=42366021296949012) cap42366021296949013
    (stepCost (y:=42366021296949013) cap42366021296949014
    (stepCost (y:=42366021296949014) cap42366021296949015
    (stepCost (y:=42366021296949015) cap42366021296949016
    (stepCost (y:=42366021296949016) cap42366021296949017
    (stepCost (y:=42366021296949017) cap42366021296949018
    (stepCost (y:=42366021296949018) cap42366021296949019
    (stepCost (y:=42366021296949019) cap42366021296949020
    (stepCost (y:=42366021296949020) cap42366021296949021
    (stepCost (y:=42366021296949021) cap42366021296949022
    (stepCost (y:=42366021296949022) cap42366021296949023
    (stepCost (y:=42366021296949023) cap42366021296949024
    (stepCost (y:=42366021296949024) cap42366021296949025
    (stepCost (y:=42366021296949025) cap42366021296949026
    (stepCost (y:=42366021296949026) cap42366021296949027
    (stepCost (y:=42366021296949027) cap42366021296949028
    (stepCost (y:=42366021296949028) cap42366021296949029
    (stepCost (y:=42366021296949029) cap42366021296949030
    (stepCost (y:=42366021296949030) cap42366021296949031
    (stepCost (y:=42366021296949031) cap42366021296949032
    (stepCost (y:=42366021296949032) cap42366021296949033
    (stepCost (y:=42366021296949033) cap42366021296949034
    (stepCost (y:=42366021296949034) cap42366021296949035
    (tailCost (y:=42366021296949035) (s:=205830078) (by decide)))))))))))))))))))))))))))))))))))))

theorem row42366021296949000 : Covered 42366021296949000 :=
  cover row21183011865079680 (guardCost total42366021296949000 (by decide)) (by decide)

theorem cap84732041990043001 : Cap 84732041990043001 0 :=
  divisorCap (by decide)
    (divStep 1 prime84732041990043001 rfl divOne)

theorem cap84732041990043002 : Cap 84732041990043002 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime42366020995021501 rfl divOne))

theorem cap84732041990043003 : Cap 84732041990043003 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime28244013996681001 rfl divOne))

theorem cap84732041990043004 : Cap 84732041990043004 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime21183010497510751 rfl divOne))

theorem cap84732041990043005 : Cap 84732041990043005 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime16946408398008601 rfl divOne))

theorem cap84732041990043006 : Cap 84732041990043006 9 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime1086308230641577 rfl divOne))))

theorem cap84732041990043007 : Cap 84732041990043007 13 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime101 rfl (divStep 1 prime1418867 rfl (divStep 1 prime84466903 rfl divOne))))

theorem cap84732041990043008 : Cap 84732041990043008 23 :=
  divisorCap (by decide)
    (divStep 7 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime60179007095201 rfl divOne)))

theorem cap84732041990043009 : Cap 84732041990043009 19 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime4391 rfl (divStep 1 prime126122567983 rfl divOne))))

theorem cap84732041990043010 : Cap 84732041990043010 59 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime109 rfl (divStep 1 prime139 rfl (divStep 1 prime197 rfl (divStep 1 prime2838834983 rfl divOne))))))

theorem cap84732041990043011 : Cap 84732041990043011 2 :=
  divisorCap (by decide)
    (divStep 1 prime488153 rfl (divStep 1 prime173576812987 rfl divOne))

theorem cap84732041990043012 : Cap 84732041990043012 40 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime23 rfl (divStep 1 prime263 rfl (divStep 1 prime1167300958699 rfl divOne)))))

theorem cap84732041990043013 : Cap 84732041990043013 14 :=
  divisorCap (by decide)
    (divStep 1 prime131 rfl (divStep 1 prime193 rfl (divStep 1 prime211 rfl (divStep 1 prime15883149101 rfl divOne))))

theorem cap84732041990043014 : Cap 84732041990043014 59 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime41 rfl (divStep 1 prime53 rfl (divStep 1 prime179 rfl (divStep 1 prime15559902803 rfl divOne))))))

theorem cap84732041990043015 : Cap 84732041990043015 122 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime43 rfl (divStep 1 prime1217 rfl (divStep 1 prime2141 rfl (divStep 1 prime2653549 rfl divOne)))))))

theorem cap84732041990043016 : Cap 84732041990043016 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime73 rfl (divStep 1 prime21997 rfl (divStep 1 prime6595859117 rfl divOne))))

theorem cap84732041990043017 : Cap 84732041990043017 2 :=
  divisorCap (by decide)
    (divStep 1 prime247943 rfl (divStep 1 prime341740004719 rfl divOne))

theorem cap84732041990043018 : Cap 84732041990043018 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime4707335666113501 rfl divOne)))

theorem cap84732041990043019 : Cap 84732041990043019 12 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime13 rfl (divStep 1 prime34147 rfl (divStep 1 prime17352381239 rfl divOne))))

theorem cap84732041990043020 : Cap 84732041990043020 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime491 rfl (divStep 1 prime8628517514261 rfl divOne))))

theorem cap84732041990043021 : Cap 84732041990043021 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime331 rfl (divStep 1 prime12189906774571 rfl divOne))))

theorem cap84732041990043022 : Cap 84732041990043022 28 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime31 rfl (divStep 1 prime71 rfl (divStep 1 prime13063 rfl (divStep 1 prime1473515497 rfl divOne)))))

theorem cap84732041990043023 : Cap 84732041990043023 0 :=
  divisorCap (by decide)
    (divStep 1 prime84732041990043023 rfl divOne)

theorem cap84732041990043024 : Cap 84732041990043024 70 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime1777 rfl (divStep 1 prime85297 rfl (divStep 1 prime11646227 rfl divOne)))))

theorem cap84732041990043025 : Cap 84732041990043025 8 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime21221 rfl (divStep 1 prime159713570501 rfl divOne)))

theorem cap84732041990043026 : Cap 84732041990043026 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime29 rfl (divStep 1 prime1043453 rfl (divStep 1 prime82356497 rfl divOne)))))

theorem cap84732041990043027 : Cap 84732041990043027 35 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime1619 rfl (divStep 1 prime3793 rfl (divStep 1 prime170346401 rfl divOne))))

theorem cap84732041990043028 : Cap 84732041990043028 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 3 prime7 rfl (divStep 1 prime2543 rfl (divStep 1 prime24285508493 rfl divOne))))

theorem cap84732041990043029 : Cap 84732041990043029 14 :=
  divisorCap (by decide)
    (divStep 1 prime89 rfl (divStep 1 prime599 rfl (divStep 1 prime85991 rfl (divStep 1 prime18483229 rfl divOne))))

theorem cap84732041990043030 : Cap 84732041990043030 245 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime61 rfl (divStep 1 prime379 rfl (divStep 1 prime33529 rfl (divStep 1 prime331241 rfl divOne))))))))

theorem cap84732041990043031 : Cap 84732041990043031 0 :=
  divisorCap (by decide)
    (divStep 1 prime84732041990043031 rfl divOne)

theorem cap84732041990043032 : Cap 84732041990043032 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime814731172981183 rfl divOne)))

theorem cap84732041990043033 : Cap 84732041990043033 29 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime83 rfl (divStep 1 prime173 rfl (divStep 1 prime164011 rfl (divStep 1 prime11993039 rfl divOne)))))

theorem cap84732041990043034 : Cap 84732041990043034 60 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime37 rfl (divStep 1 prime137 rfl (divStep 1 prime509 rfl (divStep 1 prime864219383 rfl divOne))))))

theorem cap84732041990043035 : Cap 84732041990043035 27 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime23 rfl (divStep 1 prime196477 rfl (divStep 1 prime535722731 rfl divOne)))))

theorem cap84732041990043036 : Cap 84732041990043036 63 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime233 rfl (divStep 1 prime251 rfl (divStep 1 prime40245333397 rfl divOne)))))

theorem cap84732041990043037 : Cap 84732041990043037 6 :=
  divisorCap (by decide)
    (divStep 1 prime3041 rfl (divStep 1 prime2795393 rfl (divStep 1 prime9967549 rfl divOne)))

theorem total84732041990043000 : Cost 84732041990043000 37 135036784340 :=
    (stepCost (y:=84732041990043000) cap84732041990043001
    (stepCost (y:=84732041990043001) cap84732041990043002
    (stepCost (y:=84732041990043002) cap84732041990043003
    (stepCost (y:=84732041990043003) cap84732041990043004
    (stepCost (y:=84732041990043004) cap84732041990043005
    (stepCost (y:=84732041990043005) cap84732041990043006
    (stepCost (y:=84732041990043006) cap84732041990043007
    (stepCost (y:=84732041990043007) cap84732041990043008
    (stepCost (y:=84732041990043008) cap84732041990043009
    (stepCost (y:=84732041990043009) cap84732041990043010
    (stepCost (y:=84732041990043010) cap84732041990043011
    (stepCost (y:=84732041990043011) cap84732041990043012
    (stepCost (y:=84732041990043012) cap84732041990043013
    (stepCost (y:=84732041990043013) cap84732041990043014
    (stepCost (y:=84732041990043014) cap84732041990043015
    (stepCost (y:=84732041990043015) cap84732041990043016
    (stepCost (y:=84732041990043016) cap84732041990043017
    (stepCost (y:=84732041990043017) cap84732041990043018
    (stepCost (y:=84732041990043018) cap84732041990043019
    (stepCost (y:=84732041990043019) cap84732041990043020
    (stepCost (y:=84732041990043020) cap84732041990043021
    (stepCost (y:=84732041990043021) cap84732041990043022
    (stepCost (y:=84732041990043022) cap84732041990043023
    (stepCost (y:=84732041990043023) cap84732041990043024
    (stepCost (y:=84732041990043024) cap84732041990043025
    (stepCost (y:=84732041990043025) cap84732041990043026
    (stepCost (y:=84732041990043026) cap84732041990043027
    (stepCost (y:=84732041990043027) cap84732041990043028
    (stepCost (y:=84732041990043028) cap84732041990043029
    (stepCost (y:=84732041990043029) cap84732041990043030
    (stepCost (y:=84732041990043030) cap84732041990043031
    (stepCost (y:=84732041990043031) cap84732041990043032
    (stepCost (y:=84732041990043032) cap84732041990043033
    (stepCost (y:=84732041990043033) cap84732041990043034
    (stepCost (y:=84732041990043034) cap84732041990043035
    (stepCost (y:=84732041990043035) cap84732041990043036
    (stepCost (y:=84732041990043036) cap84732041990043037
    (tailCost (y:=84732041990043037) (s:=291087687) (by decide)))))))))))))))))))))))))))))))))))))))

theorem row84732041990043000 : Covered 84732041990043000 :=
  cover row42366021296949000 (guardCost total84732041990043000 (by decide)) (by decide)

theorem cap169464082639509001 : Cap 169464082639509001 0 :=
  divisorCap (by decide)
    (divStep 1 prime169464082639509001 rfl divOne)

theorem cap169464082639509002 : Cap 169464082639509002 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime84732041319754501 rfl divOne))

theorem cap169464082639509003 : Cap 169464082639509003 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime56488027546503001 rfl divOne))

theorem cap169464082639509004 : Cap 169464082639509004 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime42366020659877251 rfl divOne))

theorem cap169464082639509005 : Cap 169464082639509005 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime33892816527901801 rfl divOne))

theorem cap169464082639509006 : Cap 169464082639509006 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime131117807 rfl (divStep 1 prime215409443 rfl divOne))))

theorem cap169464082639509007 : Cap 169464082639509007 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime61 rfl (divStep 1 prime396871387914541 rfl divOne)))

theorem cap169464082639509008 : Cap 169464082639509008 12 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime814731166536101 rfl divOne)))

theorem cap169464082639509009 : Cap 169464082639509009 7 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime11 rfl (divStep 1 prime1711758410500091 rfl divOne)))

theorem cap169464082639509010 : Cap 169464082639509010 59 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime53 rfl (divStep 1 prime137 rfl (divStep 1 prime349 rfl (divStep 1 prime6687376909 rfl divOne))))))

theorem cap169464082639509011 : Cap 169464082639509011 5 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime263 rfl (divStep 1 prime37902948476741 rfl divOne)))

theorem cap169464082639509012 : Cap 169464082639509012 17 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime8072707 rfl (divStep 1 prime1749352093 rfl divOne))))

theorem cap169464082639509013 : Cap 169464082639509013 13 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime129049 rfl (divStep 1 prime133183 rfl (divStep 1 prime428693 rfl divOne))))

theorem cap169464082639509014 : Cap 169464082639509014 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime4007 rfl (divStep 1 prime3020857831643 rfl divOne))))

theorem cap169464082639509015 : Cap 169464082639509015 10 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime19 rfl (divStep 1 prime594610816278979 rfl divOne))))

theorem cap169464082639509016 : Cap 169464082639509016 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime1973 rfl (divStep 1 prime430909 rfl (divStep 1 prime24915811 rfl divOne))))

theorem cap169464082639509017 : Cap 169464082639509017 2 :=
  divisorCap (by decide)
    (divStep 1 prime317 rfl (divStep 1 prime534587011481101 rfl divOne))

theorem cap169464082639509018 : Cap 169464082639509018 17 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime33137327 rfl (divStep 1 prime284110763 rfl divOne))))

theorem cap169464082639509019 : Cap 169464082639509019 0 :=
  divisorCap (by decide)
    (divStep 1 prime169464082639509019 rfl divOne)

theorem cap169464082639509020 : Cap 169464082639509020 39 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime11701 rfl (divStep 1 prime65831235341 rfl divOne)))))

theorem cap169464082639509021 : Cap 169464082639509021 90 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 2 prime7 rfl (divStep 1 prime13 rfl (divStep 1 prime11897 rfl (divStep 1 prime73597 rfl (divStep 1 prime101279 rfl divOne))))))

theorem cap169464082639509022 : Cap 169464082639509022 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime115883 rfl (divStep 1 prime495791 rfl (divStep 1 prime1474787 rfl divOne))))

theorem cap169464082639509023 : Cap 169464082639509023 6 :=
  divisorCap (by decide)
    (divStep 1 prime34367 rfl (divStep 1 prime296287 rfl (divStep 1 prime16642687 rfl divOne)))

theorem cap169464082639509024 : Cap 169464082639509024 84 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime31 rfl (divStep 1 prime37 rfl (divStep 1 prime1539015571777 rfl divOne)))))

theorem cap169464082639509025 : Cap 169464082639509025 20 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime179 rfl (divStep 1 prime1549 rfl (divStep 1 prime24447429791 rfl divOne))))

theorem cap169464082639509026 : Cap 169464082639509026 12 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime29 rfl (divStep 1 prime457 rfl (divStep 1 prime6393423475421 rfl divOne))))

theorem cap169464082639509027 : Cap 169464082639509027 3 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime6276447505167001 rfl divOne))

theorem cap169464082639509028 : Cap 169464082639509028 184 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime41 rfl (divStep 1 prime149 rfl (divStep 1 prime5281 rfl (divStep 1 prime11035307 rfl divOne)))))))

theorem cap169464082639509029 : Cap 169464082639509029 2 :=
  divisorCap (by decide)
    (divStep 1 prime109273183 rfl (divStep 1 prime1550829563 rfl divOne))

theorem cap169464082639509030 : Cap 169464082639509030 7 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime5648802754650301 rfl divOne))))

theorem cap169464082639509031 : Cap 169464082639509031 5 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime151 rfl (divStep 1 prime102025335725171 rfl divOne)))

theorem cap169464082639509032 : Cap 169464082639509032 27 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime643 rfl (divStep 1 prime15227 rfl (divStep 1 prime2163527189 rfl divOne))))

theorem cap169464082639509033 : Cap 169464082639509033 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime269 rfl (divStep 1 prime209992667459119 rfl divOne)))

theorem cap169464082639509034 : Cap 169464082639509034 90 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 2 prime19 rfl (divStep 1 prime47 rfl (divStep 1 prime99571 rfl (divStep 1 prime3858037 rfl divOne))))))

theorem cap169464082639509035 : Cap 169464082639509035 28 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime127 rfl (divStep 1 prime107699 rfl (divStep 1 prime353992637 rfl divOne)))))

theorem cap169464082639509036 : Cap 169464082639509036 134 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime23 rfl (divStep 1 prime4357 rfl (divStep 1 prime38177 rfl (divStep 1 prime1230433 rfl divOne))))))

theorem cap169464082639509037 : Cap 169464082639509037 2 :=
  divisorCap (by decide)
    (divStep 1 prime31077031 rfl (divStep 1 prime5453033227 rfl divOne))

theorem cap169464082639509038 : Cap 169464082639509038 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime97 rfl (divStep 1 prime88427 rfl (divStep 1 prime9878500901 rfl divOne))))

theorem total169464082639509000 : Cost 169464082639509000 38 239991665795 :=
    (stepCost (y:=169464082639509000) cap169464082639509001
    (stepCost (y:=169464082639509001) cap169464082639509002
    (stepCost (y:=169464082639509002) cap169464082639509003
    (stepCost (y:=169464082639509003) cap169464082639509004
    (stepCost (y:=169464082639509004) cap169464082639509005
    (stepCost (y:=169464082639509005) cap169464082639509006
    (stepCost (y:=169464082639509006) cap169464082639509007
    (stepCost (y:=169464082639509007) cap169464082639509008
    (stepCost (y:=169464082639509008) cap169464082639509009
    (stepCost (y:=169464082639509009) cap169464082639509010
    (stepCost (y:=169464082639509010) cap169464082639509011
    (stepCost (y:=169464082639509011) cap169464082639509012
    (stepCost (y:=169464082639509012) cap169464082639509013
    (stepCost (y:=169464082639509013) cap169464082639509014
    (stepCost (y:=169464082639509014) cap169464082639509015
    (stepCost (y:=169464082639509015) cap169464082639509016
    (stepCost (y:=169464082639509016) cap169464082639509017
    (stepCost (y:=169464082639509017) cap169464082639509018
    (stepCost (y:=169464082639509018) cap169464082639509019
    (stepCost (y:=169464082639509019) cap169464082639509020
    (stepCost (y:=169464082639509020) cap169464082639509021
    (stepCost (y:=169464082639509021) cap169464082639509022
    (stepCost (y:=169464082639509022) cap169464082639509023
    (stepCost (y:=169464082639509023) cap169464082639509024
    (stepCost (y:=169464082639509024) cap169464082639509025
    (stepCost (y:=169464082639509025) cap169464082639509026
    (stepCost (y:=169464082639509026) cap169464082639509027
    (stepCost (y:=169464082639509027) cap169464082639509028
    (stepCost (y:=169464082639509028) cap169464082639509029
    (stepCost (y:=169464082639509029) cap169464082639509030
    (stepCost (y:=169464082639509030) cap169464082639509031
    (stepCost (y:=169464082639509031) cap169464082639509032
    (stepCost (y:=169464082639509032) cap169464082639509033
    (stepCost (y:=169464082639509033) cap169464082639509034
    (stepCost (y:=169464082639509034) cap169464082639509035
    (stepCost (y:=169464082639509035) cap169464082639509036
    (stepCost (y:=169464082639509036) cap169464082639509037
    (stepCost (y:=169464082639509037) cap169464082639509038
    (tailCost (y:=169464082639509038) (s:=411660154) (by decide))))))))))))))))))))))))))))))))))))))))

theorem row169464082639509000 : Covered 169464082639509000 :=
  cover row84732041990043000 (guardCost total169464082639509000 (by decide)) (by decide)

theorem cap338928164011546201 : Cap 338928164011546201 0 :=
  divisorCap (by decide)
    (divStep 1 prime338928164011546201 rfl divOne)

theorem cap338928164011546202 : Cap 338928164011546202 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime169464082005773101 rfl divOne))

theorem cap338928164011546203 : Cap 338928164011546203 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime112976054670515401 rfl divOne))

theorem cap338928164011546204 : Cap 338928164011546204 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime84732041002886551 rfl divOne))

theorem cap338928164011546205 : Cap 338928164011546205 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime67785632802309241 rfl divOne))

theorem cap338928164011546206 : Cap 338928164011546206 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime467 rfl (divStep 1 prime120959373308903 rfl divOne))))

theorem cap338928164011546207 : Cap 338928164011546207 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime593 rfl (divStep 1 prime81649762469657 rfl divOne)))

theorem cap338928164011546208 : Cap 338928164011546208 39 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime1021 rfl (divStep 1 prime943059845549 rfl divOne))))

theorem cap338928164011546209 : Cap 338928164011546209 20 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime71 rfl (divStep 1 prime5639 rfl (divStep 1 prime94059941929 rfl divOne))))

theorem cap338928164011546210 : Cap 338928164011546210 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime131 rfl (divStep 1 prime839 rfl (divStep 1 prime308371620169 rfl divOne)))))

theorem cap338928164011546211 : Cap 338928164011546211 2 :=
  divisorCap (by decide)
    (divStep 1 prime1630771 rfl (divStep 1 prime207833082641 rfl divOne))

theorem cap338928164011546212 : Cap 338928164011546212 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime11383 rfl (divStep 1 prime60727 rfl (divStep 1 prime40859011 rfl divOne)))))

theorem cap338928164011546213 : Cap 338928164011546213 28 :=
  divisorCap (by decide)
    (divStep 3 prime13 rfl (divStep 1 prime19 rfl (divStep 1 prime1899089 rfl (divStep 1 prime4275419 rfl divOne))))

theorem cap338928164011546214 : Cap 338928164011546214 7 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime3458450653179043 rfl divOne)))

theorem cap338928164011546215 : Cap 338928164011546215 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime109 rfl (divStep 1 prime207295513156909 rfl divOne))))

theorem cap338928164011546216 : Cap 338928164011546216 26 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime43 rfl (divStep 1 prime42837230031793 rfl divOne))))

theorem cap338928164011546217 : Cap 338928164011546217 5 :=
  divisorCap (by decide)
    (divStep 1 prime17 rfl (divStep 1 prime137 rfl (divStep 1 prime145525188497873 rfl divOne)))

theorem cap338928164011546218 : Cap 338928164011546218 41 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime229 rfl (divStep 1 prime379 rfl (divStep 1 prime216950403211 rfl divOne)))))

theorem cap338928164011546219 : Cap 338928164011546219 13 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime73 rfl (divStep 1 prime7499 rfl (divStep 1 prime56284493227 rfl divOne))))

theorem cap338928164011546220 : Cap 338928164011546220 88 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime31 rfl (divStep 1 prime139 rfl (divStep 1 prime3061 rfl (divStep 1 prime1284806839 rfl divOne))))))

theorem cap338928164011546221 : Cap 338928164011546221 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime2014739 rfl (divStep 1 prime8010683459 rfl divOne))))

theorem cap338928164011546222 : Cap 338928164011546222 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7165699 rfl (divStep 1 prime23649344189 rfl divOne)))

theorem cap338928164011546223 : Cap 338928164011546223 6 :=
  divisorCap (by decide)
    (divStep 1 prime101 rfl (divStep 1 prime7699 rfl (divStep 1 prime435864968977 rfl divOne)))

theorem cap338928164011546224 : Cap 338928164011546224 30 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime54443 rfl (divStep 1 prime129695340391 rfl divOne))))

theorem cap338928164011546225 : Cap 338928164011546225 20 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime23297 rfl (divStep 1 prime119809 rfl (divStep 1 prime4857113 rfl divOne))))

theorem cap338928164011546226 : Cap 338928164011546226 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime47 rfl (divStep 1 prime277355289698483 rfl divOne))))

theorem cap338928164011546227 : Cap 338928164011546227 26 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime3102373 rfl (divStep 1 prime139524953 rfl divOne))))

theorem cap338928164011546228 : Cap 338928164011546228 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime61 rfl (divStep 1 prime7386767 rfl (divStep 1 prime26863673 rfl divOne)))))

theorem cap338928164011546229 : Cap 338928164011546229 14 :=
  divisorCap (by decide)
    (divStep 1 prime41 rfl (divStep 1 prime89 rfl (divStep 1 prime561097 rfl (divStep 1 prime165537293 rfl divOne))))

theorem cap338928164011546230 : Cap 338928164011546230 53 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime16451 rfl (divStep 1 prime62431161781 rfl divOne))))))

theorem cap338928164011546231 : Cap 338928164011546231 0 :=
  divisorCap (by decide)
    (divStep 1 prime338928164011546231 rfl divOne)

theorem cap338928164011546232 : Cap 338928164011546232 10 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime19 rfl (divStep 1 prime2229790552707541 rfl divOne)))

theorem cap338928164011546233 : Cap 338928164011546233 5 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime37 rfl (divStep 1 prime3053406882986903 rfl divOne)))

theorem cap338928164011546234 : Cap 338928164011546234 60 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime53 rfl (divStep 1 prime83 rfl (divStep 1 prime18401 rfl (divStep 1 prime123149699 rfl divOne))))))

theorem cap338928164011546235 : Cap 338928164011546235 12 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime277 rfl (divStep 1 prime34959067974373 rfl divOne))))

theorem cap338928164011546236 : Cap 338928164011546236 135 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime97 rfl (divStep 1 prime107 rfl (divStep 1 prime163543 rfl (divStep 1 prime5546483 rfl divOne))))))

theorem cap338928164011546237 : Cap 338928164011546237 0 :=
  divisorCap (by decide)
    (divStep 1 prime338928164011546237 rfl divOne)

theorem total338928164011546200 : Cost 338928164011546200 37 135282545740 :=
    (stepCost (y:=338928164011546200) cap338928164011546201
    (stepCost (y:=338928164011546201) cap338928164011546202
    (stepCost (y:=338928164011546202) cap338928164011546203
    (stepCost (y:=338928164011546203) cap338928164011546204
    (stepCost (y:=338928164011546204) cap338928164011546205
    (stepCost (y:=338928164011546205) cap338928164011546206
    (stepCost (y:=338928164011546206) cap338928164011546207
    (stepCost (y:=338928164011546207) cap338928164011546208
    (stepCost (y:=338928164011546208) cap338928164011546209
    (stepCost (y:=338928164011546209) cap338928164011546210
    (stepCost (y:=338928164011546210) cap338928164011546211
    (stepCost (y:=338928164011546211) cap338928164011546212
    (stepCost (y:=338928164011546212) cap338928164011546213
    (stepCost (y:=338928164011546213) cap338928164011546214
    (stepCost (y:=338928164011546214) cap338928164011546215
    (stepCost (y:=338928164011546215) cap338928164011546216
    (stepCost (y:=338928164011546216) cap338928164011546217
    (stepCost (y:=338928164011546217) cap338928164011546218
    (stepCost (y:=338928164011546218) cap338928164011546219
    (stepCost (y:=338928164011546219) cap338928164011546220
    (stepCost (y:=338928164011546220) cap338928164011546221
    (stepCost (y:=338928164011546221) cap338928164011546222
    (stepCost (y:=338928164011546222) cap338928164011546223
    (stepCost (y:=338928164011546223) cap338928164011546224
    (stepCost (y:=338928164011546224) cap338928164011546225
    (stepCost (y:=338928164011546225) cap338928164011546226
    (stepCost (y:=338928164011546226) cap338928164011546227
    (stepCost (y:=338928164011546227) cap338928164011546228
    (stepCost (y:=338928164011546228) cap338928164011546229
    (stepCost (y:=338928164011546229) cap338928164011546230
    (stepCost (y:=338928164011546230) cap338928164011546231
    (stepCost (y:=338928164011546231) cap338928164011546232
    (stepCost (y:=338928164011546232) cap338928164011546233
    (stepCost (y:=338928164011546233) cap338928164011546234
    (stepCost (y:=338928164011546234) cap338928164011546235
    (stepCost (y:=338928164011546235) cap338928164011546236
    (stepCost (y:=338928164011546236) cap338928164011546237
    (tailCost (y:=338928164011546237) (s:=582175372) (by decide)))))))))))))))))))))))))))))))))))))))

theorem row338928164011546200 : Covered 338928164011546200 :=
  cover row169464082639509000 (guardCost total338928164011546200 (by decide)) (by decide)

theorem cap677856327409414441 : Cap 677856327409414441 0 :=
  divisorCap (by decide)
    (divStep 1 prime677856327409414441 rfl divOne)

theorem cap677856327409414442 : Cap 677856327409414442 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime338928163704707221 rfl divOne))

theorem cap677856327409414443 : Cap 677856327409414443 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime225952109136471481 rfl divOne))

theorem cap677856327409414444 : Cap 677856327409414444 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime169464081852353611 rfl divOne))

theorem cap677856327409414445 : Cap 677856327409414445 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime135571265481882889 rfl divOne))

theorem cap677856327409414446 : Cap 677856327409414446 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime2963 rfl (divStep 1 prime38128941805007 rfl divOne))))

theorem cap677856327409414447 : Cap 677856327409414447 12 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime19 rfl (divStep 1 prime15277 rfl (divStep 1 prime333616817167 rfl divOne))))

theorem cap677856327409414448 : Cap 677856327409414448 4 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime42366020463088403 rfl divOne))

theorem cap677856327409414449 : Cap 677856327409414449 34 :=
  divisorCap (by decide)
    (divStep 4 prime3 rfl (divStep 1 prime17 rfl (divStep 1 prime43 rfl (divStep 1 prime11448148611059 rfl divOne))))

theorem cap677856327409414450 : Cap 677856327409414450 88 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime5 rfl (divStep 1 prime11 rfl (divStep 1 prime25013 rfl (divStep 1 prime186391 rfl (divStep 1 prime264353 rfl divOne))))))

theorem cap677856327409414451 : Cap 677856327409414451 6 :=
  divisorCap (by decide)
    (divStep 1 prime149 rfl (divStep 1 prime251 rfl (divStep 1 prime18124985358149 rfl divOne)))

theorem cap677856327409414452 : Cap 677856327409414452 15 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime13 rfl (divStep 1 prime4345232868009067 rfl divOne))))

theorem cap677856327409414453 : Cap 677856327409414453 2 :=
  divisorCap (by decide)
    (divStep 1 prime272807 rfl (divStep 1 prime2484746826179 rfl divOne))

theorem cap677856327409414454 : Cap 677856327409414454 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime67 rfl (divStep 1 prime722661329860783 rfl divOne))))

theorem cap677856327409414455 : Cap 677856327409414455 27 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime83 rfl (divStep 1 prime3299 rfl (divStep 1 prime165038773441 rfl divOne)))))

theorem cap677856327409414456 : Cap 677856327409414456 10 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime31 rfl (divStep 1 prime2733291642779897 rfl divOne)))

theorem cap677856327409414457 : Cap 677856327409414457 0 :=
  divisorCap (by decide)
    (divStep 1 prime677856327409414457 rfl divOne)

theorem cap677856327409414458 : Cap 677856327409414458 17 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime235181 rfl (divStep 1 prime160126391401 rfl divOne))))

theorem cap677856327409414459 : Cap 677856327409414459 13 :=
  divisorCap (by decide)
    (divStep 1 prime23 rfl (divStep 1 prime811 rfl (divStep 1 prime7717 rfl (divStep 1 prime4709127659 rfl divOne))))

theorem cap677856327409414460 : Cap 677856327409414460 5 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime33892816370470723 rfl divOne)))

theorem cap677856327409414461 : Cap 677856327409414461 58 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime11 rfl (divStep 1 prime61 rfl (divStep 1 prime2552383 rfl (divStep 1 prime18847337 rfl divOne))))))

theorem cap677856327409414462 : Cap 677856327409414462 29 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime37 rfl (divStep 1 prime41 rfl (divStep 1 prime64271 rfl (divStep 1 prime3476218133 rfl divOne)))))

theorem cap677856327409414463 : Cap 677856327409414463 2 :=
  divisorCap (by decide)
    (divStep 1 prime3221069 rfl (divStep 1 prime210444522427 rfl divOne))

theorem cap677856327409414464 : Cap 677856327409414464 212 :=
  divisorCap (by decide)
    (divStep 6 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime311 rfl (divStep 1 prime153689 rfl (divStep 1 prime2547037 rfl divOne))))))

theorem cap677856327409414465 : Cap 677856327409414465 28 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime179 rfl (divStep 1 prime76129 rfl (divStep 1 prime765281371 rfl divOne)))))

theorem cap677856327409414466 : Cap 677856327409414466 27 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime17 rfl (divStep 1 prime19 rfl (divStep 1 prime173 rfl (divStep 1 prime6065394221527 rfl divOne)))))

theorem cap677856327409414467 : Cap 677856327409414467 8 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime46055389 rfl (divStep 1 prime1635364967 rfl divOne)))

theorem cap677856327409414468 : Cap 677856327409414468 11 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime3458450650048033 rfl divOne)))

theorem cap677856327409414469 : Cap 677856327409414469 2 :=
  divisorCap (by decide)
    (divStep 1 prime15287 rfl (divStep 1 prime44342011343587 rfl divOne))

theorem cap677856327409414470 : Cap 677856327409414470 23 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime104047817 rfl (divStep 1 prime217161797 rfl divOne)))))

theorem cap677856327409414471 : Cap 677856327409414471 2 :=
  divisorCap (by decide)
    (divStep 1 prime193 rfl (divStep 1 prime3512208950307847 rfl divOne))

theorem cap677856327409414472 : Cap 677856327409414472 57 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime4133 rfl (divStep 1 prime79627 rfl (divStep 1 prime23406109 rfl divOne)))))

theorem cap677856327409414473 : Cap 677856327409414473 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime109 rfl (divStep 1 prime133709 rfl (divStep 1 prime15503482411 rfl divOne))))

theorem cap677856327409414474 : Cap 677856327409414474 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime641 rfl (divStep 1 prime278879 rfl (divStep 1 prime1895980283 rfl divOne))))

theorem cap677856327409414475 : Cap 677856327409414475 43 :=
  divisorCap (by decide)
    (divStep 2 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime151 rfl (divStep 1 prime9533 rfl (divStep 1 prime2690872159 rfl divOne)))))

theorem cap677856327409414476 : Cap 677856327409414476 38 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 3 prime3 rfl (divStep 1 prime654221 rfl (divStep 1 prime9593772557 rfl divOne))))

theorem cap677856327409414477 : Cap 677856327409414477 6 :=
  divisorCap (by decide)
    (divStep 1 prime439 rfl (divStep 1 prime9871 rfl (divStep 1 prime156427095733 rfl divOne)))

theorem cap677856327409414478 : Cap 677856327409414478 59 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime13 rfl (divStep 1 prime53 rfl (divStep 1 prime499 rfl (divStep 1 prime1733 rfl (divStep 1 prime568838953 rfl divOne))))))

theorem total677856327409414440 : Cost 677856327409414440 38 269232277713 :=
    (stepCost (y:=677856327409414440) cap677856327409414441
    (stepCost (y:=677856327409414441) cap677856327409414442
    (stepCost (y:=677856327409414442) cap677856327409414443
    (stepCost (y:=677856327409414443) cap677856327409414444
    (stepCost (y:=677856327409414444) cap677856327409414445
    (stepCost (y:=677856327409414445) cap677856327409414446
    (stepCost (y:=677856327409414446) cap677856327409414447
    (stepCost (y:=677856327409414447) cap677856327409414448
    (stepCost (y:=677856327409414448) cap677856327409414449
    (stepCost (y:=677856327409414449) cap677856327409414450
    (stepCost (y:=677856327409414450) cap677856327409414451
    (stepCost (y:=677856327409414451) cap677856327409414452
    (stepCost (y:=677856327409414452) cap677856327409414453
    (stepCost (y:=677856327409414453) cap677856327409414454
    (stepCost (y:=677856327409414454) cap677856327409414455
    (stepCost (y:=677856327409414455) cap677856327409414456
    (stepCost (y:=677856327409414456) cap677856327409414457
    (stepCost (y:=677856327409414457) cap677856327409414458
    (stepCost (y:=677856327409414458) cap677856327409414459
    (stepCost (y:=677856327409414459) cap677856327409414460
    (stepCost (y:=677856327409414460) cap677856327409414461
    (stepCost (y:=677856327409414461) cap677856327409414462
    (stepCost (y:=677856327409414462) cap677856327409414463
    (stepCost (y:=677856327409414463) cap677856327409414464
    (stepCost (y:=677856327409414464) cap677856327409414465
    (stepCost (y:=677856327409414465) cap677856327409414466
    (stepCost (y:=677856327409414466) cap677856327409414467
    (stepCost (y:=677856327409414467) cap677856327409414468
    (stepCost (y:=677856327409414468) cap677856327409414469
    (stepCost (y:=677856327409414469) cap677856327409414470
    (stepCost (y:=677856327409414470) cap677856327409414471
    (stepCost (y:=677856327409414471) cap677856327409414472
    (stepCost (y:=677856327409414472) cap677856327409414473
    (stepCost (y:=677856327409414473) cap677856327409414474
    (stepCost (y:=677856327409414474) cap677856327409414475
    (stepCost (y:=677856327409414475) cap677856327409414476
    (stepCost (y:=677856327409414476) cap677856327409414477
    (stepCost (y:=677856327409414477) cap677856327409414478
    (tailCost (y:=677856327409414478) (s:=823320306) (by decide))))))))))))))))))))))))))))))))))))))))

theorem row677856327409414440 : Covered 677856327409414440 :=
  cover row338928164011546200 (guardCost total677856327409414440 (by decide)) (by decide)

theorem cap1355712646745076481 : Cap 1355712646745076481 0 :=
  divisorCap (by decide)
    (divStep 1 prime1355712646745076481 rfl divOne)

theorem cap1355712646745076482 : Cap 1355712646745076482 1 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime677856323372538241 rfl divOne))

theorem cap1355712646745076483 : Cap 1355712646745076483 1 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime451904215581692161 rfl divOne))

theorem cap1355712646745076484 : Cap 1355712646745076484 2 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime338928161686269121 rfl divOne))

theorem cap1355712646745076485 : Cap 1355712646745076485 1 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime271142529349015297 rfl divOne))

theorem cap1355712646745076486 : Cap 1355712646745076486 11 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime43 rfl (divStep 1 prime5254700181182467 rfl divOne))))

theorem cap1355712646745076487 : Cap 1355712646745076487 5 :=
  divisorCap (by decide)
    (divStep 1 prime7 rfl (divStep 1 prime593 rfl (divStep 1 prime326599047637937 rfl divOne)))

theorem cap1355712646745076488 : Cap 1355712646745076488 9 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime11 rfl (divStep 1 prime15405825531194051 rfl divOne)))

theorem cap1355712646745076489 : Cap 1355712646745076489 3 :=
  divisorCap (by decide)
    (divStep 3 prime3 rfl (divStep 1 prime50211579509076907 rfl divOne))

theorem cap1355712646745076490 : Cap 1355712646745076490 121 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5 rfl (divStep 1 prime13 rfl (divStep 1 prime71 rfl (divStep 1 prime2777 rfl (divStep 1 prime18947 rfl (divStep 1 prime2791577 rfl divOne)))))))

theorem cap1355712646745076491 : Cap 1355712646745076491 1 :=
  divisorCap (by decide)
    (divStep 1 prime19 rfl (divStep 1 prime71353297197109289 rfl divOne))

theorem cap1355712646745076492 : Cap 1355712646745076492 89 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime97 rfl (divStep 1 prime3833 rfl (divStep 1 prime36739 rfl (divStep 1 prime8270819 rfl divOne))))))

theorem cap1355712646745076493 : Cap 1355712646745076493 6 :=
  divisorCap (by decide)
    (divStep 1 prime41 rfl (divStep 1 prime16553 rfl (divStep 1 prime1997593313341 rfl divOne)))

theorem cap1355712646745076494 : Cap 1355712646745076494 42 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime7 rfl (divStep 1 prime17 rfl (divStep 1 prime137 rfl (divStep 1 prime5939803571407 rfl divOne)))))

theorem cap1355712646745076495 : Cap 1355712646745076495 3 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 1 prime90380843116338433 rfl divOne)))

theorem cap1355712646745076496 : Cap 1355712646745076496 33 :=
  divisorCap (by decide)
    (divStep 4 prime2 rfl (divStep 1 prime23 rfl (divStep 1 prime9049 rfl (divStep 1 prime407117002703 rfl divOne))))

theorem cap1355712646745076497 : Cap 1355712646745076497 0 :=
  divisorCap (by decide)
    (divStep 1 prime1355712646745076497 rfl divOne)

theorem cap1355712646745076498 : Cap 1355712646745076498 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 2 prime3 rfl (divStep 1 prime75317369263615361 rfl divOne)))

theorem cap1355712646745076499 : Cap 1355712646745076499 13 :=
  divisorCap (by decide)
    (divStep 1 prime11 rfl (divStep 1 prime37 rfl (divStep 1 prime7591 rfl (divStep 1 prime438807707027 rfl divOne))))

theorem cap1355712646745076500 : Cap 1355712646745076500 88 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 3 prime5 rfl (divStep 1 prime53 rfl (divStep 1 prime7193 rfl (divStep 1 prime7112326957 rfl divOne)))))

theorem cap1355712646745076501 : Cap 1355712646745076501 11 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime7 rfl (divStep 1 prime1171 rfl (divStep 1 prime55130439866011 rfl divOne))))

theorem cap1355712646745076502 : Cap 1355712646745076502 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime843677 rfl (divStep 1 prime803454785863 rfl divOne)))

theorem cap1355712646745076503 : Cap 1355712646745076503 13 :=
  divisorCap (by decide)
    (divStep 1 prime13 rfl (divStep 1 prime131 rfl (divStep 1 prime829 rfl (divStep 1 prime960281293669 rfl divOne))))

theorem cap1355712646745076504 : Cap 1355712646745076504 54 :=
  divisorCap (by decide)
    (divStep 3 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime29 rfl (divStep 1 prime12269 rfl (divStep 1 prime158762979721 rfl divOne)))))

theorem cap1355712646745076505 : Cap 1355712646745076505 13 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime61 rfl (divStep 1 prime113 rfl (divStep 1 prime39335924756857 rfl divOne))))

theorem cap1355712646745076506 : Cap 1355712646745076506 4 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime31 rfl (divStep 1 prime21866333012017363 rfl divOne)))

theorem cap1355712646745076507 : Cap 1355712646745076507 2 :=
  divisorCap (by decide)
    (divStep 2 prime3 rfl (divStep 1 prime150634738527230723 rfl divOne))

theorem cap1355712646745076508 : Cap 1355712646745076508 41 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 1 prime7 rfl (divStep 1 prime11971 rfl (divStep 1 prime37517 rfl (divStep 1 prime107808023 rfl divOne)))))

theorem cap1355712646745076509 : Cap 1355712646745076509 14 :=
  divisorCap (by decide)
    (divStep 1 prime307 rfl (divStep 1 prime2671 rfl (divStep 1 prime1174969 rfl (divStep 1 prime1407113 rfl divOne))))

theorem cap1355712646745076510 : Cap 1355712646745076510 180 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime3 rfl (divStep 1 prime5 rfl (divStep 2 prime11 rfl (divStep 1 prime19 rfl (divStep 1 prime101 rfl (divStep 1 prime194619363383 rfl divOne)))))))

theorem cap1355712646745076511 : Cap 1355712646745076511 29 :=
  divisorCap (by decide)
    (divStep 3 prime17 rfl (divStep 1 prime127 rfl (divStep 1 prime5849 rfl (divStep 1 prime371480089 rfl divOne))))

theorem cap1355712646745076512 : Cap 1355712646745076512 41 :=
  divisorCap (by decide)
    (divStep 5 prime2 rfl (divStep 1 prime89 rfl (divStep 1 prime521 rfl (divStep 1 prime913671207289 rfl divOne))))

theorem cap1355712646745076513 : Cap 1355712646745076513 13 :=
  divisorCap (by decide)
    (divStep 1 prime3 rfl (divStep 1 prime227 rfl (divStep 1 prime8803 rfl (divStep 1 prime226146480691 rfl divOne))))

theorem cap1355712646745076514 : Cap 1355712646745076514 13 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime5419 rfl (divStep 1 prime671537 rfl (divStep 1 prime186272419 rfl divOne))))

theorem cap1355712646745076515 : Cap 1355712646745076515 124 :=
  divisorCap (by decide)
    (divStep 1 prime5 rfl (divStep 1 prime7 rfl (divStep 1 prime107 rfl (divStep 1 prime379 rfl (divStep 1 prime701 rfl (divStep 1 prime32429 rfl (divStep 1 prime42017 rfl divOne)))))))

theorem cap1355712646745076516 : Cap 1355712646745076516 276 :=
  divisorCap (by decide)
    (divStep 2 prime2 rfl (divStep 3 prime3 rfl (divStep 2 prime13 rfl (divStep 1 prime397 rfl (divStep 1 prime1459 rfl (divStep 1 prime128236421 rfl divOne))))))

theorem cap1355712646745076517 : Cap 1355712646745076517 6 :=
  divisorCap (by decide)
    (divStep 1 prime617 rfl (divStep 1 prime3453559 rfl (divStep 1 prime636232139 rfl divOne)))

theorem cap1355712646745076518 : Cap 1355712646745076518 5 :=
  divisorCap (by decide)
    (divStep 1 prime2 rfl (divStep 1 prime75767831 rfl (divStep 1 prime8946492389 rfl divOne)))

theorem total1355712646745076480 : Cost 1355712646745076480 38 257309520287 :=
    (stepCost (y:=1355712646745076480) cap1355712646745076481
    (stepCost (y:=1355712646745076481) cap1355712646745076482
    (stepCost (y:=1355712646745076482) cap1355712646745076483
    (stepCost (y:=1355712646745076483) cap1355712646745076484
    (stepCost (y:=1355712646745076484) cap1355712646745076485
    (stepCost (y:=1355712646745076485) cap1355712646745076486
    (stepCost (y:=1355712646745076486) cap1355712646745076487
    (stepCost (y:=1355712646745076487) cap1355712646745076488
    (stepCost (y:=1355712646745076488) cap1355712646745076489
    (stepCost (y:=1355712646745076489) cap1355712646745076490
    (stepCost (y:=1355712646745076490) cap1355712646745076491
    (stepCost (y:=1355712646745076491) cap1355712646745076492
    (stepCost (y:=1355712646745076492) cap1355712646745076493
    (stepCost (y:=1355712646745076493) cap1355712646745076494
    (stepCost (y:=1355712646745076494) cap1355712646745076495
    (stepCost (y:=1355712646745076495) cap1355712646745076496
    (stepCost (y:=1355712646745076496) cap1355712646745076497
    (stepCost (y:=1355712646745076497) cap1355712646745076498
    (stepCost (y:=1355712646745076498) cap1355712646745076499
    (stepCost (y:=1355712646745076499) cap1355712646745076500
    (stepCost (y:=1355712646745076500) cap1355712646745076501
    (stepCost (y:=1355712646745076501) cap1355712646745076502
    (stepCost (y:=1355712646745076502) cap1355712646745076503
    (stepCost (y:=1355712646745076503) cap1355712646745076504
    (stepCost (y:=1355712646745076504) cap1355712646745076505
    (stepCost (y:=1355712646745076505) cap1355712646745076506
    (stepCost (y:=1355712646745076506) cap1355712646745076507
    (stepCost (y:=1355712646745076507) cap1355712646745076508
    (stepCost (y:=1355712646745076508) cap1355712646745076509
    (stepCost (y:=1355712646745076509) cap1355712646745076510
    (stepCost (y:=1355712646745076510) cap1355712646745076511
    (stepCost (y:=1355712646745076511) cap1355712646745076512
    (stepCost (y:=1355712646745076512) cap1355712646745076513
    (stepCost (y:=1355712646745076513) cap1355712646745076514
    (stepCost (y:=1355712646745076514) cap1355712646745076515
    (stepCost (y:=1355712646745076515) cap1355712646745076516
    (stepCost (y:=1355712646745076516) cap1355712646745076517
    (stepCost (y:=1355712646745076517) cap1355712646745076518
    (tailCost (y:=1355712646745076518) (s:=1164350740) (by decide))))))))))))))))))))))))))))))))))))))))

theorem row1355712646745076480 : Covered 1355712646745076480 :=
  cover row677856327409414440 (guardCost total1355712646745076480 (by decide)) (by decide)

theorem longSurvival (k : ℕ) (hk : 32 ≤ k) : Pass (1/2^k) (2^60) :=
  dyadic row1355712646745076480 (by decide) hk

end Subsum
