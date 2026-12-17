module
public import Proofs.Polynomial.PolyZmodPrime3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_le_lem_6697 (h_step_30786 : auxDef_1520) (habc : aux_decl_844) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ NaturalInequalityAtInternal ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, h_step_30786 ε K (max K 1) (le_max_left K 1) hK⟩

theorem aux_exists_lem_141 (h_step_27543 : auxDef_6523) (h_step_40814 : auxDef_11863)
    (habc : aux_decl_844) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, auxDef_2722 ε K :=
  (habc ε hε).imp fun K hK => h_step_40814 h_step_27543 ε K hε hK

theorem aux_exists_lem_414 (h_step_27543 : auxDef_6523) (h_step_40814 : auxDef_11863)
    (h_step_21338 : auxDef_4144) (habc : aux_decl_844) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, auxDef_9540 ε K :=
  (aux_exists_lem_141 h_step_27543 h_step_40814 habc ε hε).imp fun K hK => h_step_21338 h_step_27543 ε K hε hK

theorem aux_exists_lem_539 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_40814 : auxDef_11863) (h_step_1483 : auxDef_5182) (habc : aux_decl_844) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, auxDef_1049 ε K :=
  (aux_exists_lem_141 h_step_27543 h_step_40814 habc ε hε).imp fun K hK => h_step_1483 h_step_27543 h_step_30690 ε K hε hK

theorem aux_lem_32309 (h_step_27543 : auxDef_6523) (h_step_40814 : auxDef_11863)
    (h_step_21338 : auxDef_4144) (h_step_6760 : auxDef_355) : auxDef_2883 := fun habc =>
  h_step_6760 (aux_exists_lem_414 h_step_27543 h_step_40814 h_step_21338 habc)

theorem aux_lem_6389 (h_step_27543 : auxDef_6523) (h_step_40814 : auxDef_11863)
    (h_step_21338 : auxDef_4144) (h_step_25310 : auxDef_4369) : auxDef_8327 := fun habc =>
  h_step_25310 (aux_exists_lem_414 h_step_27543 h_step_40814 h_step_21338 habc (1 / 11) (by norm_num))

theorem aux_lem_23089 (h_step_27543 : auxDef_6523)
    (h_step_40814 : auxDef_11863) (h_step_21338 : auxDef_4144)
    (h_step_16921 : auxDef_9387) : auxDef_7200 := fun habc =>
  h_step_16921 (aux_exists_lem_414 h_step_27543 h_step_40814 h_step_21338 habc)

theorem aux_lem_16312 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_3341 : auxDef_7478) (h_step_40814 : auxDef_11863) (h_step_1483 : auxDef_5182)
    (h_step_9574 : auxDef_1686) : auxDef_3838 := fun habc =>
  h_step_9574 h_step_3341
    (aux_exists_lem_539 h_step_27543 h_step_30690 h_step_40814 h_step_1483 habc (1 / 83) (by norm_num))

theorem aux_lem_23119 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_3341 : auxDef_7478) (h_step_40814 : auxDef_11863) (h_step_1483 : auxDef_5182)
    (h_step_9574 : auxDef_1686) (h_step_55225 : auxDef_7426) :
    auxDef_12008 := fun habc =>
  h_step_55225 (aux_lem_16312 h_step_27543 h_step_30690 h_step_3341 h_step_40814 h_step_1483 h_step_9574 habc)

theorem aux_lem_4797 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_40814 : auxDef_11863) (h_step_1483 : auxDef_5182)
    (h_step_26465 : auxDef_7934) : auxDef_3199 := fun habc =>
  h_step_26465 (aux_exists_lem_539 h_step_27543 h_step_30690 h_step_40814 h_step_1483 habc (1 / 6) (by norm_num))

theorem aux_lem_14528 (h_step_27543 : auxDef_6523) (h_step_38945 : auxDef_1871)
    (h_step_13556 : auxDef_3190) : auxDef_5473 := fun habc =>
  h_step_13556 ((habc (1 / 2) (by norm_num)).imp fun K hK => h_step_38945 h_step_27543 K hK)

theorem aux_lem_22926 (h_step_27543 : auxDef_6523) (h_step_2994 : primeDef_30)
    (h_step_19201 : polyCoeffEvalDef_12) (h_step_34036 : auxDef_7384)
    (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_3741)
    (h_step_13622 : auxDef_11909) : auxDef_4188 := fun habc =>
  h_step_13622 h_step_19201 h_step_34036 fun ε hε =>
    (aux_exists_lem_141 h_step_27543 h_step_40814 habc ε hε).imp fun K hK =>
      h_step_38945 h_step_27543 h_step_2994 ε K hε hK

theorem aux_lem_17478 (h_step_27543 : auxDef_6523) (h_step_2994 : primeDef_30)
    (h_step_38945 : auxDef_9914) (h_step_54313 : auxDef_888) : auxDef_2516 :=
  fun habc => h_step_54313 ⟨1, (habc 1 one_pos).imp fun K hK => h_step_38945 h_step_27543 h_step_2994 1 K one_pos hK⟩

theorem aux_lem_26093 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_30786 : auxDef_1520) (h_step_309 : primeDef_146) (h_step_38945 : auxDef_12019)
    (h_step_22293 : auxDef_7713) (h_step_27288 : auxDef_7147) : auxDef_2692 :=
  fun habc => h_step_27288 h_step_309 <| h_step_22293 fun ε hε =>
    (aux_le_lem_6697 h_step_30786 habc ε hε).imp fun K hK => h_step_38945 h_step_27543 h_step_30690 ε K hε hK.1 hK.2

theorem aux_lem_18644 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_38945 : auxDef_11610) (h_step_47043 : auxDef_7208) : auxDef_2840 :=
  fun habc => h_step_47043 ((habc (1 / 6) (by norm_num)).imp fun K hK => h_step_38945 h_step_27543 h_step_30690 K hK)

theorem aux_lem_8622 (h_step_27543 : auxDef_6523) (h_step_40814 : auxDef_11863)
    (h_step_38945 : auxDef_3627) (h_step_32014 : auxDef_13565) : auxDef_9051 :=
  fun habc => h_step_32014 fun ε hε =>
    (aux_exists_lem_141 h_step_27543 h_step_40814 habc ε hε).imp fun K hK => h_step_38945 h_step_27543 ε K hε hK

theorem aux_lem_3966 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_3627)
    (h_step_32014 : auxDef_13565) (h_step_47043 : auxDef_9312) :
    auxDef_1999 := fun habc =>
  h_step_47043 h_step_30690 (aux_lem_8622 h_step_27543 h_step_40814 h_step_38945 h_step_32014 habc)

theorem aux_lem_30360 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_2994 : primeDef_30) (h_step_40814 : auxDef_11863)
    (h_step_38945 : auxDef_5714) (h_step_47043 : auxDef_3553) :
    auxDef_462 := fun habc =>
  h_step_47043 h_step_30690 <| (aux_exists_lem_141 h_step_27543 h_step_40814 habc (1 / 4) (by norm_num)).imp
    fun K hK => h_step_38945 h_step_27543 h_step_2994 (1 / 4) K (by norm_num) hK

theorem aux_lem_26018 (h_step_27543 : auxDef_6523) (h_step_54599 : auxDef_11534)
    (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_6054)
    (h_step_26942 : auxDef_9701) : auxDef_11012 := fun habc =>
  h_step_26942 fun ε hε =>
    (aux_exists_lem_141 h_step_27543 h_step_40814 habc ε hε).imp fun K hK => h_step_38945 h_step_27543 h_step_54599 ε K hε hK

theorem aux_lem_5832 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_54599 : auxDef_11534) (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_6054)
    (h_step_26942 : auxDef_9701) (h_step_47043 : auxDef_13891) :
    auxDef_7703 := fun habc =>
  h_step_47043 h_step_30690 (aux_lem_26018 h_step_27543 h_step_54599 h_step_40814 h_step_38945 h_step_26942 habc)

theorem aux_lem_32838 (h_step_27543 : auxDef_6523) (h_step_30690 : auxDef_6201)
    (h_step_54599 : auxDef_11534) (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_6054)
    (h_step_26942 : auxDef_9701) (h_step_309 : auxDef_9235) :
    auxDef_6995 := fun habc =>
  h_step_309 h_step_30690 (aux_lem_26018 h_step_27543 h_step_54599 h_step_40814 h_step_38945 h_step_26942 habc)

theorem aux_lem_12928 (h_step_27543 : auxDef_6523) (h_step_38945 : auxDef_13809)
    (h_step_17266 : auxDef_3902) : auxDef_11420 := fun habc =>
  h_step_17266 ((habc (1 / 17) (by norm_num)).imp fun K hK => h_step_38945 h_step_27543 K hK)

theorem aux_lem_23114 (h_step_27543 : auxDef_6523) (h_step_30786 : auxDef_1520)
    (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_10597)
    (h_step_4730 : auxDef_12241) : auxDef_13452 := fun habc => by
  obtain ⟨K, hK1, hK⟩ := aux_le_lem_6697 h_step_30786 habc (1 / 4) (by norm_num)
  exact h_step_4730 ⟨K, by linarith,
    h_step_38945 h_step_27543 (1 / 4) K (by norm_num) hK1 (h_step_40814 h_step_27543 (1 / 4) K (by norm_num) hK)⟩

theorem aux_lem_12584 (h_step_27543 : auxDef_6523) (h_step_30786 : auxDef_1520)
    (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_10597)
    (h_step_4730 : auxDef_12241) (h_step_1274 : auxDef_1596) :
    auxDef_9167 := fun habc =>
  h_step_1274 (aux_lem_23114 h_step_27543 h_step_30786 h_step_40814 h_step_38945 h_step_4730 habc)

theorem aux_lem_28288 (h_step_27543 : auxDef_6523) (h_step_38945 : auxDef_11009)
    (h_step_7702 : auxDef_11658) : auxDef_8605 := fun habc =>
  h_step_7702 fun ε hε => (habc ε hε).imp fun K hK => h_step_38945 h_step_27543 ε K hε hK

theorem aux_lem_1687 (h_step_2994 : primeDef_30)
    (h_step_38945 : auxDef_5325) (h_step_35302 : auxDef_5977) : auxDef_5657 :=
  fun habc => h_step_35302 <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, h_step_38945 h_step_2994 1 K one_pos hK⟩

theorem aux_lem_25924 (h_step_27543 : auxDef_6523) (h_step_33892 : cardDef_92)
    (h_step_40814 : auxDef_11863) (h_step_38945 : auxDef_3627)
    (h_step_32014 : auxDef_13565) (h_step_27739 : auxDef_1362) : auxDef_12544 :=
  fun habc =>
    h_step_27739 h_step_33892 (aux_lem_8622 h_step_27543 h_step_40814 h_step_38945 h_step_32014 habc)

theorem aux_lem_16082 (h_step_46633 : auxDef_12594) (h_step_1264 : auxDef_3588) :
    auxDef_1080 :=
  h_step_1264 h_step_46633

end AuxNs3019
