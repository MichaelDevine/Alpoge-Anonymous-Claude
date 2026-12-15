import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

namespace CombinatoricsGraphNs1004

variable {L : Type} [Field L] (S : MatrixLinearNs2202 L) (T : Set S.ι)

theorem combinatorics_graph_mem_lem_86 (β : S.CoreArithmeticNs3758) : (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)).1 = (S.matrix_linear_eq_lem_3368 β).1 := by
  unfold MatrixLinearNs2202.log_eventually_lem_8
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem combinatorics_graph_ne_lem_24 (β : S.CoreArithmeticNs3758) : S.log_eventually_lem_8 β = β ∨ S.log_eventually_lem_8 β ∈ S.convexMeasureDef_14 := by
  unfold MatrixLinearNs2202.log_eventually_lem_8
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem combinatorics_graph_mem_lem_176 {γ : S.CoreArithmeticNs3758} (h : (S.matrix_linear_eq_lem_3368 γ).1 ≠ γ.1) : γ ∈ S.convexMeasureDef_14 :=
  S.inj_iff_lem_34.mpr fun e => h (by rw [e])

variable {S T}

theorem combinatorics_graph_eq_lem_6316 (hK : CoreArithmeticStruct422) (hT : S.CoreArithmeticStruct336 T) {η γ : S.CoreArithmeticNs3758} (hη : η ∈ S.convexMeasureDef_14) (hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T)
    (hγ : γ ∈ S.convexMeasureDef_14) (he : (S.matrix_linear_eq_lem_3368 γ).1 = (S.matrix_linear_eq_lem_3368 η).1) : γ = η ∨ γ = S.log_eventually_lem_8 η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have h_eq_hyp_8490 : S.val (S.matrix_linear_eq_lem_3368 η).1 ≤ 1 := by omega
    unfold MatrixLinearNs2202.val at h_eq_hyp_8490
    exact S.inj_bij_eq_lem_2 (Finset.card_le_one.mp h_eq_hyp_8490 _ (Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.matrix_linear_eq_lem_3368 γ) (S.artin_galois_ne_zero_lem_92.mpr hγ)).mp he with h | h
    · exact Or.inl (S.inj_bij_eq_lem_2 h)
    · exact Or.inr (S.inj_bij_eq_lem_2 h)

theorem matrix_linear_eq_of_zmod_lem_102 (hT : S.CoreArithmeticStruct336 T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.convexMeasureDef_14, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold MatrixLinearNs2202.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem combinatorics_graph_prop_lem_348 (hT : S.CoreArithmeticStruct336 T) {η : S.CoreArithmeticNs3758} (hη : η.1 ∉ T) (hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T) :
    (S.log_eventually_lem_8 η).1 ∉ T := by
  rcases combinatorics_graph_ne_lem_24 S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.IsMatrixLePred24 (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 η)) (S.artin_galois_ne_zero_lem_92.mpr h) (by rw [combinatorics_graph_mem_lem_86]; exact hj)
    rw [S.prop_fld_1118] at this
    exact this hf

theorem combinatorics_graph_mem_lem_66 (hT : S.CoreArithmeticStruct336 T) {η : S.CoreArithmeticNs3758} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold MatrixLinearNs2202.next
  split_ifs with hj
  · exact combinatorics_graph_prop_lem_348 hT hη hj
  · exact hj

theorem combinatorics_graph_mem_lem_158 {η : S.CoreArithmeticNs3758} (hη : η.1 ∉ T) (hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T) : η ∈ S.convexMeasureDef_14 :=
  combinatorics_graph_mem_lem_176 S fun e => hη (by rw [← e]; exact hj)

theorem combinatorics_graph_eq_lem_58 {η : S.CoreArithmeticNs3758} (hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T) : S.next T η = S.log_eventually_lem_8 η := by
  unfold MatrixLinearNs2202.next; rw [if_pos hj]

theorem combinatorics_graph_eq_lem_588 {η : S.CoreArithmeticNs3758} (hj : (S.matrix_linear_eq_lem_3368 η).1 ∉ T) : S.next T η = S.matrix_linear_eq_lem_3368 η := by
  unfold MatrixLinearNs2202.next; rw [if_neg hj]

theorem core_arithmetic_eq_lem_6076 (hK : CoreArithmeticStruct422) (hT : S.CoreArithmeticStruct336 T) {η : S.CoreArithmeticNs3758} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T
  · have h2 : (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 η)).1 ∈ T := by rw [combinatorics_graph_mem_lem_86]; exact hj
    rw [combinatorics_graph_eq_lem_58 hj, combinatorics_graph_eq_lem_58 h2]
    rcases combinatorics_graph_ne_lem_24 S η with h | h
    · rw [h, h]
    · rcases combinatorics_graph_eq_lem_6316 hK hT h h2 (combinatorics_graph_mem_lem_158             hη hj) (combinatorics_graph_mem_lem_86 S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [combinatorics_graph_eq_lem_588 hj, combinatorics_graph_eq_lem_588 (by rw [S.prop_fld_1118]; exact hη), S.prop_fld_1118]

def injDef_56 {γ : S.CoreArithmeticNs3758} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, Place L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem inj_eq_lem_572 : Function.Injective (S.coreArithmeticDef_1080 T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [MatrixLinearNs2202.coreArithmeticDef_1080, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def combinatoricsGraphDef_148 (hT : S.CoreArithmeticStruct336 T) (β : Σ i : {i // i ∉ T}, Place L (S.K i.1)) : Σ i : {i // i ∉ T}, Place L (S.K i.1) :=
  injDef_56 (combinatorics_graph_mem_lem_66 hT (η := S.coreArithmeticDef_1080 T β) β.1.2)

def derivDef_8 (hK : CoreArithmeticStruct422) (hT : S.CoreArithmeticStruct336 T) : S.CoreArithmeticNs2686 T where
  matrix_linear_eq_lem_3368 := combinatoricsGraphDef_148 hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := matrix_linear_eq_of_zmod_lem_102 hT hi
      exact ⟨⟨_, hT.IsMatrixLePred24 γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  prop_fld_1118 β := by
    apply inj_eq_lem_572
    exact core_arithmetic_eq_lem_6076 hK hT (η := S.coreArithmeticDef_1080 T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.coreArithmeticDef_1080 T) (Set.injOn_of_injective inj_eq_lem_572)
      S.convexMeasureDef_14.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β) = S.coreArithmeticDef_1080 T β := S.core_arithmetic_iff_lem_156.mp hn
    apply inj_eq_lem_572
    show S.next T (S.coreArithmeticDef_1080 T β) = S.coreArithmeticDef_1080 T β
    rw [combinatorics_graph_eq_lem_588 (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have core_arithmetic_eq_lem_15176 : (S.next T (S.coreArithmeticDef_1080 T β)).1 = (S.coreArithmeticDef_1080 T β).1 := congrArg Subtype.val hc
    have coeff_ne_zero_of_val_lem : S.next T (S.coreArithmeticDef_1080 T β) ≠ S.coreArithmeticDef_1080 T β := fun e => h (inj_eq_lem_572 e)
    by_cases hj : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T
    · rw [combinatorics_graph_eq_lem_58 hj] at core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
      exact hT.coreArithmeticDef_324 _ (combinatorics_graph_mem_lem_158 (η := S.coreArithmeticDef_1080 T β) β.1.2 hj) hj coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176
    · rw [combinatorics_graph_eq_lem_588 hj] at core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
      exact S.other _ coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176
  spec _ := rfl

theorem combinatorics_graph_iff_lem_100 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : ComplexAnalyticNs64 Ω F S) (i : S.ι) (x : Place Ω F) :
    M.CoreArithmeticNs212 i x ↔ (M.sp x).1 = i ∨ (S.matrix_linear_eq_lem_3368 (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.prop_fld_1118]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.matrix_linear_eq_lem_3368 (M.sp x), h, Or.inr (S.prop_fld_1118 _).symm⟩

theorem sum_eq_lem_20 (hK : CoreArithmeticStruct422) (hT : S.CoreArithmeticStruct336 T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : ComplexAnalyticNs64 Ω F S) (x : Place Ω F) : ∃ s : S.CoreArithmeticNs3758, s.1 ∉ T ∧ ∀ η : S.CoreArithmeticNs3758, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.matrix_linear_eq_lem_3368 η).1 ∈ T then M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, prop_fld_1244⟩ := matrix_linear_eq_of_zmod_lem_102 hT h0
    have h_mem_hyp_3950 : δ.1 ∈ T := by rw [prop_fld_1244]; exact h0
    refine ⟨S.matrix_linear_eq_lem_3368 δ, hT.IsMatrixLePred24 δ hδ h_mem_hyp_3950, fun η hη => ?_⟩
    by_cases hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T
    · rw [if_pos hj, combinatorics_graph_iff_lem_100, combinatorics_graph_eq_lem_58 hj]
      constructor
      · rintro (h | h)
        · left; rw [← prop_fld_1244, ← h, S.prop_fld_1118]
        · left; rw [← prop_fld_1244, ← combinatorics_graph_mem_lem_86 S η, ← h, S.prop_fld_1118]
      · intro h
        have hd : (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 δ)).1 = (S.matrix_linear_eq_lem_3368 η).1 := by
          rw [S.prop_fld_1118, prop_fld_1244]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.convexMeasureDef_14
            · have : (S.matrix_linear_eq_lem_3368 (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.IsMatrixLePred24 _ hm h0)
            · rw [S.core_arithmetic_iff_lem_156.mp hm] at h; exact h
        exact combinatorics_graph_eq_lem_6316 hK hT (combinatorics_graph_mem_lem_158 hη hj) hj (S.artin_galois_ne_zero_lem_92.mpr hδ) hd
    · rw [if_neg hj, combinatorics_graph_eq_lem_588 hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.matrix_linear_eq_lem_3368 η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.prop_fld_1118]; exact h_mem_hyp_3950) hj
        · exact absurd (by rw [← S.inj_bij_eq_lem_2 h]; exact h_mem_hyp_3950) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.matrix_linear_eq_lem_3368 η).1 ∈ T
    · rw [if_pos hj, combinatorics_graph_iff_lem_100, combinatorics_graph_eq_lem_58 hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, combinatorics_graph_mem_lem_86]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact combinatorics_graph_eq_lem_6316 hK hT (combinatorics_graph_mem_lem_158 hη hj) hj (combinatorics_graph_mem_lem_158 h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, combinatorics_graph_eq_lem_588 hj]
      exact Iff.rfl

end CombinatoricsGraphNs1004

open CombinatoricsGraphNs1004 in
theorem combinatorics_graph_eq_lem_1452 : IsArtinGaloisEqPred268 := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨derivDef_8 hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := matrix_linear_eq_of_zmod_lem_102 hT hi
    exact ⟨injDef_56 (γ := S.matrix_linear_eq_lem_3368 γ) (hT.IsMatrixLePred24 γ hγ hi), by show (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 γ)).1 = γ.1; rw [S.prop_fld_1118]⟩
  · have h := fun x => sum_eq_lem_20 hK hT M x
    choose s hs h_lt_hyp_964 using h
    refine ⟨fun x => injDef_56 (hs x), fun p β x => ?_⟩
    show injDef_56 (hs x) = β ∨ injDef_56 (hs x) = combinatoricsGraphDef_148 hT β ↔ _
    rw [← h_lt_hyp_964 x (S.coreArithmeticDef_1080 T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.coreArithmeticDef_1080 T) h
      · right; exact congrArg (S.coreArithmeticDef_1080 T) h
    · rintro (h | h)
      · left; exact inj_eq_lem_572 h
      · right; exact inj_eq_lem_572 h

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
