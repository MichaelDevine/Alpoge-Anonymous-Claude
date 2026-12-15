import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs3018

variable {L : Type} [Field L] {S : MatrixLinearNs2202 L}

def IsConvexMeasureExistsPred2 (β : S.CoreArithmeticNs3758) (i : S.ι) : SchemesCurvesNs8 L (S.K i) :=
  SchemesCurvesNs8.wittCoeffWittDef fun P => if (⟨i, P⟩ : S.CoreArithmeticNs3758) = β then 1 else 0

theorem core_arithmetic_eq_lem_2342 (β : S.CoreArithmeticNs3758) (i : S.ι) (P : Place L (S.K i)) :
    IsConvexMeasureExistsPred2 β i P = if (⟨i, P⟩ : S.CoreArithmeticNs3758) = β then 1 else 0 := by
  unfold IsConvexMeasureExistsPred2
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.CoreArithmeticNs3758) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.CoreArithmeticNs3758) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem artin_galois_le_lem_1862 (β : S.CoreArithmeticNs3758) : IsConvexMeasureExistsPred2 β β.1 β.2 = 1 := by
  rw [core_arithmetic_eq_lem_2342]
  exact if_pos rfl

theorem artin_galois_le_lem_3552 (β : S.CoreArithmeticNs3758) (i : S.ι) : 0 ≤ IsConvexMeasureExistsPred2 β i := by
  intro P
  rw [core_arithmetic_eq_lem_2342]
  split_ifs <;> simp

theorem artin_galois_le_lem_2144 (β : S.CoreArithmeticNs3758) (i : S.ι) : (IsConvexMeasureExistsPred2 β i).deg_ne_lem ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : IsConvexMeasureExistsPred2 ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [core_arithmetic_eq_lem_2342, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.CoreArithmeticNs3758) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index rfl]
  · have e : IsConvexMeasureExistsPred2 ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.CoreArithmeticNs3758) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [core_arithmetic_eq_lem_2342, if_neg h1]
      rfl
    rw [e, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_zero_index]
    norm_num

theorem artin_galois_le_lem_3216 (i : S.ι) (P : Place L (S.K i)) : 0 ≤ S.matrixLinearDef_696 i P := by
  unfold MatrixLinearNs2202.matrixLinearDef_696
  by_cases h : (Function.support fun P : Place L (S.K i) =>
      (if (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 then (1 : ℤ) else 0)).Finite
  · rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ h]
    split_ifs <;> simp
  · unfold SchemesCurvesNs8.wittCoeffWittDef
    rw [dif_neg h]
    simp

theorem artin_galois_eq_lem_9862 {β : S.CoreArithmeticNs3758} (hβ : β ∈ S.convexMeasureDef_14) : S.matrixLinearDef_696 β.1 β.2 = 1 := by
  unfold MatrixLinearNs2202.matrixLinearDef_696
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.convexMeasureDef_14.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end ArtinGaloisNs3018

theorem ArtinGaloisNs3018 : IsMatrixLinearEqPred1284 := by
  intro k hR hO matrix_eq_zero_lem_168 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : LinearRecurrenceNs64 := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hMod : IsModel X b.1 M := k.coreArithmeticDef_8 hB X hM
  have hV := hM.toCoreArithmeticNs1792
  have h_mem_hyp_1618 := hG.ne β
  have h_ne_zero_hyp_72 := hG.ne (S.matrix_linear_eq_lem_3368 β)
  have h_step_hyp_49580 : G β / G (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) := by
    have h := hG.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)
    rwa [S.prop_fld_1118] at h
  have hA : ∀ c ∈ M.CoreArithmeticNs16 β, ∀ γ : S.CoreArithmeticNs3758,
      (if γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β then c * G β else 0) / G γ ∈ M.CoreArithmeticNs16 γ ∧
      (if S.matrix_linear_eq_lem_3368 γ = β ∨ S.matrix_linear_eq_lem_3368 γ = S.matrix_linear_eq_lem_3368 β then c * G β else 0) =
        (if γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.matrix_linear_eq_lem_3368 γ = β ∨ S.matrix_linear_eq_lem_3368 γ = S.matrix_linear_eq_lem_3368 β) ↔ (γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.prop_fld_1118]
        · left
          exact S.inj_bij_eq_lem_2 h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.prop_fld_1118]
    by_cases h : γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self h_mem_hyp_1618, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.matrix_linear_eq_lem_3368 β)).mul_mem
          (show c ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) by rw [M.artin_galois_iff_lem_772]; exact hc) h_step_hyp_49580
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, h_step_hyp_30804⟩ := matrix_eq_zero_lem_168 L Ω F t hB X b S M hM G (ArtinGaloisNs3018.IsConvexMeasureExistsPred2 β)
      (fun γ => if γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β then 1 * G β else 0) hG
      (fun i => ⟨ArtinGaloisNs3018.artin_galois_le_lem_3552 β i, by
        have h1 := ArtinGaloisNs3018.artin_galois_le_lem_2144 β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := h_step_hyp_30804 β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self h_mem_hyp_1618] at h1
    have hi : (1 : ℤ) ≤ ArtinGaloisNs3018.IsConvexMeasureExistsPred2 β β.1 β.2 + S.matrixLinearDef_696 β.1 β.2 := by
      have := ArtinGaloisNs3018.artin_galois_le_lem_3216 β.1 β.2
      rw [ArtinGaloisNs3018.artin_galois_le_lem_1862]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
    rw [map_one, ← hV.ideal_iff_lem_106 β.1, ← hV.core_arithmetic_eq_lem_7778 (hφ β).2.1 (by simp)]
    exact β.2.sum_mem_lem_1812 hi h1
  · intro hd
    have coreArithmeticDef_1500 := hM.par β
    obtain ⟨φ, hφ, h_step_hyp_30804⟩ := matrix_eq_zero_lem_168 L Ω F t hB X b S M hM G
      (fun i => ArtinGaloisNs3018.IsConvexMeasureExistsPred2 β i + ArtinGaloisNs3018.IsConvexMeasureExistsPred2 (S.matrix_linear_eq_lem_3368 β) i)
      (fun γ => if γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (ArtinGaloisNs3018.artin_galois_le_lem_3552 β i) (ArtinGaloisNs3018.artin_galois_le_lem_3552 _ i), by
        have h1 := ArtinGaloisNs3018.artin_galois_le_lem_2144 β i
        have h2 := ArtinGaloisNs3018.artin_galois_le_lem_2144 (S.matrix_linear_eq_lem_3368 β) i
        have h3 := hd i
        show S.d i + (ArtinGaloisNs3018.IsConvexMeasureExistsPred2 β i + ArtinGaloisNs3018.IsConvexMeasureExistsPred2 (S.matrix_linear_eq_lem_3368 β) i).deg_ne_lem < artinGaloisDef_464 M G i
        rw [SchemesCurvesNs8.witt_subspace_le_lem_1044]
        omega⟩)
      (hA _ coreArithmeticDef_1500.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := h_step_hyp_30804 β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          ArtinGaloisNs3018.IsConvexMeasureExistsPred2 β β.1 β.2 + ArtinGaloisNs3018.IsConvexMeasureExistsPred2 (S.matrix_linear_eq_lem_3368 β) β.1 β.2 + S.matrixLinearDef_696 β.1 β.2 := by
        have e1 := ArtinGaloisNs3018.artin_galois_le_lem_1862 β
        have e2 := ArtinGaloisNs3018.artin_galois_le_lem_3552 (S.matrix_linear_eq_lem_3368 β) β.1 β.2
        have matrix_linear_eq_lem_9940 := ArtinGaloisNs3018.artin_galois_le_lem_3216 β.1 β.2
        by_cases hn : β ∈ S.convexMeasureDef_14
        · have matrix_linear_eq_lem_662 := ArtinGaloisNs3018.artin_galois_eq_lem_9862 hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.matrix_linear_eq_lem_3368 β = β := S.core_arithmetic_iff_lem_156.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self h_mem_hyp_1618, mul_one,
        hV.core_arithmetic_eq_lem_7778 (hφ β).2.1 coreArithmeticDef_1500.1.2.1] at h1
      have norm_le_lem_480 := β.2.sum_mem_lem_1812 hi h1
      have hp1 : β.2.suppSumProdDef 1 (M.red β.1 (M.par β)) := Or.inr coreArithmeticDef_1500.2.1.ge
      have hs1 : β.2.suppSumProdDef 1 (M.red β.1 (φ / G β)) := by
        have h := hC.artinGaloisDef_482 _ _ β.2 1 _ _ (β.2.sum_mem_lem_1812 (by norm_num) norm_le_lem_480) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := coreArithmeticDef_1500.2.1
        rw [h, Place.artin_galois_eq_zero_lem_4] at h'
        norm_num at h'
      by_contra coeff_ne_zero_of_val_lem
      have det_eq_lem_132 : β.2.suppSumProdDef 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 det_eq_lem_132 norm_le_lem_480
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := coreArithmeticDef_1500.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, abs_eq_lem_1044⟩ := coreArithmeticDef_1500.2.2 hn
      have hpo := hM.par (S.matrix_linear_eq_lem_3368 β)
      have hvo : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par (S.matrix_linear_eq_lem_3368 β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.core_arithmetic_eq_zero_lem_196 _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, Place.artin_galois_eq_zero_lem_4] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.matrix_linear_eq_lem_3368 β).1) abs_eq_lem_1044
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := h_step_hyp_30804 (S.matrix_linear_eq_lem_3368 β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ ArtinGaloisNs3018.IsConvexMeasureExistsPred2 β (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 +
          ArtinGaloisNs3018.IsConvexMeasureExistsPred2 (S.matrix_linear_eq_lem_3368 β) (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 + S.matrixLinearDef_696 (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 := by
        have e1 := ArtinGaloisNs3018.artin_galois_le_lem_1862 (S.matrix_linear_eq_lem_3368 β)
        have e2 := ArtinGaloisNs3018.artin_galois_le_lem_3552 β (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2
        have matrix_linear_eq_lem_662 := ArtinGaloisNs3018.artin_galois_eq_lem_9862 (S.artin_galois_ne_zero_lem_92.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.matrix_linear_eq_lem_3368 β).1 ((φ - M.par β * G β) / G (S.matrix_linear_eq_lem_3368 β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.core_arithmetic_le_lem_5036 (hφ (S.matrix_linear_eq_lem_3368 β)).2.1 (hV.core_arithmetic_le_lem_4136 coreArithmeticDef_1500.1.2.2 h_step_hyp_49580.2.1)
      have hu : M.v (S.matrix_linear_eq_lem_3368 β).1 (G (S.matrix_linear_eq_lem_3368 β) / G β) ≤ 1 := (hG.matrix_linear_eq_lem_3368 β).2.2
      have h_mem_hyp_922 : G (S.matrix_linear_eq_lem_3368 β) / G β ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) := by
        rw [M.artin_galois_iff_lem_772]
        exact hG.matrix_linear_eq_lem_3368 β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.matrix_linear_eq_lem_3368 β) * (G (S.matrix_linear_eq_lem_3368 β) / G β) := by
        field_simp
        ring
      rw [heq, hV.zmod_le_lem_42 _ _ _ coreArithmeticDef_1500.1.2.2 (hV.core_arithmetic_le_lem_4136 hq hu), hV.zmod_le_lem_74 _ _ _ hq hu,
        (hV.core_arithmetic_eq_zero_lem_196 _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.matrix_linear_eq_lem_3368 β).2.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((S.matrix_linear_eq_lem_3368 β).2.sum_mem_lem_1812 hi h2)
        (hMod.value (S.matrix_linear_eq_lem_3368 β) _ h_mem_hyp_922).1
      rwa [add_zero] at h

end Arithmetic2.Parshin.CoreArithmeticNs12
