import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Matrix

namespace PolynomialRingsLiftNs4

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def sumDef_580 (b : ArtinGaloisDefsNs6 L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem sum_zmod_eq_lem (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem matrix_linear_eq_lem_2994 (b : ArtinGaloisDefsNs6 L t) :
    MatrixLinearNs1310 b.1 (sumDef_580 b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [sum_zmod_eq_lem]
  rfl

theorem submodule_eq_lem_340 : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem submodule_ne_zero_lem_24 : MatrixLinearLocalNs (sumDef_580 (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, submodule_eq_lem_340, matrix_linear_eq_lem_2994 b⟩, CoreArithmeticNs172.IsWittSubspaceLePred2, s, _, submodule_eq_lem_340, ?_,
    ⟨1, one_ne_zero, fun b _ => matrix_linear_eq_lem_2994 b⟩⟩
  intro γ b b' hm a
  rw [sum_zmod_eq_lem, sum_zmod_eq_lem]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem matrix_linear_exists_lem_976 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (sumDef_580 b v)) : submoduleDef_186 (sumDef_580 (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, matrix_linear_mem_lem_2736⟩ := mvpolyPolySumDef_62.product (v a) ha
  have hle : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (sumDef_580 b v)) ≤ fun b => matrixLinearDef_900 (b.1 (v a)) := fun b =>
    log_sum_prod_ne_zero_lem (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := mvpolyPolySumDef_62.val_fld_2324.mono mvpolyPolySumDef_62.both hs hsa hle
  unfold submoduleDef_186
  linarith

theorem convex_measure_le_lem_3602 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) {U : Submodule Ω (Fin s → Ω)} :
    submoduleDef_78 (sumDef_580 (L := L) (t := t)) U ≤ 0 := by
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hB
  have dl := k.val_fld_1726.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : MatrixLinearLocalNs sumDef_580 U := dl.sub _ ⊤ U submodule_ne_zero_lem_24 le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (sumDef_580 b) (ArtinGaloisStruct12 (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [convex_measure_eq_lem_7024, matrix_linear_eq_zero_lem_146]
    unfold submoduleDef_78
    simp only [h1]
    exact (mvpolyPolySumDef_62.val_fld_2324.mvpoly_poly_eq_lem_20).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → submoduleDef_78 (sumDef_580 (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, core_arithmetic_eq_lem_15176, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (matrix_linear_exists_lem_976 mvpolyPolySumDef_62 h0 (dl.line _ U v hU core_arithmetic_eq_lem_15176 h0).1)
  have hq : submoduleDef_78 (sumDef_580 (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end PolynomialRingsLiftNs4

open PolynomialRingsLiftNs4 in
theorem matrix_linear_eq_lem_12272 : IsMatrixLinearEqPred1378 := by
  intro k h_step_hyp_12044 L Ω _ _ _ t hB r ν hν s Ξ U hU
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hB
  have dl := k.val_fld_1726.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨h_step_hyp_10506, h_step_hyp_62476, -⟩ := h_step_hyp_12044 L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set h_step_hyp_53394 : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with h_step_hyp_60022
  set U' := U.comap f with h_step_hyp_40562
  have h_step_hyp_31472 : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have h_step_hyp_15198 : MatrixLinearLocalNs ν U' := dl.sub _ ⊤ U' hν le_top
  have h_step_hyp_47126 : MatrixLinearLocalNs h_step_hyp_53394 U' := dl.sub _ ⊤ U' h_step_hyp_10506 le_top
  have h1 : submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f ⊤) U = submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f U') U := by
    refine artin_galois_eq_of_submodule_lem_18 fun b y hy => ?_
    unfold coreArithmeticDef_68
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨v, show f v ∈ U from core_arithmetic_eq_lem_15176 ▸ hy, core_arithmetic_eq_lem_15176, rfl⟩
    · rintro ⟨v, -, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨v, trivial, core_arithmetic_eq_lem_15176, rfl⟩
  have h2 := (dl.schemes_curves_prop_lem_1224 ν f U' h_step_hyp_15198).2
  rw [h_step_hyp_31472] at h2
  have h3 := dl.map_le h_step_hyp_53394 sumDef_580 f U' (fun _ => 1) h_step_hyp_47126 (h_step_hyp_31472 ▸ (k.val_fld_1726.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U submodule_ne_zero_lem_24 le_top)
    (fun _ => one_pos) (by simp only [matrix_linear_eq_zero_lem_146]; exact matrix_linear_eq_zero_lem_1228)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : integrable_integral_eq_of_tendsto_lem (fun _ : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 1) = 0 := by
    simp only [matrix_linear_eq_zero_lem_146]
    exact mvpolyPolySumDef_62.val_fld_2324.mvpoly_poly_eq_lem_20
  rw [hm1, mul_zero, add_zero, h_step_hyp_31472] at h3
  have h4 := convex_measure_le_lem_3602 (L := L) (t := t) k hB (U := U)
  have h5 : submoduleDef_78 h_step_hyp_53394 (U' ⊓ LinearMap.ker f) = submoduleDef_78 ν (U' ⊓ LinearMap.ker f) := by
    refine artin_galois_eq_of_submodule_lem_18 fun b v core_arithmetic_eq_lem_15176 => ?_
    have abs_sum_le_lem_246 : Ξ *ᵥ v = 0 := by simpa [hf] using core_arithmetic_eq_lem_15176.2
    simp [h_step_hyp_60022, abs_sum_le_lem_246]
  obtain ⟨artin_galois_eq_lem_3870, hde⟩ := dl.drop_eq ν h_step_hyp_53394 U' h_step_hyp_15198 h_step_hyp_47126
  have core_arithmetic_eq_lem_23628 : (fun b => drop (ν b) (h_step_hyp_53394 b) U') ≤ IsLogPrimeEqPred ν Ξ := fun b => by
    have := (k.val_fld_1726.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).prop_fld_60 (h_step_hyp_53394 b) (ν b) ⊤ U' 1
      (h_step_hyp_10506.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [matrix_linear_eq_zero_lem_146, mul_zero, sub_zero] at this
    show drop (ν b) (h_step_hyp_53394 b) U' ≤ drop (ν b) (h_step_hyp_53394 b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := mvpolyPolySumDef_62.val_fld_2324.mono mvpolyPolySumDef_62.both artin_galois_eq_lem_3870 h_step_hyp_62476 core_arithmetic_eq_lem_23628
  rw [h1, h2]
  linarith


end Arithmetic2.Parshin.ArtinGaloisNs2
