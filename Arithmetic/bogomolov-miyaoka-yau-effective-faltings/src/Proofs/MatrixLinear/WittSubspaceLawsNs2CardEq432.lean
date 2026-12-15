import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2586

variable {X : Type} {g : ℕ}

theorem card_eq_lem_432 (C : X → CoreArithmeticNs2430 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem matrix_linear_eq_lem_12052 [TopologicalSpace X] {m : ℕ} (R : MatrixLinearNs626 X m) (hm : IsMvpolyPolyProdExistsPred2)
    (hR : R.IsMvpolyPolyAbsNeZeroPred2) (f : X → ℂ) (hf : R.MatrixLinearNs1264 f) (k : ℕ) : R.MatrixLinearNs1264 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem polynomialRingsDef_1224 [TopologicalSpace X] {m : ℕ} (R : MatrixLinearNs626 X m) (hm : IsMvpolyPolyProdExistsPred2)
    (hR : R.IsMvpolyPolyAbsNeZeroPred2) (C : X → CoreArithmeticNs2430 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.MatrixLinearNs1264 fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.MatrixLinearNs220 (contSumDef_12 C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => matrix_linear_eq_lem_12052 R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [contSumDef_12]; rw [card_eq_lem_432]⟩
  rw [← card_eq_lem_432]
  obtain ⟨p, hp, coeff_ne_zero_of_val_lem⟩ := hz x hx
  simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ coeff_ne_zero_of_val_lem)) 2⟩

theorem matrix_linear_prop_lem_488 {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : IsLogNormAbsEventuallyPred σ φ a)
    (hχ : IsLogNormAbsEventuallyPred σ χ b) : IsLogNormAbsEventuallyPred σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, det_eq_lem_132⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have linear_recurrence_eq_lem_486 : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := abs_le.mp linear_recurrence_eq_lem_486
  obtain ⟨linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := abs_le.mp det_eq_lem_132
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem supp_coeff_le_of_mvpoly_poly_lem_22 (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (matrix_det_ne_zero_of_lin_indep_lem_4 M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4)) := by
  have h_lt_hyp_1256 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * matrix_det_ne_zero_of_lin_indep_lem_4) * h_lt_hyp_1256

theorem matrix_linear_le_of_norm_lem (σ : ℂ → X) (C : X → CoreArithmeticNs2430 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (matrix_det_ne_zero_of_lin_indep_lem_4 a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (core_arithmetic_prop_lem_2620 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4) ≤ M)
    (ha : IsLogNormAbsEventuallyPred σ (contSumDef_12 C P W) a) : -((W : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have core_arithmetic_eq_lem_7230 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have h_eq_hyp_1326 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [core_arithmetic_eq_lem_7230, core_arithmetic_prop_lem_2620, hc0, eventually_mem_nhdsWithin] with s hs h_mem_hyp_3698 mvpoly_poly_supp_mem_lem_114 hs0
    have h_ne_zero_hyp_1960 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have mvpoly_poly_ideal_exists_lem_42 : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4)) := by
      simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4)) :=
            Finset.sum_le_sum fun p _ => supp_coeff_le_of_mvpoly_poly_lem_22 _ s h_ne_zero_hyp_1960 p.1.2 W (hP _ p.2) matrix_det_ne_zero_of_lin_indep_lem_4 _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg h_ne_zero_hyp_1960.le _)
    have hpos :
        0 < Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, coeff_ne_zero_of_val_lem⟩ := h_mem_hyp_3698
      simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ coeff_ne_zero_of_val_lem)) 2⟩
    have diff_on_diff_exists_lem_8 := Real.log_le_log hpos mvpoly_poly_ideal_exists_lem_42
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos h_ne_zero_hyp_1960 _).ne', Real.log_rpow h_ne_zero_hyp_1960] at diff_on_diff_exists_lem_8
    have hc := (abs_le.mp mvpoly_poly_supp_mem_lem_114).1
    simp only [contSumDef_12] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * matrix_det_ne_zero_of_lin_indep_lem_4 < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4)) - 1))
  obtain ⟨s, h1, h2⟩ := (h_eq_hyp_1326.and matrix_linear_eq_of_mvpoly_poly_lem_12).exists
  have h3 : 2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4) * ((Real.log K + c0) / (2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4)) - 1) ≤
      2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4) * ((Real.log K + c0) / (2 * (a + W * matrix_det_ne_zero_of_lin_indep_lem_4))) = Real.log K + c0 := by
    have coeff_ne_zero_of_val_lem : a + W * matrix_det_ne_zero_of_lin_indep_lem_4 ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem matrix_linear_eventually_lem_44 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem sum_le_lem_410 [TopologicalSpace X] (hL : CoreArithmeticNs134) (hE : IsMvpolyPolyDegLtPred4) (hX : MatrixLinearNs2712) {n W : ℕ}
    (U : MatrixLinearNs626 X (n + 1)) (C : X → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsMatrixLinearEqPred1430) (hN : CoreArithmeticStruct34 U C G ψ) (hW : IsCoreArithmeticExistsPred496 U C P W)
    (ConvexMeasureGenNs : MatrixLinearNs626 X 1) (h_step_hyp_9172 : ConvexMeasureGenNs.IsMvpolyPolyAbsNeZeroPred2) (hsub : ConvexMeasureGenNs.Ω ⊆ U.Ω)
    (hp : ∀ i, ConvexMeasureGenNs.MatrixLinearNs1264 fun y => U.p y i) :
    0 ≤ ConvexMeasureGenNs.degree_2 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - contSumDef_12 C P W) := by
  obtain ⟨h_step_hyp_40584, hMod, -, h_step_hyp_36928⟩ := (hE.core_arithmetic_prop_of_finrank_compact_lem (n + 1) X U hU.1).2 1 X ConvexMeasureGenNs id h_step_hyp_9172 continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), ConvexMeasureGenNs.MatrixLinearNs1264 fun x => (C x).c j w := fun j w => hMod _ (hN.matrix_linear_prop_of_norm_lem_16 j w)
  have hψ : ConvexMeasureGenNs.ConvexMeasureAlgebraNs ψ := h_step_hyp_36928 ψ hN.core_arithmetic_prop_of_prime_lem_8
  have h_eq_hyp_2344 : CoreArithmeticStruct34 ConvexMeasureGenNs C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (h_step_hyp_40584 σ hσ)⟩
  have h_supp_mem_hyp_54 : ConvexMeasureGenNs.MatrixLinearNs220 (contSumDef_12 C P W) :=
    polynomialRingsDef_1224 ConvexMeasureGenNs hL.matrix_linear_prop_of_norm_lem_16 h_step_hyp_9172 C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : ConvexMeasureGenNs.ConvexMeasureAlgebraNs ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - contSumDef_12 C P W) := by
    unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_supp_mem_hyp_54)
  obtain ⟨k, h_step_hyp_5686, e, σ, r, h_mem_hyp_1056⟩ := hL.coreArithmeticDef_324 X ConvexMeasureGenNs h_step_hyp_9172
  obtain ⟨b, v, hsum, hbv⟩ := hX g X ConvexMeasureGenNs C G ψ k h_step_hyp_5686 e σ r h_step_hyp_9172 h_mem_hyp_1056 h_eq_hyp_2344
  obtain ⟨-, -, -, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, -, -⟩ := hL.val_fld_3106 X ConvexMeasureGenNs k h_step_hyp_5686 e σ r h_step_hyp_9172 h_mem_hyp_1056
  choose a ha using fun i => matrix_linear_eq_lem_662 (contSumDef_12 C P W) i (Submodule.subset_span h_supp_mem_hyp_54)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have IsSumExistsPred28 : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := h_mem_hyp_1056.2.2.1 i
    refine matrix_linear_le_of_norm_lem (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [matrix_linear_eventually_lem_44 he h_mem_hyp_1056.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.matrix_linear_prop_of_norm_lem_16 1 X ConvexMeasureGenNs h_step_hyp_9172).2.2.2.2.2.2.2.2 _ hβ).1
  have IsPolyCoeffNatDegLePred6 := matrix_linear_eq_lem_8308 _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => matrix_linear_prop_lem_488 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X ConvexMeasureGenNs h_step_hyp_9172).1 _ _ IsPolyCoeffNatDegLePred6]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => IsSumExistsPred28 i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h_prod_eq_hyp_8 : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum h_prod_ne_zero_hyp_6
  rw [e1, h_prod_eq_hyp_8]
  rw [e2] at h1
  nlinarith

theorem sum_le_lem_1038 [TopologicalSpace X] (hL : CoreArithmeticNs134) (hE : IsMvpolyPolyDegLtPred4) (hX : MatrixLinearNs2712) {n W : ℕ}
    (U : MatrixLinearNs626 X (n + 1)) (C : X → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsMatrixLinearEqPred1430) (hN : CoreArithmeticStruct34 U C G ψ) (hW : IsCoreArithmeticExistsPred496 U C P W)
    (V : MatrixLinearNs626 X (n + 1)) (J : X → ℂ) (hV : U.IsCoeffEqZeroPred6 V J) :
    0 ≤ V.IsAbsEventuallyPred14 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - contSumDef_12 C P W) := by
  unfold MatrixLinearNs626.IsAbsEventuallyPred14
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in polynomial_rings_exists_of_prime_lem n,
      (V.poly_eq_lem_2 L).degree_2 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - contSumDef_12 C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, h_step_hyp_61992, -⟩, h_step_hyp_50906, -⟩ := hV
  have h_step_hyp_45128 := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, h_ne_zero_hyp_1758, h_le_hyp_1048, -, -, h_log_supp_eq_hyp, -⟩ := (hb'.and h_step_hyp_45128).exists
  rw [← h_ne_zero_hyp_1758]
  have h_step_hyp_16730 : ∀ i, U.MatrixLinearNs1264 fun x => U.p x i := fun i => by
    simpa using (hL.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine sum_le_lem_410 hL hE hX U C G ψ P hU hN hW (V.poly_eq_lem_2 L) h_le_hyp_1048 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [h_step_hyp_61992] at hx'
    exact hx'.1
  · intro i
    exact h_log_supp_eq_hyp _ (h_step_hyp_50906 _ (h_step_hyp_16730 i))

theorem core_arithmetic_prop_of_prime_lem_8 [TopologicalSpace X] (hL : CoreArithmeticNs134) {n W : ℕ}
    (U : MatrixLinearNs626 X (n + 1)) (C : X → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsMatrixLinearEqPred1430) (hN : CoreArithmeticStruct34 U C G ψ) (hW : IsCoreArithmeticExistsPred496 U C P W) :
    U.ConvexMeasureAlgebraNs ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - contSumDef_12 C P W) := by
  have h_supp_mem_hyp_54 := polynomialRingsDef_1224 U hL.matrix_linear_prop_of_norm_lem_16 hU.1 C P W hN.matrix_linear_prop_of_norm_lem_16 hW.2.2
  have hψ := hN.core_arithmetic_prop_of_prime_lem_8
  unfold MatrixLinearNs626.ConvexMeasureAlgebraNs at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span h_supp_mem_hyp_54)

end MatrixLinearNs2586

theorem MatrixLinearNs2586 : IsLinearRecurrenceEqPred150 := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (MatrixLinearNs2586.core_arithmetic_prop_of_prime_lem_8 hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => MatrixLinearNs2586.sum_le_lem_1038 hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
