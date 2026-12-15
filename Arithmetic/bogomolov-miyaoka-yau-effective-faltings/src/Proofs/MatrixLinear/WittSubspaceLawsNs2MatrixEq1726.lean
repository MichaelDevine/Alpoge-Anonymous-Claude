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

theorem matrix_eq_lem_1726 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosSemidef) :
    ∃ B : Matrix (Fin g) (Fin g) ℂ, H = B.conjTranspose * B := by
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, h_step_hyp_30444⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hH.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hH.nonneg)
  refine ⟨X, ?_⟩
  rw [← h_step_hyp_30444, ← Matrix.star_eq_conjTranspose, hX.star_eq]

theorem matrix_linear_eq_lem_644 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.mass_2 f = U.mass_2 f' := by
  unfold MatrixLinearNs626.mass_2
  congr 1
  ext ξ
  exact tsum_congr fun x => h x.1 x.2.1

theorem matrix_linear_eq_zero_lem_1534 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {f : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = 0) : U.mass_2 f = 0 := by
  rw [matrix_linear_eq_lem_644 U (f' := fun _ => 0) h]
  simp [MatrixLinearNs626.mass_2]

theorem sum_eq_lem_1028 {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : MatrixLinearNs626 Y 1)
    (h : Fin g → Y → ℂ) (hh : ∀ i, F.ComplexAnalyticNs154 (h i)) (c : Fin g → ℂ) :
    F.ComplexAnalyticNs154 fun y => ∑ i, c i * h i y := by
  intro O σ hσ
  have e : ((fun y => ∑ i, c i * h i y) ∘ σ) = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  have hs := DifferentiableOn.sum (u := Finset.univ) fun i _ => (hh i O σ hσ).const_mul (c i)
  convert hs using 1
  ext ξ
  simp

theorem matrix_det_ne_zero_of_sum_lem_4 {Y : Type} {g : ℕ} (Ω : Set Y) (h : Fin g → Y → ℂ)
    (hind : ∀ c : Fin g → ℂ, (∀ y ∈ Ω, ∑ i, c i * h i y = 0) → c = 0) :
    ∃ y : Fin g → Y, (∀ j, y j ∈ Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0 := by
  classical
  let v : Ω → (Fin g → ℂ) := fun y i => h i y.1
  have h_mem_hyp_2074 : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hfp⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem) inferInstance
    apply core_arithmetic_eq_zero_lem_46
    have hc := hind (fun i => f (fun j => if i = j then 1 else 0)) (by
      intro y hy
      have h1 : f (v ⟨y, hy⟩) = 0 := by
        have hm : f (v ⟨y, hy⟩) ∈ Submodule.map f (Submodule.span ℂ (Set.range v)) :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
        rw [hfp] at hm
        exact (Submodule.mem_bot ℂ).1 hm
      rw [LinearMap.pi_apply_eq_sum_univ f] at h1
      refine Eq.trans ?_ h1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun hc i]; simp
  obtain ⟨κ, a, -, h_eq_hyp_4730, hli⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hli (by rw [h_eq_hyp_4730, h_mem_hyp_2074])
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨fun j => (a (e.symm j)).1, fun j => (a (e.symm j)).2, ?_⟩
  have h_lin_indep_hyp_158 : LinearIndependent ℂ (Matrix.of fun i j => h i (a (e.symm j)).1).col :=
    hli.comp e.symm e.symm.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit] at h_lin_indep_hyp_158
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h_lin_indep_hyp_158).ne_zero

open Matrix in
theorem matrix_det_norm_exists_lem {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : MatrixLinearNs626 Y 1)
    (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) (hF : IsNormSumMatrixExistsPred F h H) :
    ∃ (h' : Fin g → Y → ℂ) (B N : Matrix (Fin g) (Fin g) ℂ), IsNormSumMatrixExistsPred F h' 1 ∧
      (∀ j y, h j y = ∑ i, B i j * h' i y) ∧ (∀ i y, h' i y = ∑ j, N j i * h j y) ∧
      ‖N.det‖ ^ 2 * H.det.re = 1 := by
  classical
  obtain ⟨B, h_le_hyp_3870⟩ := matrix_eq_lem_1726 H hF.1.posSemidef
  have h_det_hyp_66 : H.det = star B.det * B.det := by
    rw [h_le_hyp_3870, Matrix.det_mul, Matrix.det_conjTranspose]
  have h_le_hyp_12138 : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).1 hF.1.isUnit).ne_zero
  have hd : B.det ≠ 0 := fun h0 => h_le_hyp_12138 (by rw [h_det_hyp_66, h0, mul_zero])
  have h_ne_zero_hyp_2002 : IsUnit B.det := isUnit_iff_ne_zero.2 hd
  have hNB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B h_ne_zero_hyp_2002
  have hBN : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B h_ne_zero_hyp_2002
  have h_step_hyp_57016 : ∀ (c : Fin g → ℂ) y,
      ∑ i, c i * (∑ j, B⁻¹ j i * h j y) = ∑ j, (B⁻¹ *ᵥ c) j * h j y := by
    intro c y
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun i y => ∑ j, B⁻¹ j i * h j y, B, B⁻¹,
    ⟨Matrix.PosDef.one, fun i => sum_eq_lem_1028 F h hF.2.1 _, ?_, ?_⟩, ?_, fun i y => rfl, ?_⟩
  · intro f hf
    obtain ⟨c, hc⟩ := hF.2.2.1 f hf
    refine ⟨B *ᵥ c, fun y hy => ?_⟩
    rw [hc y hy, h_step_hyp_57016, Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
  · intro c
    have e : (fun y => ‖∑ i, c i * ∑ j, B⁻¹ j i * h j y‖ₑ ^ 2) =
        fun y => ‖∑ j, (B⁻¹ *ᵥ c) j * h j y‖ₑ ^ 2 := by
      funext y
      rw [h_step_hyp_57016]
    have hq : star (B⁻¹ *ᵥ c) ⬝ᵥ H *ᵥ (B⁻¹ *ᵥ c) =
        star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ c := by
        rw [h_le_hyp_3870, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBN, Matrix.mul_one,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.mulVec_mulVec, hBN,
          Matrix.one_mulVec]
    rw [e, hF.2.2.2 (B⁻¹ *ᵥ c), hq]
  · intro j y
    calc h j y = ∑ k, (B⁻¹ * B) k j * h k y := by rw [hNB]; simp [Matrix.one_apply]
      _ = ∑ i, B i j * ∑ k, B⁻¹ k i * h k y := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', h_det_hyp_66, Complex.star_def, Complex.conj_mul',
      norm_inv]
    have hn : ‖B.det‖ ≠ 0 := norm_ne_zero_iff.2 hd
    norm_cast
    field_simp

def matrixDetDef_50 {g : ℕ} (f : Fin g → Fin g) : ℂ :=
  ((1 : Matrix (Fin g) (Fin g) ℂ).submatrix f id).det

theorem det_eq_of_matrix_lem_246 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (f : Fin g → Fin g) :
    (A.submatrix f id).det = matrixDetDef_50 f * A.det := by
  rw [matrixDetDef_50, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem norm_eq_of_sum_lem_6 (g : ℕ) :
    ∑ f : Fin g → Fin g, ‖matrixDetDef_50 f‖ ^ 2 = (g.factorial : ℝ) := by
  classical
  have hz : ∀ f ∈ (Finset.univ : Finset (Fin g → Fin g)),
      f ∉ Finset.univ.image (fun σ : Equiv.Perm (Fin g) => (σ : Fin g → Fin g)) →
        ‖matrixDetDef_50 f‖ ^ 2 = 0 := by
    intro f _ hf
    have hni : ¬ Function.Injective f := by
      intro hinj
      exact hf (Finset.mem_image.2
        ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, rfl⟩)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩ := hni
    have h0 : matrixDetDef_50 f = 0 :=
      Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by
        show (fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f i) (id k)) =
          fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f j) (id k)
        rw [hij])
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,
    Finset.sum_image (fun σ _ τ _ h => DFunLike.coe_injective h)]
  have h1 : ∀ σ : Equiv.Perm (Fin g), ‖matrixDetDef_50 (σ : Fin g → Fin g)‖ ^ 2 = 1 := by
    intro σ
    rw [matrixDetDef_50, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp [h1, Fintype.card_perm]

def matrixLinearDef_82 (l g : ℕ) : (Fin (l * g) → Fin g) ≃ (Fin l → Fin g → Fin g) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

theorem matrix_linear_eq_lem_10020 {l g : ℕ} (I : Fin (l * g) → Fin g) (m : Fin l) (k : Fin g) :
    matrixLinearDef_82 l g I m k = I (finProdFinEquiv (m, k)) := rfl

theorem sum_prod_eq_lem_30 {l g : ℕ} (φ : (Fin g → Fin g) → ℝ) :
    ∑ I : Fin (l * g) → Fin g, ∏ m, φ (matrixLinearDef_82 l g I m) = (∑ f, φ f) ^ l := by
  classical
  rw [Equiv.sum_comp (matrixLinearDef_82 l g) (fun J => ∏ m, φ (J m)),
    ← Fintype.prod_sum (fun (_ : Fin l) f => φ f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem matrix_det_eq_of_sum_lem_24 {Y : Type} {l g : ℕ} (h' : Fin g → Y → ℂ) (y : Fin g → Y)
    (I : Fin (l * g) → Fin g) :
    ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
    ∏ m, ((Matrix.of fun i j => h' i (y j)).submatrix (matrixLinearDef_82 l g I m) id).det := by
  classical
  have e1 : ∀ σ : Fin l → Equiv.Perm (Fin g),
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
        ∏ m, ∏ k, h' (matrixLinearDef_82 l g I m k) (y (σ m k)) := by
    intro σ
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl
  simp_rw [e1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ k, h' (matrixLinearDef_82 l g I m k) (y (τ k)))]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem matrix_linear_eq_lem_8106 : IsLinearRecurrenceEqPred128 := by
  intro _ hT g l Y _ F h H hF hB
  classical
  obtain ⟨h', B, N, hB', h_eq_hyp_6446, hh', diff_det_eq_of_matrix_lem_6⟩ := matrix_det_norm_exists_lem F h H hB
  have hT' := hT g (l * g) Y F h' hF hB'
  refine ⟨matrix_det_ne_zero_of_sum_lem_4 F.Ω h ?_, ?_, ?_⟩
  · intro c hc
    by_contra coeff_ne_zero_of_val_lem
    have hm := hB.2.2.2 c
    rw [matrix_linear_eq_zero_lem_1534 F (fun y hy => by simp [hc y hy])] at hm
    have hpos := hB.1.re_dotProduct_pos coeff_ne_zero_of_val_lem
    have hle := ENNReal.ofReal_eq_zero.1 hm.symm
    simp only [RCLike.re_to_complex] at hpos
    linarith
  · have e : (fun y : Fin (l * g) → Y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) =
        fun y => ‖∑ I : Fin (l * g) → Fin g,
          (∏ j, B (I j) (finProdFinEquiv.symm j).2) * ∏ j, h' (I j) (y j)‖ₑ ^ 2 := by
      funext y
      simp_rw [h_eq_hyp_6446]
      rw [Fintype.prod_sum]
      simp_rw [Finset.prod_mul_distrib]
    rw [e, hT'.1]
    exact ENNReal.ofReal_lt_top
  · intro G hG h_measurable_hyp_90
    obtain ⟨d, hd⟩ := hT'.2 G hG h_measurable_hyp_90
    have h_sum_hyp_258 : (power_2 F (l * g)).mass_2 (fun y => ‖G y‖ₑ ^ 2) = ENNReal.ofReal (matrixNormSumDef d) := by
      rw [← hT'.1 d]
      exact matrix_linear_eq_lem_644 _ fun y hy => by rw [hd y hy]
    set h_step_hyp_62758 : ℂ := ∑ I, d I * ∏ m, matrixDetDef_50 (matrixLinearDef_82 l g I m) with h_ne_zero_hyp_416
    refine ⟨h_step_hyp_62758 * N.det ^ l, fun y hy => ?_, ?_⟩
    · have hA : (Matrix.of fun i j => h' i (y j)).det =
          N.det * (Matrix.of fun i j => h i (y j)).det := by
        rw [← Matrix.det_transpose N, ← Matrix.det_mul]
        congr 1
        ext i j
        simp [Matrix.mul_apply, hh']
      calc det_sum_eq_of_matrix_lem G y = ∑ σ : Fin l → Equiv.Perm (Fin g),
            ∑ I, d I * ((∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) := by
            unfold det_sum_eq_of_matrix_lem
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hd (fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
              (fun j => hy _), Finset.mul_sum]
            exact Finset.sum_congr rfl fun I _ => by ring
        _ = ∑ I, d I * ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
        _ = ∑ I, d I * ((∏ m, matrixDetDef_50 (matrixLinearDef_82 l g I m)) *
            (Matrix.of fun i j => h' i (y j)).det ^ l) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [matrix_det_eq_of_sum_lem_24]
            simp_rw [det_eq_of_matrix_lem_246]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = h_step_hyp_62758 * N.det ^ l * (Matrix.of fun i j => h i (y j)).det ^ l := by
            rw [hA, mul_pow, h_ne_zero_hyp_416, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun I _ => by ring
    · have hnorm : ‖h_step_hyp_62758 * N.det ^ l‖ ^ 2 * H.det.re ^ l = ‖h_step_hyp_62758‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        have e : (‖h_step_hyp_62758‖ * ‖N.det‖ ^ l) ^ 2 * H.det.re ^ l =
            ‖h_step_hyp_62758‖ ^ 2 * (‖N.det‖ ^ 2 * H.det.re) ^ l := by ring
        rw [e, diff_det_eq_of_matrix_lem_6, one_pow, mul_one]
      have h1 : ‖h_step_hyp_62758‖ ≤ ∑ I, ‖d I‖ * ‖∏ m, matrixDetDef_50 (matrixLinearDef_82 l g I m)‖ := by
        rw [h_ne_zero_hyp_416]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun I => ‖d I‖)
        (fun I => ‖∏ m, matrixDetDef_50 (matrixLinearDef_82 l g I m)‖)
      have h3 : ∑ I : Fin (l * g) → Fin g, ‖∏ m, matrixDetDef_50 (matrixLinearDef_82 l g I m)‖ ^ 2 =
          (g.factorial : ℝ) ^ l := by
        simp_rw [norm_prod, ← Finset.prod_pow]
        rw [sum_prod_eq_lem_30 (fun f => ‖matrixDetDef_50 f‖ ^ 2), norm_eq_of_sum_lem_6]
      have hcs : ‖h_step_hyp_62758‖ ^ 2 ≤ (g.factorial : ℝ) ^ l * matrixNormSumDef d := by
        calc ‖h_step_hyp_62758‖ ^ 2 ≤ (∑ I, ‖d I‖ * ‖∏ m, matrixDetDef_50 (matrixLinearDef_82 l g I m)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ _ := h2
          _ = (g.factorial : ℝ) ^ l * matrixNormSumDef d := by rw [h3, mul_comm]; rfl
      rw [hnorm, h_sum_hyp_258]
      calc ENNReal.ofReal (‖h_step_hyp_62758‖ ^ 2) ≤ ENNReal.ofReal ((g.factorial : ℝ) ^ l * matrixNormSumDef d) :=
            ENNReal.ofReal_le_ofReal hcs
        _ = (g.factorial : ℝ≥0∞) ^ l * ENNReal.ofReal (matrixNormSumDef d) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_natCast]

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
