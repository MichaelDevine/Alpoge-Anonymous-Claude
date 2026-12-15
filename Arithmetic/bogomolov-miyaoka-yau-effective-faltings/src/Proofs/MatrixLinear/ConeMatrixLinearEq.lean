import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem matrix_linear_eq_lem_8074 (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem exp_norm_le_of_cont_lem {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (h_step_hyp_146 : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (h_step_hyp_146 hx) h2 h

private theorem norm_le_lem_266 {c ζ : Space2 n} {r : ℝ} (h : ζ ∈ ball c r) :
    matrixNormSumDef ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc matrixNormSumDef ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem core_arithmetic_mem_lem_390 {U : MatrixLinearNs626 X n} {T : ArtinGaloisNs88 X n} (hT : T.ConvexMeasureNs1992 U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem matrix_linear_le_lem_1836 {S G2 CoreArithmeticNs820 h_step_hyp_50336 B K : ℝ} (hS : 0 ≤ S) (matrix_eq_zero_lem_168 : 0 < CoreArithmeticNs820) (hB : 0 ≤ B)
    (finrank_le_lem_260 : G2 * CoreArithmeticNs820 ≤ B * h_step_hyp_50336) (hj : S * h_step_hyp_50336 ≤ K * CoreArithmeticNs820) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ matrix_eq_zero_lem_168
  calc S * G2 * CoreArithmeticNs820 = S * (G2 * CoreArithmeticNs820) := by ring
    _ ≤ S * (B * h_step_hyp_50336) := mul_le_mul_of_nonneg_left finrank_le_lem_260 hS
    _ = B * (S * h_step_hyp_50336) := by ring
    _ ≤ B * (K * CoreArithmeticNs820) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * CoreArithmeticNs820 := by ring

private theorem exp_norm_le_of_log_lem_4 {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have deriv_coeff_nat_deg_le_lem_6 : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem exp_norm_le_of_cont_abs_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hV : U.IsCoeffEqZeroPred6 V J) (h_step_hyp_34084 : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (h_le_hyp_13138 : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.mass_2 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.mass_2 (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U V J hU hV
  obtain ⟨-, -, -, h_sum_hyp_258, -⟩ := hcov X id 1 (matrix_linear_eq_lem_8074 U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have sumDef_264 : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext sumDef_264
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.mass_2 h = U.mass_2 (fun z => ‖J z‖ₑ ^ 2 * h z) := h_sum_hyp_258 h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (Space2 n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_step_hyp_34084
  unfold MatrixLinearNs626.mass_2
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [h_le_hyp_13138 x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem exp_sqrt_norm_le_lem {V : MatrixLinearNs626 X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, cont_measurable_norm_eq_lem s x ≤ A * Real.exp (k * φ x))
    (h_norm_mem_hyp_2 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + matrixNormSumDef (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.mass_2 (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.mass_2 (fun x => ‖F x‖ₑ ^ 2 * V.convexMeasureDef_24 s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have matrix_linear_exists_lem_288 : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.convexMeasureDef_24 s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + matrixNormSumDef (V.p x) := by unfold matrixNormSumDef; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have mvpoly_poly_log_height_exists_lem_14 : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + matrixNormSumDef (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_norm_mem_hyp_2 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with h_step_hyp_43226
    have hS : 0 ≤ S := by positivity
    by_cases witt_subspace_eq_zero_lem_174 : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [witt_subspace_eq_zero_lem_174, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) witt_subspace_eq_zero_lem_174
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply witt_subspace_eq_zero_lem_174
        have : S * (1 + matrixNormSumDef (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using mvpoly_poly_log_height_exists_lem_14
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply witt_subspace_eq_zero_lem_174; rw [h]; simp
    unfold MatrixLinearNs626.convexMeasureDef_24
    set q := cont_measurable_norm_eq_lem s x with h_step_hyp_4582
    have polynomial_rings_eq_lem_1442 : 0 ≤ q := by simp only [q, cont_measurable_norm_eq_lem, matrixNormSumDef]; positivity
    rcases polynomial_rings_eq_lem_1442.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have matrix_linear_eq_lem_5150 : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow polynomial_rings_eq_lem_1442 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg polynomial_rings_eq_lem_1442, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have h_exp_hyp_148 : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + matrixNormSumDef (V.p x)) ^ (n + 1))⁻¹ := by
      have h_lt_hyp_628 : 0 < (1 + matrixNormSumDef (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_lt_hyp_628, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + matrixNormSumDef (V.p x)) ^ (n + 1)
            = S * (1 + matrixNormSumDef (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right mvpoly_poly_log_height_exists_lem_14 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + matrixNormSumDef (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold MatrixLinearNs626.mass_2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => matrix_linear_exists_lem_288 x x.2.1

private theorem exp_norm_exists_of_cont_lem (bound : IsContExpNormExistsPred2) {U : MatrixLinearNs626 X n} {T : ArtinGaloisNs88 X n} {φ : X → ℝ}
    (hU : U.IsMatrixLinearEqPred1430) (hT : T.ConvexMeasureNs1992 U) (hφ : ContinuousOn φ U.Ω) (hP : T.IdealSuppSchemeStruct φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.ComplexAnalyticNs154 g →
      U.mass_2 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, val_fld_5594, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg h_sum_hyp_258 x hx hb hι
  have h_step_hyp_37474 : witt_subspace_eq_of_mvpoly_poly_lem (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [witt_subspace_eq_of_mvpoly_poly_lem, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : witt_subspace_eq_of_mvpoly_poly_lem (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [h_step_hyp_37474]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have h_coeff_eq_hyp_48 := hT.2.2
  have h_exists_hyp_148 : (T.V.pull id).IsDiffOnDiffMemPred (witt_subspace_eq_of_mvpoly_poly_lem (T.V.p x) (fun _ => T.r) ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2) T.ι := by
    refine ⟨?_, h_coeff_eq_hyp_48.2.1.mono inter_subset_right, fun ξ hξ => h_coeff_eq_hyp_48.2.2 ξ hξ.2⟩
    rw [h_step_hyp_37474]
    exact isOpen_ball.inter h_coeff_eq_hyp_48.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (matrix_linear_eq_lem_8074 U) hg h_sum_hyp_258 (fun _ => hr)
    (core_arithmetic_mem_lem_390 hT hx hb) matrix_linear_eq_of_mvpoly_poly_lem_444 h_exists_hyp_148 (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem matrix_linear_prop_of_cont_lem_12 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) (point : IsNormExistsPred66) (common : IsAbsExistsPred272)
    (bound : IsContExpNormExistsPred2) {d N c : ℕ} {U : MatrixLinearNs626 X n} {y : X → Space2 d} {κ : X → ℝ} {T : Fin N → ArtinGaloisNs88 X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.IsMatrixLinearEqPred1430) (hA : IsAbsExistsPred288 U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).IdealSuppSchemeStruct (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.ComplexAnalyticNs154 f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        cont_measurable_norm_eq_lem s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).ConvexMeasureNs1992 U := hA.covers.1
  have h_eq_hyp_8672 : ∀ γ, U.IsCoeffEqZeroPred6 (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, h_step_hyp_61992, -⟩ := (h_eq_hyp_8672 γ).2.2.1
    rw [h_step_hyp_61992] at hx
    exact hx.1
  obtain ⟨h_step_hyp_34084, -, h_cont_eq_hyp⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU h_eq_hyp_8672
  have h_subset_hyp_144 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_cont_eq_hyp X id 1 (matrix_linear_eq_lem_8074 U)
  obtain ⟨h_step_hyp_40294, h_step_hyp_27528⟩ := point n
  choose LinearRecurrenceNs138 hCs using fun i => (hs i).2.2
  choose LinearRecurrenceNatNs8 h_mvpoly_poly_ne_zero_hyp_6 using hA.combinatoricsGraphDef_72
  choose CoreArithmeticNs812 h_card_hyp_78 using fun γ => hA.schemesCurvesDef_338 γ
  choose CoreArithmeticNs3204 h_mem_hyp_1386 using hA.jacobian
  choose h_step_hyp_3722 h_step_hyp_6940 h_step_hyp_2188 using fun γ => exp_norm_exists_of_cont_lem bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |LinearRecurrenceNs138 i| with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |h_step_hyp_40294| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |LinearRecurrenceNatNs8 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with h_step_hyp_24670
  have h_step_hyp_8892 : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', h_step_hyp_3722 γ' * M₀ * |CoreArithmeticNs3204 γ γ'| with h_step_hyp_8568
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (h_step_hyp_6940 γ') h_step_hyp_8892) (abs_nonneg _)
  set H : ℝ := ∑ γ, |CoreArithmeticNs812 γ| with h_step_hyp_47006
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with h_step_hyp_26958
  refine ⟨K * D, fun x₀ hx₀ core_arithmetic_eq_lem_7230 => ?_⟩
  have polynomial_rings_eq_lem_1442 : 0 ≤ cont_measurable_norm_eq_lem s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases polynomial_rings_eq_lem_1442.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, h_step_hyp_46100, h_inj_hyp_350⟩ := hA.covers.2 x₀ hx₀ core_arithmetic_eq_lem_7230
  have h_mem_hyp_1546 : x₀ ∈ (T γ).V.Ω := core_arithmetic_eq_lem_7230 γ
  have h_eq_hyp_6352 : (T γ).V.IsMvpolyPolyAbsNeZeroPred2 := (h_eq_hyp_8672 γ).1
  obtain ⟨-, -, -, hcov⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U (T γ).V (T γ).J hU (h_eq_hyp_8672 γ)
  obtain ⟨-, h_step_hyp_57534, -, -, h_step_hyp_49260⟩ := hcov X id 1 (matrix_linear_eq_lem_8074 U)
  have h_step_hyp_2686 : ∀ f, U.ComplexAnalyticNs154 f → (T γ).V.ComplexAnalyticNs154 f := fun f hf => h_step_hyp_57534 f hf
  obtain ⟨F, hF, val_fld_1424, -, h_step_hyp_54598⟩ := h_step_hyp_27528 X (T γ).V (Fin r) s (k : ℝ)⁻¹ h_eq_hyp_6352
    (fun i => h_step_hyp_2686 _ (hs i).1) (by positivity) x₀ h_mem_hyp_1546 hq
  set t : ℝ := cont_measurable_norm_eq_lem s x₀ ^ (k : ℝ)⁻¹ with h_step_hyp_45322
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with h_step_hyp_17858
  have h_le_hyp_2960 : (T γ).V.ComplexAnalyticNs154 (σ γ) := h_step_hyp_2686 _ (hA.artin_galois_prop_lem_1672 γ)
  have h_eq_hyp_4644 : (T γ).V.ComplexAnalyticNs154 G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((h_le_hyp_2960 O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have h_card_supp_le_hyp : ∀ x ∈ (T γ).V.Ω, cont_measurable_norm_eq_lem s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [h_step_hyp_60346, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + matrixNormSumDef ((T γ).V.p x)) ≤ |LinearRecurrenceNatNs8 γ| * Real.exp (c * U.α x) :=
    fun x hx => (h_mvpoly_poly_ne_zero_hyp_6 γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have h_norm_eq_hyp_8 : (T γ).V.mass_2 (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have h_ne_zero_hyp_1938 : 0 < A := lt_of_le_of_ne h_ne_zero_hyp_1368 fun h0 => by
      have := h_card_supp_le_hyp x₀ h_mem_hyp_1546
      rw [← h0, zero_mul] at this
      linarith
    refine (exp_sqrt_norm_le_lem s (σ γ) F (Λ) _ U.α hk h_ne_zero_hyp_1938 (abs_nonneg _) ht (fun x => rfl) h_card_supp_le_hyp hpV).trans ?_
    refine (mul_le_mul' le_rfl h_step_hyp_54598).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_step_hyp_41780 : 1 + matrixNormSumDef ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := norm_le_lem_266 h_step_hyp_46100
      linarith
    have polynomial_rings_le_lem_1402 : t * cont_measurable_norm_eq_lem s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [h_step_hyp_45322, Real.rpow_neg polynomial_rings_eq_lem_1442, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |LinearRecurrenceNatNs8 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (h_step_hyp_40294 * (1 + matrixNormSumDef ((T γ).V.p x₀)) ^ n * cont_measurable_norm_eq_lem s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * cont_measurable_norm_eq_lem s x₀ ^ (-(k : ℝ)⁻¹)) * (h_step_hyp_40294 * (1 + matrixNormSumDef ((T γ).V.p x₀)) ^ n * |LinearRecurrenceNatNs8 γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|h_step_hyp_40294| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |LinearRecurrenceNatNs8 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [polynomial_rings_le_lem_1402, one_mul, one_mul]
          have core_arithmetic_le_lem_1142 : 0 ≤ matrixNormSumDef ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : h_step_hyp_40294 * (1 + matrixNormSumDef ((T γ).V.p x₀)) ^ n ≤ |h_step_hyp_40294| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) h_step_hyp_41780 n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |LinearRecurrenceNatNs8 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, h_step_hyp_24670]
          exact Finset.single_le_sum (f := fun γ => |h_step_hyp_40294| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |LinearRecurrenceNatNs8 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have h_cont_hyp_216 : ContinuousOn G (T γ).V.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X (T γ).V h_eq_hyp_6352).2.2.2.2.2.1 G h_eq_hyp_4644
  have h_cont_hyp_268 : ContinuousOn (σ γ) (T γ).V.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X (T γ).V h_eq_hyp_6352).2.2.2.2.2.1 _ h_le_hyp_2960
  have h_mem_hyp_394 : G ∈ (T γ).V.matrix_linear_eventually_lem_2 (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨h_eq_hyp_4644, fun x hx => by simp [h_step_hyp_17858, hF.2.1 x hx], lt_of_le_of_lt h_norm_eq_hyp_8 ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := h_step_hyp_49260 _ hc₁
  obtain ⟨g, hg, h_le_hyp_13138⟩ := hadj G h_mem_hyp_394
  have h_step_hyp_59202 : U.mass_2 (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (exp_norm_le_of_cont_abs_lem witt_subspace_eq_of_mvpoly_poly_lem_350 hU (h_eq_hyp_8672 γ) ?_ h_cont_hyp_216 (hc₁.mono (hVU γ)) h_le_hyp_13138) h_norm_eq_hyp_8
    refine measure_mono_null (image_mono ?_) h_step_hyp_34084
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with h_step_hyp_15288
  have h_eq_hyp_2432 : (T γ).V.ComplexAnalyticNs154 f₁ := fun O τ hτ => ((h_le_hyp_2960 O τ hτ).pow _).mul (h_eq_hyp_4644 O τ hτ)
  have h_cont_hyp_204 : ContinuousOn f₁ (T γ).V.Ω := (h_cont_hyp_268.pow c).mul h_cont_hyp_216
  have h_step_hyp_2104 : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, h_le_hyp_11164⟩
    obtain ⟨γ', hxb, h_eq_hyp_4654⟩ := hA.covers.2 x hxU h_le_hyp_11164
    have finrank_le_lem_260 := h_step_hyp_2188 γ' g (Real.toNNReal M₀) hg.1 h_step_hyp_59202 x (h_le_hyp_11164 γ') hxb h_eq_hyp_4654
    rw [Real.coe_toNNReal _ h_step_hyp_8892] at finrank_le_lem_260
    have hj := h_mem_hyp_1386 γ γ' _ (core_arithmetic_mem_lem_390 (hon γ') (h_le_hyp_11164 γ') hxb) x (h_le_hyp_11164 γ) h_eq_hyp_4654.symm
    have matrix_eq_zero_lem_168 : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (h_eq_hyp_8672 γ).2.2.2.2.2.1 x (h_le_hyp_11164 γ)
      positivity
    have hgx : g x = G x * (T γ).J x := h_le_hyp_13138 x (h_le_hyp_11164 γ)
    have key := matrix_linear_le_lem_1836 (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) matrix_eq_zero_lem_168
      (mul_nonneg (mul_nonneg (h_step_hyp_6940 γ') h_step_hyp_8892) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at finrank_le_lem_260; exact finrank_le_lem_260) hj
    have h_norm_hyp_20 : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [h_step_hyp_15288, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have h_abs_hyp_36 : h_step_hyp_3722 γ' * M₀ * |CoreArithmeticNs3204 γ γ'| ≤ D := by
      rw [h_step_hyp_8568]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', h_step_hyp_3722 γ' * M₀ * |CoreArithmeticNs3204 γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (h_step_hyp_6940 γ') h_step_hyp_8892) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => h_step_hyp_3722 γ' * M₀ * |CoreArithmeticNs3204 γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (h_step_hyp_6940 γ') h_step_hyp_8892) (abs_nonneg _)) (Finset.mem_univ γ')
    have matrix_linear_eq_lem_5150 : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h_norm_hyp_20]
    refine key.trans ?_
    calc h_step_hyp_3722 γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (CoreArithmeticNs3204 γ γ' * Real.exp (c * U.α x))
        = (h_step_hyp_3722 γ' * M₀ * CoreArithmeticNs3204 γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [matrix_linear_eq_lem_5150]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h_abs_hyp_36) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (h_step_hyp_6940 γ') h_step_hyp_8892)

  have h_eq_hyp_9712 := exp_norm_le_of_cont_lem h_cont_hyp_204 (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans h_subset_hyp_144) h_step_hyp_2104
  have h_mem_hyp_1958 : f₁ ∈ (T γ).V.core_arithmetic_eq_lem_244 (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨h_eq_hyp_2432, fun x hx => by simp [h_step_hyp_15288, h_step_hyp_17858, hF.2.1 x hx], D, h_eq_hyp_9712⟩
  obtain ⟨-, hbdd, -, -⟩ := h_step_hyp_49260 _ hc₂
  obtain ⟨fU, hfU, h_step_hyp_55186⟩ := hbdd f₁ h_mem_hyp_1958
  have h_cont_hyp_20 : ContinuousOn fU U.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have h_eq_hyp_3942 := exp_norm_le_of_cont_lem h_cont_hyp_20 hc₂ (fun x hx => hx.1) h_subset_hyp_144 fun x hx => by
    rw [h_step_hyp_55186 (hx.2 γ)]
    exact h_step_hyp_2104 x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_eq_hyp_3942 x hx) hK
  · have h_eq_hyp_4892 := core_arithmetic_mem_lem_390 (hon γ) h_mem_hyp_1546 h_step_hyp_46100
    obtain ⟨h_le_hyp_11494, hH⟩ := h_card_hyp_78 γ _ h_eq_hyp_4892
    simp only [Function.comp_apply, h_inj_hyp_350] at h_le_hyp_11494 hH
    have h_le_hyp_196 : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |CoreArithmeticNs812 γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have zmodDef_48 : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [h_step_hyp_55186 h_mem_hyp_1546, h_step_hyp_15288, h_step_hyp_17858]
      simp only [val_fld_1424, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, zmodDef_48]
    exact exp_norm_le_of_log_lem_4 h_le_hyp_11494 h_le_hyp_196 ht

theorem matrix_linear_eq_lem_11666 : IsCoreArithmeticEqPred1698 := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := h.witt_subspace_eq_of_mvpoly_poly_lem_350
  have mod := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1
  have hα : U.MatrixLinearNs220 U.α := mod.2.2.2.2.2.2.1
  have h_eq_hyp_1204 : ∀ m : ℕ, U.ConvexMeasureAlgebraNs (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (h_eq_hyp_1204 m)).1
  have hPα : ∀ γ, (T γ).IdealSuppSchemeStruct U.α := by
    intro γ
    obtain ⟨hch, -, h_exists_hyp_148⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.schemesCurvesDef_338 γ⟩
    exact ((witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (matrix_linear_eq_lem_8074 U)).2.1 _ (hA.artin_galois_prop_lem_1672 γ) _ _ h_exists_hyp_148
  have h_eq_hyp_2918 : ∀ (m : ℕ) γ, (T γ).IdealSuppSchemeStruct (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := matrix_linear_prop_of_cont_lem_12 witt_subspace_eq_of_mvpoly_poly_lem_350 h.point h.common h.deriv_sum_eq_of_analytic_lem hU hA (hcont _) (h_eq_hyp_2918 _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).ConvexMeasureNs1992 U := hA.covers.1
  obtain ⟨-, -, h_cont_eq_hyp⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have h_subset_hyp_144 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_cont_eq_hyp X id 1 (matrix_linear_eq_lem_8074 U)
  have mvpoly_poly_supp_mem_lem_114 : ∀ i, ContinuousOn (s i) U.Ω := fun i => (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have h_cont_hyp_258 : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (cont_measurable_norm_eq_lem s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((mvpoly_poly_supp_mem_lem_114 i).norm.pow 2)
  have hG : ContinuousOn (fun x => cont_measurable_norm_eq_lem s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul h_cont_hyp_258).rexp
  exact h.limit n X U _ _ _ C hU.1 (h_eq_hyp_1204 _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, h_subset_hyp_144 hx₀⟩

end Arithmetic2.MilnorWood.Cone
