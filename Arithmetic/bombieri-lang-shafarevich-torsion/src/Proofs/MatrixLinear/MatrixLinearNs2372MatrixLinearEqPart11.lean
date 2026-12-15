import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372AlgebraMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleLe82
import Proofs.MatrixLinear.MatrixLinearNs50MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma matrix_linear_eq_zero_of_tendsto_lem {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨prop_fld_734, hε2⟩, h_le_hyp_3184⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg h_le_hyp_3184 hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨prop_fld_734, hε2⟩, h_le_hyp_3184⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos h_le_hyp_3184 hε2
    linarith

private lemma matrix_linear_eq_lem_6628 {g : ℕ} (τ₀ s : ArtinGaloisNs1088 g) (ε : ℝ) :
    matrixLinearDef_416 τ₀ ((ε : ℂ) • s) = ε • matrixLinearDef_416 τ₀ s := by
  ext i j
  simp [matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma matrix_linear_eq_zero_lem_246 {g : ℕ} (𝔥 : Lie g) (τ₁ : ArtinGaloisNs1088 g) (t : AbelianHeightsNs14 g ℚ)
    (hN : ArtinGaloisNs1668 𝔥 τ₁)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ᶠ τ in nhdsWithin τ₁ (submoduleAbsDef 𝔥 τ₁), -(toR t * artinGaloisDef_132 τ₁).trace ≤ -(toR t * artinGaloisDef_132 τ).trace) :
    ∀ Y ∈ matrixLinearDef_666 𝔥, Y ∈ norm_sum_le_lem τ₁ → PolynomialRingsNs660 Y → (toR t * artinGaloisDef_132 τ₁ * Y).trace = 0 := by
  intro Y h_step_hyp_59806 h_step_hyp_52078 h_step_hyp_3704
  have hs₁ : τ₁ ∈ absDef_314 g := hN.1
  have core_arithmetic_eq_lem_23628 := matrix_linear_eq_lem_1422 g τ₁ hs₁
  have h7 := core_arithmetic_eq_lem_2146 g τ₁ hs₁
  have h_dvd_hyp_98 := matrix_linear_mem_lem_936 g 𝔥 τ₁ hN
  have hcx : ContinuousOn (artinGaloisDef_132 (g := g)) (absDef_314 g) := (matrix_linear_eq_lem_7998 g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_step_hyp_52078 h_step_hyp_3704
  have h_diff_on_diff_hyp : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ h_step_hyp_59806⟩
  obtain ⟨O, hO, hdisc⟩ := core_arithmetic_eq_lem_23628.2.2.2.2.1
  have h_step_hyp_61316 : co τ₁ τ₁ = 0 := core_arithmetic_eq_lem_23628.2.2.1
  have h_mem_hyp_2540 : (0 : ArtinGaloisNs1088 g) ∈ matrix_linear_eq_lem_10600 τ₁ := by
    have := (core_arithmetic_eq_lem_23628.1 τ₁ hs₁).1
    rwa [h_step_hyp_61316] at this
  have h_step_hyp_19950 : matrixLinearDef_1386 τ₁ 0 = τ₁ := by
    have := (core_arithmetic_eq_lem_23628.1 τ₁ hs₁).2
    rwa [h_step_hyp_61316] at this
  set p : ℝ → ArtinGaloisNs1088 g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have h_eventually_hyp_56 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ matrix_linear_eq_lem_10600 τ₁ := by
    have h_mem_hyp_552 : (0 : ArtinGaloisNs1088 g) ∈ O := by
      rw [hdisc] at h_mem_hyp_2540
      exact h_mem_hyp_2540.1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds h_mem_hyp_552)
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have matrix_linear_exists_lem_288 : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (matrix_linear_eq_lem_10600 τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, h_eventually_hyp_56⟩
  have hγ : Filter.Tendsto (fun ε => matrixLinearDef_1386 τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((core_arithmetic_eq_lem_23628.2.2.2.2.2.2 0 h_mem_hyp_2540).tendsto).comp matrix_linear_exists_lem_288
    rwa [h_step_hyp_19950] at this
  have h_eventually_hyp_12 : ∀ᶠ ε in nhds (0 : ℝ), matrixLinearDef_1386 τ₁ (p ε) ∈ submoduleAbsDef 𝔥 τ₁ := by
    filter_upwards [h_eventually_hyp_56] with ε hε
    have hsg := (core_arithmetic_eq_lem_23628.2.1 _ hε).1
    refine (h_dvd_hyp_98 _ hsg).2 ?_
    rw [(core_arithmetic_eq_lem_23628.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ h_diff_on_diff_hyp
  have h_eventually_hyp_218 : ∀ᶠ ε in nhds (0 : ℝ), matrixLinearDef_1386 τ₁ (p ε) ∈ absDef_314 g := by
    filter_upwards [h_eventually_hyp_56] with ε hε
    exact (core_arithmetic_eq_lem_23628.2.1 _ hε).1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := (tendsto_nhdsWithin_iff.2 ⟨hγ, h_eventually_hyp_12⟩).eventually artin_galois_exists_of_submodule_matrix_lem
  have matrix_eq_zero_lem_168 : Filter.Tendsto (fun ε => artinGaloisDef_132 (matrixLinearDef_1386 τ₁ (p ε))) (nhds 0) (nhds (artinGaloisDef_132 τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, h_eventually_hyp_218⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * artinGaloisDef_132 τ₁ - artinGaloisDef_132 (matrixLinearDef_1386 τ₁ (p ε)) * Y)).trace with h_step_hyp_17858
  have h_cont_hyp_150 : Continuous fun M : AbelianHeightsNs14 g ℝ => (toR t * (Y * artinGaloisDef_132 τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * artinGaloisDef_132 τ₁ - artinGaloisDef_132 τ₁ * Y)).trace)) :=
    (h_cont_hyp_150.tendsto _).comp matrix_eq_zero_lem_168
  have h_eq_hyp_322 : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [h_eventually_hyp_56, matrix_linear_eq_of_mvpoly_poly_lem_12] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, matrix_linear_eq_lem_6628, hsY] at hc
    set h_eq_hyp_3290 := artinGaloisDef_132 (matrixLinearDef_1386 τ₁ ((ε : ℂ) • s)) with h_step_hyp_2668
    have h' : h_eq_hyp_3290 + ε • (h_eq_hyp_3290 * Y) = artinGaloisDef_132 τ₁ + ε • (Y * artinGaloisDef_132 τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * h_eq_hyp_3290 = toR t * artinGaloisDef_132 τ₁ + ε • (toR t * (Y * artinGaloisDef_132 τ₁ - h_eq_hyp_3290 * Y)) := by
      have : h_eq_hyp_3290 = artinGaloisDef_132 τ₁ + ε • (Y * artinGaloisDef_132 τ₁ - h_eq_hyp_3290 * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have matrix_linear_mem_lem_1702 : (toR t * h_eq_hyp_3290).trace = (toR t * artinGaloisDef_132 τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * artinGaloisDef_132 τ₁).trace ≤ -(toR t * h_eq_hyp_3290).trace := hm
    linarith
  have hL := matrix_linear_eq_zero_of_tendsto_lem hG h_eq_hyp_322
  have hanti : artinGaloisDef_132 τ₁ * Y + Y * artinGaloisDef_132 τ₁ = 0 := by
    simpa [norm_sum_le_lem] using h_step_hyp_52078
  have h_step_hyp_2166 : Y * artinGaloisDef_132 τ₁ = -(artinGaloisDef_132 τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [h_step_hyp_2166, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma matrix_linear_eq_zero_lem_322 {g : ℕ} {J M : AbelianHeightsNs14 g ℝ} (matrix_eq_zero_lem_168 : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, matrix_eq_zero_lem_168, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma matrix_linear_prop_lem_2240 {g : ℕ} {A : AbelianHeightsNs14 g ℚ} (h : PolynomialRingsNs660 A) :
    PolynomialRingsNs660 (A.map (Rat.cast : ℚ → ℝ)) := by
  have matrix_eq_zero_lem_168 : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold PolynomialRingsNs660
  rw [matrix_eq_zero_lem_168, ← Matrix.transpose_map]
  exact this

private lemma matrix_linear_prop_lem_2536 {g : ℕ} {𝔥 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔥) {Y : AbelianHeightsNs14 g ℝ}
    (hY : Y ∈ matrixLinearDef_666 𝔥) : PolynomialRingsNs660 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact matrix_linear_prop_lem_2240 (h A hA)
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold PolynomialRingsNs660 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma matrix_linear_mem_lem_716 {g : ℕ} {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔥 τ) {Y : AbelianHeightsNs14 g ℝ}
    (hY : Y ∈ matrixLinearDef_666 𝔥) : artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma matrix_linear_iff_lem_568 {g : ℕ} {τ : ArtinGaloisNs1088 g} {Y : AbelianHeightsNs14 g ℝ} :
    Y ∈ norm_sum_le_lem τ ↔ artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := by
  simp [norm_sum_le_lem, LinearMap.mem_ker]

private lemma matrix_linear_eq_lem_13612 {g : ℕ} (𝔥 : Lie g) (τ₁ : ArtinGaloisNs1088 g) (t : AbelianHeightsNs14 g ℚ)
    (hN : ArtinGaloisNs1668 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ matrixLinearDef_666 𝔥, Y ∈ norm_sum_le_lem τ₁ → PolynomialRingsNs660 Y → (toR t * artinGaloisDef_132 τ₁ * Y).trace = 0) :
    artinGaloisDef_132 τ₁ * toR t = toR t * artinGaloisDef_132 τ₁ := by
  have h_le_hyp_4674 : artinGaloisDef_132 τ₁ * artinGaloisDef_132 τ₁ = -1 := ((matrix_linear_eq_lem_7998 g).1 τ₁ hN.1).1
  have h1 : artinGaloisDef_132 τ₁ * artinGaloisDef_132 τ₁ + 1 = 0 := by rw [h_le_hyp_4674]; simp
  have h5 := matrix_linear_eq_lem_1458 g 𝔥 τ₁ hN
  have hT : toR t ∈ matrixLinearDef_666 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ norm_sum_le_lem τ₁ ↔ artinGaloisDef_132 τ₁ * Z + Z * artinGaloisDef_132 τ₁ = 0 := fun Z => matrix_linear_iff_lem_568
  set J := artinGaloisDef_132 τ₁ with h_log_height_sum_hyp_2
  set T := toR t with h_step_hyp_60652
  set P := T + J * T * J with h_step_hyp_50862
  set K := T - J * T * J with h_step_hyp_26958
  have hP : P ∈ matrixLinearDef_666 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [h_step_hyp_50862]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have h_step_hyp_28052 : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [h_step_hyp_26958]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with h_step_hyp_55996
  have hQ : Q ∈ matrixLinearDef_666 𝔥 := matrix_linear_mem_lem_716 hN hP
  have h_le_hyp_10838 : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [h_step_hyp_55996]; noncomm_ring
    rw [h1] at e
    simpa using e
  have h_ne_zero_hyp_604 : Q = 0 := by
    refine h5.2.1 Q hQ fun Z IsConvexMeasureExistsPred82 => ?_
    set PolynomialRingsNs1074 := Z + J * Z * J with h_step_hyp_16092
    set h_eq_hyp_4790 := Z - J * Z * J with h_lt_hyp_1880
    have h_mem_hyp_2386 : PolynomialRingsNs1074 ∈ matrixLinearDef_666 𝔥 := add_mem IsConvexMeasureExistsPred82 (h5.1 Z IsConvexMeasureExistsPred82)
    have h_step_hyp_31746 : J * PolynomialRingsNs1074 + PolynomialRingsNs1074 * J = 0 := by
      have e : J * PolynomialRingsNs1074 + PolynomialRingsNs1074 * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [h_step_hyp_16092]; noncomm_ring
      rw [h1] at e
      simpa using e
    have h_step_hyp_53326 : J * h_eq_hyp_4790 - h_eq_hyp_4790 * J = 0 := by
      have e : J * h_eq_hyp_4790 - h_eq_hyp_4790 * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [h_lt_hyp_1880]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc PolynomialRingsNs1074 h_mem_hyp_2386 ((hanti PolynomialRingsNs1074).2 h_step_hyp_31746) (matrix_linear_prop_lem_2536 hN.2.1 h_mem_hyp_2386)
    have h_eq_zero_hyp_54 : (K * J * PolynomialRingsNs1074).trace = 0 := by
      refine matrix_linear_eq_zero_lem_322 h_le_hyp_4674 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * PolynomialRingsNs1074) + K * J * PolynomialRingsNs1074 * J = (J * K - K * J) * J * PolynomialRingsNs1074 + K * J * (J * PolynomialRingsNs1074 + PolynomialRingsNs1074 * J) := by
        noncomm_ring
      rw [e, h_step_hyp_28052, h_step_hyp_31746]
      simp
    have h_coeff_mem_hyp_6 : (Q * h_eq_hyp_4790).trace = 0 := by
      refine matrix_linear_eq_zero_lem_322 h_le_hyp_4674 (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * h_eq_hyp_4790) + Q * h_eq_hyp_4790 * J = (J * Q + Q * J) * h_eq_hyp_4790 - Q * (J * h_eq_hyp_4790 - h_eq_hyp_4790 * J) := by
        noncomm_ring
      rw [e, h_le_hyp_10838, h_step_hyp_53326]
      simp
    have h_eq_zero_hyp_86 : (P * J * PolynomialRingsNs1074).trace = 0 := by
      have e : P * J * PolynomialRingsNs1074 = (2 : ℝ) • (T * J * PolynomialRingsNs1074) - K * J * PolynomialRingsNs1074 := by
        rw [h_step_hyp_50862, h_step_hyp_26958]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', h_eq_zero_hyp_54]
      simp
    have hQp : (Q * PolynomialRingsNs1074).trace = 0 := by
      have e : Q * PolynomialRingsNs1074 = -((2 : ℝ) • (P * J * PolynomialRingsNs1074)) := by
        rw [h_step_hyp_55996, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, h_eq_zero_hyp_86]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * PolynomialRingsNs1074 + Q * h_eq_hyp_4790 := by
      rw [h_step_hyp_16092, h_lt_hyp_1880, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, h_coeff_mem_hyp_6] at this
    simpa using this
  have hP0 : P = 0 := by
    have h_iff_hyp_80 : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [h_step_hyp_55996, two_smul]; noncomm_ring
    rw [h_ne_zero_hyp_604, h1, h_iff_hyp_80] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [h_step_hyp_50862]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma matrix_linear_mem_lem_1016 {g : ℕ} (J₀ : AbelianHeightsNs14 g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ absDef_314 g, ∀ t : AbelianHeightsNs14 g ℚ, PolynomialRingsNs660 t → (artinGaloisDef_132 τ₁, toR t) ∈ V →
      artinGaloisDef_132 τ₁ * toR t = toR t * artinGaloisDef_132 τ₁ → CombinatoricsGraphNs366 τ₁ := by
  let _ : NormedRing (AbelianHeightsNs14 g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (AbelianHeightsNs14 g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ h_le_hyp_8720 => ?_⟩
  set J := artinGaloisDef_132 τ₁ with h_log_height_sum_hyp_2
  set T := toR t with h_step_hyp_60652
  set B := toR A with h_step_hyp_21066
  have h_le_hyp_4674 : J * J = -1 := ((matrix_linear_eq_lem_7998 g).1 τ₁ hτ₁).1
  have h_le_hyp_9770 : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, h_le_hyp_8720]
  set P := B + J * B * J with h_step_hyp_50862
  set E := J * (J - T) with h_step_hyp_46612
  have h_step_hyp_25314 : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [h_le_hyp_9770]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have h_step_hyp_50318 : P * T = T * P := by
    rw [h_step_hyp_50862, add_mul, mul_add, h_le_hyp_9770, h_step_hyp_25314]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_step_hyp_50862]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [h_le_hyp_4674]; noncomm_ring
      _ = -(P * J) := by rw [h_step_hyp_50862]; noncomm_ring
  have h_eq_hyp_322 : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [h_step_hyp_46612]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← h_step_hyp_50318]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [h_le_hyp_4674, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [h_eq_hyp_322, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have h_mem_hyp_3346 : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 h_mem_hyp_3346
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_step_hyp_50862]; noncomm_ring
      _ = J * B - B * J := by rw [h_le_hyp_4674]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma compact_mem_lem_4 {g : ℕ} {𝔥 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔥 τ₀)
    (U : Set (ArtinGaloisNs1088 g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (ArtinGaloisNs1088 g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ submoduleAbsDef 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (submoduleAbsDef 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (ArtinGaloisNs1088 g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (ArtinGaloisNs1088 g) := Matrix.normedSpace
  have _ : ProperSpace (ArtinGaloisNs1088 g) := FiniteDimensional.proper ℂ (ArtinGaloisNs1088 g)
  have hs₀ : τ₀ ∈ absDef_314 g := hN.1
  obtain ⟨matrix_linear_eq_lem_10524, h_step_hyp_2388, h_step_hyp_61316, -, ⟨O, hO, hdisc⟩, h_card_exists_hyp, h_step_hyp_3072⟩ := matrix_linear_eq_lem_1422 g τ₀ hs₀
  have h_diff_on_diff_hyp : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ matrixLinearDef_416 τ₀ s ∈ matrixLinearDef_666 𝔥 :=
    ((core_arithmetic_eq_lem_2146 g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ absDef_314 g, τ ∈ submoduleAbsDef 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := matrix_linear_mem_lem_936 g 𝔥 τ₀ hN
  have h_mem_hyp_2540 : (0 : ArtinGaloisNs1088 g) ∈ matrix_linear_eq_lem_10600 τ₀ := h_step_hyp_61316 ▸ (matrix_linear_eq_lem_10524 τ₀ hs₀).1
  have h_step_hyp_19950 : matrixLinearDef_1386 τ₀ 0 = τ₀ := by
    have := (matrix_linear_eq_lem_10524 τ₀ hs₀).2
    rwa [h_step_hyp_61316] at this
  have h_mem_hyp_2686 : (0 : ArtinGaloisNs1088 g) ∈ O := by
    rw [hdisc] at h_mem_hyp_2540
    exact h_mem_hyp_2540.1
  obtain ⟨ε₁, hε₁, h_step_hyp_35296⟩ := Metric.isOpen_iff.1 hO 0 h_mem_hyp_2686
  have hpre : matrixLinearDef_1386 τ₀ ⁻¹' U ∈ nhdsWithin (0 : ArtinGaloisNs1088 g) (matrix_linear_eq_lem_10600 τ₀) :=
    (h_step_hyp_3072 0 h_mem_hyp_2540).preimage_mem_nhdsWithin (h_step_hyp_19950.symm ▸ hU)
  obtain ⟨ε₂, hε₂, h_step_hyp_6992⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (ArtinGaloisNs1088 g) := (slice 𝔥 τ₀ : Set (ArtinGaloisNs1088 g)) ∩ Metric.closedBall 0 r with hS
  have h_subset_hyp_74 : S ⊆ matrix_linear_eq_lem_10600 τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨h_step_hyp_35296 ?_, ((h_diff_on_diff_hyp s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (ArtinGaloisNs1088 g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have h_step_hyp_52550 : (slice 𝔥 τ₀ : Set (ArtinGaloisNs1088 g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have h_compact_hyp_10 : IsCompact ((slice 𝔥 τ₀ : Set (ArtinGaloisNs1088 g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨matrixLinearDef_1386 τ₀ '' S, matrixLinearDef_1386 τ₀ '' ((slice 𝔥 τ₀ : Set (ArtinGaloisNs1088 g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (h_step_hyp_3072.mono h_subset_hyp_74),
    h_compact_hyp_10.image_of_continuousOn (h_step_hyp_3072.mono (h_step_hyp_52550.trans h_subset_hyp_74)), ?_, ?_,
    Set.image_mono h_step_hyp_52550, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, h_step_hyp_19950⟩
  · rintro ⟨s, hs, hseq⟩
    have artin_galois_eq_lem_3870 := h_subset_hyp_74 (h_step_hyp_52550 hs)
    have h1 : co τ₀ (matrixLinearDef_1386 τ₀ s) = s := (h_step_hyp_2388 s artin_galois_eq_lem_3870).2.1
    rw [hseq, h_step_hyp_61316] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have artin_galois_eq_lem_3870 := h_subset_hyp_74 hs
    obtain ⟨h_step_hyp_18876, hcs, -⟩ := h_step_hyp_2388 s artin_galois_eq_lem_3870
    refine ⟨h_step_hyp_6992 ⟨?_, artin_galois_eq_lem_3870⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ h_step_hyp_18876, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have artin_galois_eq_lem_3870 := h_subset_hyp_74 hs
    obtain ⟨h_step_hyp_18876, hcs, -⟩ := h_step_hyp_2388 s artin_galois_eq_lem_3870
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have h_step_hyp_22396 : ContinuousWithinAt (co τ₀) (absDef_314 g) (matrixLinearDef_1386 τ₀ s) := h_card_exists_hyp _ h_step_hyp_18876
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (matrixLinearDef_1386 τ₀ s) (absDef_314 g) :=
      h_step_hyp_22396.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have h_mem_hyp_2002 : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (matrixLinearDef_1386 τ₀ s) (submoduleAbsDef 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem h_mem_hyp_2002 self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (matrix_linear_eq_lem_10524 τ' hw.1).2⟩

private lemma abs_eventually_of_compact_lem {g : ℕ} (K : Set (ArtinGaloisNs1088 g)) (hK : IsCompact K)
    (hKs : K ⊆ absDef_314 g) (J₀ : AbelianHeightsNs14 g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * artinGaloisDef_132 τ).trace - (J₀ * artinGaloisDef_132 τ).trace| < ε := by
  have hC : IsCompact (artinGaloisDef_132 '' K) :=
    hK.image_of_continuousOn ((matrix_linear_eq_lem_7998 g).2.2.1.mono hKs)
  have hP : ∀ M ∈ artinGaloisDef_132 '' K, ∀ᶠ z : AbelianHeightsNs14 g ℝ × AbelianHeightsNs14 g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : AbelianHeightsNs14 g ℝ × AbelianHeightsNs14 g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (artinGaloisDef_132 τ) ⟨τ, hτ, rfl⟩

theorem matrix_linear_eq_lem_2054 : IsAbsMemPred16 := by
  intro g 𝔥 τ₀ hA
  have h_step_hyp_13094 := (matrix_linear_eq_lem_10910 g τ₀).2.1 𝔥 hA
  have hN₀ : ArtinGaloisNs1668 𝔥 τ₀ := h_step_hyp_13094.1
  rw [h_step_hyp_13094.2.1]
  have h_eq_hyp_32 := matrix_linear_mem_lem_1424 g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ absDef_314 g := hA.1
  have hcont : ContinuousOn (artinGaloisDef_132 (g := g)) (absDef_314 g) := (matrix_linear_eq_lem_7998 g).2.2.1
  have hsq : ∀ τ ∈ absDef_314 g, artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := fun τ hτ => ((matrix_linear_eq_lem_7998 g).1 τ hτ).1
  have h_step_hyp_12368 : -(artinGaloisDef_132 τ₀ * artinGaloisDef_132 τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, h_step_hyp_39844⟩ := matrix_linear_mem_lem_1016 (artinGaloisDef_132 τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : artinGaloisDef_132 ⁻¹' W₁ ∈ nhdsWithin τ₀ (absDef_314 g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, h_step_hyp_16256, h_step_hyp_2694⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, h_step_hyp_36366, h_step_hyp_60334, hBK, hKU, h_step_hyp_1642⟩ :=
    compact_mem_lem_4 hN₀ (U ∩ U₁) (Filter.inter_mem hU h_step_hyp_16256)
  have hKs : K ⊆ absDef_314 g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : AbelianHeightsNs14 g ℝ, Continuous fun N : AbelianHeightsNs14 g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, h_step_hyp_56482⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(artinGaloisDef_132 τ₀ * artinGaloisDef_132 τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨TensorLiouvilleStruct34, h_eq_hyp_8288, artin_galois_exists_of_submodule_matrix_lem⟩ :=
        hB.exists_isMinOn h ((hf (artinGaloisDef_132 τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have coeff_ne_zero_of_val_lem : TensorLiouvilleStruct34 ≠ τ₀ := fun h => h_step_hyp_60334 (h ▸ h_eq_hyp_8288)
      have hlt := MatrixLinearNs50.matrix_linear_lt_lem_432 τ₀ TensorLiouvilleStruct34 hs₀ (hKs (hBK h_eq_hyp_8288)) coeff_ne_zero_of_val_lem
      refine ⟨-(artinGaloisDef_132 τ₀ * artinGaloisDef_132 TensorLiouvilleStruct34).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 artin_galois_exists_of_submodule_matrix_lem τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := abs_eventually_of_compact_lem K hK hKs (artinGaloisDef_132 τ₀) (δ / 2) (by linarith)
  have polynomial_rings_eq_lem_148 := ((artin_galois_eq_lem_5302 g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at polynomial_rings_eq_lem_148
  obtain ⟨t', ⟨h_exp_le_hyp_114, hW₂'⟩, t, ht, rfl⟩ := polynomial_rings_eq_lem_148 _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, h_mem_hyp_1228, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    hK.exists_isMinOn ⟨τ₀, h_step_hyp_36366⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have h_eventually_hyp_196 : ∀ τ ∈ K, -(toR t * artinGaloisDef_132 τ₁).trace ≤ -(toR t * artinGaloisDef_132 τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 artin_galois_exists_of_submodule_matrix_lem τ hτ
  have h_step_hyp_50308 : τ₁ ∉ B := by
    intro hb
    have h1 := h_eventually_hyp_196 τ₀ h_step_hyp_36366
    have h2 := abs_lt.1 (h_exp_le_hyp_114 τ₁ h_mem_hyp_1228)
    have h3 := abs_lt.1 (h_exp_le_hyp_114 τ₀ h_step_hyp_36366)
    have h4 := h_step_hyp_56482 τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have h_mem_hyp_3076 : τ₁ ∈ submoduleAbsDef 𝔥 τ₀ := (hKU h_mem_hyp_1228).2
  have hs₁ : τ₁ ∈ absDef_314 g := h_mem_hyp_3076.1
  obtain ⟨hN₁, h_step_hyp_6822, -⟩ := h_eq_hyp_32.2.1 τ₁ h_mem_hyp_3076
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (submoduleAbsDef 𝔥 τ₁),
      -(toR t * artinGaloisDef_132 τ₁).trace ≤ -(toR t * artinGaloisDef_132 τ).trace := by
    rw [h_step_hyp_6822]
    exact Filter.mem_of_superset (h_step_hyp_1642 τ₁ ⟨h_mem_hyp_1228, h_step_hyp_50308⟩) fun τ hτ => h_eventually_hyp_196 τ hτ
  have hcomm := matrix_linear_eq_lem_13612 𝔥 τ₁ t hN₁ ht
    (matrix_linear_eq_zero_lem_246 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU h_mem_hyp_1228).1.1, h_mem_hyp_3076,
    h_step_hyp_39844 τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨h_step_hyp_2694 ⟨(hKU h_mem_hyp_1228).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end MatrixLinearNs2372
