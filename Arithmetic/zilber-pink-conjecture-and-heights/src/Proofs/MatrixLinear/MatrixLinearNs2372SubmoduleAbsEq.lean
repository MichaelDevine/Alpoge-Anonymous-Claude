import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372AlgebraMatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem submodule_abs_eq_lem_20 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) : PolynomialRingsNs660 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have matrix_eq_zero_lem_168 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [matrix_eq_zero_lem_168, hT, hA] at hA'
    exact hA'
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold PolynomialRingsNs660 at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem closed_submodule_mem_lem_2 (𝔩 : Lie g) : IsClosed (matrixLinearDef_666 𝔩 : Set (AbelianHeightsNs14 g ℝ)) :=
  Submodule.closed_of_finiteDimensional (matrixLinearDef_666 𝔩)

private theorem matrix_linear_mem_lem_276 (𝔩 : Lie g) (τ₀ : ArtinGaloisNs1088 g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g)
    (hc : τ ∈ closure (submoduleAbsDef 𝔩 τ₀)) : τ ∈ submoduleAbsDef 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => artinGaloisDef_132 τ - artinGaloisDef_132 τ₀) (submoduleAbsDef 𝔩 τ₀) τ :=
    (((matrix_linear_eq_lem_7998 g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => artinGaloisDef_132 τ - artinGaloisDef_132 τ₀) '' submoduleAbsDef 𝔩 τ₀ ⊆ matrixLinearDef_666 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (closed_submodule_mem_lem_2 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem matrix_linear_prop_lem_1066 {𝔩 : Lie g} {τ₀ τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ₀) (hτ : τ ∈ submoduleAbsDef 𝔩 τ₀) :
    ArtinGaloisNs1668 𝔩 τ := by
  obtain ⟨-, mvpoly_poly_submodule_exists_lem_6, hn⟩ := h
  refine ⟨hτ.1, mvpoly_poly_submodule_exists_lem_6, fun A hA => ?_⟩
  have hb := ((artin_galois_eq_lem_5302 g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : artinGaloisDef_132 τ * toR A - toR A * artinGaloisDef_132 τ = (artinGaloisDef_132 τ₀ * toR A - toR A * artinGaloisDef_132 τ₀) +
      ((artinGaloisDef_132 τ - artinGaloisDef_132 τ₀) * toR A - toR A * (artinGaloisDef_132 τ - artinGaloisDef_132 τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem matrix_linear_eq_lem_4896 {𝔩 : Lie g} {τ₀ τ : ArtinGaloisNs1088 g} (hτ : τ ∈ submoduleAbsDef 𝔩 τ₀) :
    submoduleAbsDef 𝔩 τ = submoduleAbsDef 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem matrix_linear_ne_zero_lem_32 {τ₁ : ArtinGaloisNs1088 g} (h₁ : τ₁ ∈ absDef_314 g) {s : ArtinGaloisNs1088 g} (hs : s.IsSymm)
    {U : Set (ArtinGaloisNs1088 g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ matrix_linear_eq_lem_10600 τ₁ ∧ matrixLinearDef_1386 τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨h_step_hyp_21606, -, h_step_hyp_20266, -, ⟨O, hO, hdisc⟩, -, h_step_hyp_25458⟩ := matrix_linear_eq_lem_1422 g τ₁ h₁
  have h0 : (0 : ArtinGaloisNs1088 g) ∈ matrix_linear_eq_lem_10600 τ₁ := by
    have := (h_step_hyp_21606 τ₁ h₁).1
    rwa [h_step_hyp_20266] at this
  have h_step_hyp_47886 : matrixLinearDef_1386 τ₁ 0 = τ₁ := by
    have := (h_step_hyp_21606 τ₁ h₁).2
    rwa [h_step_hyp_20266] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have h_mem_hyp_552 : (0 : ArtinGaloisNs1088 g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have h_eventually_hyp_10 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ matrix_linear_eq_lem_10600 τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds h_mem_hyp_552
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[matrix_linear_eq_lem_10600 τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_eventually_hyp_10⟩
    simpa using hc.tendsto 0
  have h_eq_hyp_6872 : ∀ᶠ t : ℝ in 𝓝 0, matrixLinearDef_1386 τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (h_step_hyp_25458 0 h0).tendsto.comp htend
    rw [h_step_hyp_47886] at hw
    exact hw (hU.mem_nhds hτ₁)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ matrix_linear_eq_lem_10600 τ₁ ∧ matrixLinearDef_1386 τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((h_eventually_hyp_10.and h_eq_hyp_6872).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem matrix_linear_subset_lem_48 {𝔩 h_step_hyp_27536 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ₀) (h' : ArtinGaloisNs1668 h_step_hyp_27536 τ₀)
    (hle : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀ ≤ matrixLinearDef_666 h_step_hyp_27536) : submoduleAbsDef 𝔩 τ₀ ⊆ submoduleAbsDef h_step_hyp_27536 τ₀ := by
  intro τ hτ
  have hs := (matrix_linear_mem_lem_936 g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((core_arithmetic_eq_lem_2146 g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((core_arithmetic_eq_lem_2146 g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice h_step_hyp_27536 τ₀ :=
    (((core_arithmetic_eq_lem_2146 g τ₀ h'.1).2.2.2 h_step_hyp_27536 h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (matrix_linear_mem_lem_936 g h_step_hyp_27536 τ₀ h' τ hτ.1).2 hs'

private theorem matrix_exists_lem_232 (τ₀ s : ArtinGaloisNs1088 g) (ε : ℝ) : matrixLinearDef_416 τ₀ ((ε : ℂ) • s) = ε • matrixLinearDef_416 τ₀ s := by
  ext i j
  simp [matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem matrix_linear_exists_lem_1052 {𝔩 h_step_hyp_27536 : Lie g} {τ₁ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ₁) (h' : ArtinGaloisNs1668 h_step_hyp_27536 τ₁)
    (hle : ¬ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₁ ≤ matrixLinearDef_666 h_step_hyp_27536) {U : Set (ArtinGaloisNs1088 g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ submoduleAbsDef 𝔩 τ₁, τ ∉ submoduleAbsDef h_step_hyp_27536 τ₁ := by
  obtain ⟨Y, h_step_hyp_44930, h_step_hyp_32994⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨h_le_hyp_1588, h_step_hyp_52078⟩ := Submodule.mem_inf.1 h_step_hyp_44930
  have h7 := core_arithmetic_eq_lem_2146 g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_step_hyp_52078 (submodule_abs_eq_lem_20 h.2.1 h_le_hyp_1588)
  obtain ⟨ε, hε, hd, hU'⟩ := matrix_linear_ne_zero_lem_32 h.1 hsym hU hτ₁
  obtain ⟨h_step_hyp_18876, matrix_linear_eq_lem_10524, -⟩ := (matrix_linear_eq_lem_1422 g τ₁ h.1).2.1 _ hd
  have polynomial_rings_eq_lem_5442 : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ h_le_hyp_1588⟩
  refine ⟨matrixLinearDef_1386 τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun core_arithmetic_prop_lem_2620 => h_step_hyp_32994 ?_⟩
  · refine (matrix_linear_mem_lem_936 g 𝔩 τ₁ h _ h_step_hyp_18876).2 ?_
    rw [matrix_linear_eq_lem_10524]
    exact (slice 𝔩 τ₁).smul_mem _ polynomial_rings_eq_lem_5442
  · have hsl' := (matrix_linear_mem_lem_936 g h_step_hyp_27536 τ₁ h' _ h_step_hyp_18876).1 core_arithmetic_prop_lem_2620
    rw [matrix_linear_eq_lem_10524] at hsl'
    have hr := ((((core_arithmetic_eq_lem_2146 g τ₁ h'.1).2.2.2 h_step_hyp_27536 h').1 _).1 hsl').2
    rw [matrix_exists_lem_232, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem finrank_cont_eq_lem (𝔩 : Lie g) : ∃ F : AbelianHeightsNs14 g ℝ → ℝ, Continuous F ∧
    ∀ τ, ArtinGaloisNs1668 𝔩 τ → F (artinGaloisDef_132 τ) = finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (matrixLinearDef_666 𝔩)
  set P : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := (matrixLinearDef_666 𝔩).subtype ∘ₗ (matrixLinearDef_666 𝔩).projectionOnto q hq with hP
  have h_mem_hyp_1020 : ∀ Z, P Z ∈ matrixLinearDef_666 𝔩 := fun Z => (((matrixLinearDef_666 𝔩).projectionOnto q hq) Z).2
  have h_mem_hyp_3228 : ∀ Z ∈ matrixLinearDef_666 𝔩, P Z = Z := fun Z IsConvexMeasureExistsPred82 => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, IsConvexMeasureExistsPred82⟩]
  let T : AbelianHeightsNs14 g ℝ → (AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (AbelianHeightsNs14 g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : AbelianHeightsNs14 g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : AbelianHeightsNs14 g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have matrix_eq_zero_lem_168 : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := ((matrix_linear_eq_lem_7998 g).1 τ hN.1).1
    have h5 := (matrix_linear_eq_lem_1458 g 𝔩 τ hN).1
    have h_step_hyp_27034 : LinearMap.IsProj (matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) (T (artinGaloisDef_132 τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(matrixLinearDef_666 𝔩).smul_mem _ ((matrixLinearDef_666 𝔩).add_mem (h_mem_hyp_1020 Z) (h5 _ (h_mem_hyp_1020 Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : artinGaloisDef_132 τ * (artinGaloisDef_132 τ * W * artinGaloisDef_132 τ) = -(W * artinGaloisDef_132 τ) := by
          rw [show artinGaloisDef_132 τ * (artinGaloisDef_132 τ * W * artinGaloisDef_132 τ) = (artinGaloisDef_132 τ * artinGaloisDef_132 τ) * W * artinGaloisDef_132 τ by noncomm_ring, matrix_eq_zero_lem_168]
          noncomm_ring
        have e2 : artinGaloisDef_132 τ * W * artinGaloisDef_132 τ * artinGaloisDef_132 τ = -(artinGaloisDef_132 τ * W) := by
          rw [show artinGaloisDef_132 τ * W * artinGaloisDef_132 τ * artinGaloisDef_132 τ = artinGaloisDef_132 τ * W * (artinGaloisDef_132 τ * artinGaloisDef_132 τ) by noncomm_ring, matrix_eq_zero_lem_168]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show artinGaloisDef_132 τ * W + -(W * artinGaloisDef_132 τ) + (W * artinGaloisDef_132 τ + -(artinGaloisDef_132 τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨val_fld_588, hZ2⟩
        rw [hT, h_mem_hyp_3228 Z val_fld_588]
        have IsConvexMeasureExistsPred82 : artinGaloisDef_132 τ * Z + Z * artinGaloisDef_132 τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have matrix_linear_eq_lem_9940 : artinGaloisDef_132 τ * Z * artinGaloisDef_132 τ = Z := by
          have : artinGaloisDef_132 τ * Z = -(Z * artinGaloisDef_132 τ) := eq_neg_of_add_eq_zero_left IsConvexMeasureExistsPred82
          rw [this, neg_mul, mul_assoc, matrix_eq_zero_lem_168]
          simp
        rw [matrix_linear_eq_lem_9940, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← h_step_hyp_27034.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem matrix_linear_eq_of_cont_lem_14 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have det_eq_lem_278 : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
    intro n m e
    have e' : ((2 * n : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective e'
    omega
  rw [ha, hc]
  rcases lt_trichotomy a c with hlt | heq | hlt
  · have hmem : (a : ℝ) + 1 / 2 ∈ Icc (f 0) (f 1) := by
      rw [ha, hc]
      have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (det_eq_lem_278 n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (det_eq_lem_278 n c)

private theorem finrank_eq_lem_276 {𝔩 : Lie g} {τ₀ τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ₀) (hτ : τ ∈ submoduleAbsDef 𝔩 τ₀) :
    finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) = finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀) := by
  obtain ⟨F, hF, h_eq_hyp_7876⟩ := finrank_cont_eq_lem 𝔩
  obtain ⟨h_step_hyp_21606, h_step_hyp_37586, h_step_hyp_20266, h_step_hyp_55720, -, -, h_step_hyp_18974⟩ := matrix_linear_eq_lem_1422 g τ₀ h.1
  have h_dvd_hyp_98 := matrix_linear_mem_lem_936 g 𝔩 τ₀ h
  have h_mem_hyp_4058 : τ ∈ absDef_314 g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (h_dvd_hyp_98 τ h_mem_hyp_4058).1 hτ
  have artin_galois_eq_lem_3870 : s ∈ matrix_linear_eq_lem_10600 τ₀ := (h_step_hyp_21606 τ h_mem_hyp_4058).1
  have h0 : (0 : ArtinGaloisNs1088 g) ∈ matrix_linear_eq_lem_10600 τ₀ := by
    rw [← h_step_hyp_20266]
    exact (h_step_hyp_21606 τ₀ h.1).1
  have h_mem_hyp_3012 : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ matrix_linear_eq_lem_10600 τ₀ := fun t ht =>
    h_step_hyp_55720.smul_mem_of_zero_mem h0 artin_galois_eq_lem_3870 ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, matrixLinearDef_1386 τ₀ (t • s) ∈ submoduleAbsDef 𝔩 τ₀ := by
    intro t ht
    obtain ⟨h_step_hyp_18876, matrix_linear_eq_lem_10524, -⟩ := h_step_hyp_37586 _ (h_mem_hyp_3012 t ht)
    refine (h_dvd_hyp_98 _ h_step_hyp_18876).2 ?_
    rw [matrix_linear_eq_lem_10524]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (artinGaloisDef_132 (matrixLinearDef_1386 τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((matrix_linear_eq_lem_7998 g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact h_step_hyp_18974.comp (continuous_id.smul continuous_const).continuousOn fun t ht => h_mem_hyp_3012 t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (artinGaloisDef_132 (matrixLinearDef_1386 τ₀ (t • s))) = n := fun t ht =>
    ⟨_, h_eq_hyp_7876 _ (matrix_linear_prop_lem_1066 h (hws t ht))⟩
  have key := matrix_linear_eq_of_cont_lem_14 hf hn
  have e0 : matrixLinearDef_1386 τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← h_step_hyp_20266]
    exact (h_step_hyp_21606 τ₀ h.1).2
  have e1 : matrixLinearDef_1386 τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (h_step_hyp_21606 τ h_mem_hyp_4058).2
  simp only [e0, e1] at key
  rw [h_eq_hyp_7876 τ₀ h, h_eq_hyp_7876 τ (matrix_linear_prop_lem_1066 h hτ)] at key
  exact_mod_cast key.symm

private theorem matrix_linear_exists_lem_186 {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ₀)
    (𝒳 : Finset (Set (ArtinGaloisNs1088 g))) (h_mem_hyp_1302 : ∀ X ∈ 𝒳, (∃ h_step_hyp_27536 τ', ArtinGaloisNs1668 h_step_hyp_27536 τ' ∧ X = submoduleAbsDef h_step_hyp_27536 τ') ∧ ¬ submoduleAbsDef 𝔩 τ₀ ⊆ X)
    {U : Set (ArtinGaloisNs1088 g)} (hU : IsOpen U) (coeff_ne_zero_of_val_lem : (U ∩ submoduleAbsDef 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ submoduleAbsDef 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (ArtinGaloisNs1088 g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := coeff_ne_zero_of_val_lem
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨h_step_hyp_27536, τ', hN', rfl⟩, hns⟩ := h_mem_hyp_1302 _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, h_step_hyp_51792, h_step_hyp_9664⟩ := coeff_ne_zero_of_val_lem
    have hfind : ∃ τ₂ ∈ U ∩ submoduleAbsDef 𝔩 τ₀, τ₂ ∉ submoduleAbsDef h_step_hyp_27536 τ' := by
      by_cases core_arithmetic_prop_lem_2620 : τ₁ ∈ submoduleAbsDef h_step_hyp_27536 τ'
      · have hN1 := matrix_linear_prop_lem_1066 h h_step_hyp_9664
        have h_eq_hyp_562 := matrix_linear_prop_lem_1066 hN' core_arithmetic_prop_lem_2620
        have e1 := matrix_linear_eq_lem_4896 h_step_hyp_9664
        have e2 := matrix_linear_eq_lem_4896 core_arithmetic_prop_lem_2620
        have hle : ¬ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₁ ≤ matrixLinearDef_666 h_step_hyp_27536 := fun hle => hns (by
          rw [← e1, ← e2]
          exact matrix_linear_subset_lem_48 hN1 h_eq_hyp_562 hle)
        obtain ⟨τ₂, ⟨polynomial_rings_le_lem_644, val_fld_2744⟩, hn2⟩ := matrix_linear_exists_lem_1052 hN1 h_eq_hyp_562 hle hU h_step_hyp_51792
        rw [e1] at val_fld_2744
        rw [e2] at hn2
        exact ⟨τ₂, ⟨polynomial_rings_le_lem_644, val_fld_2744⟩, hn2⟩
      · exact ⟨τ₁, ⟨h_step_hyp_51792, h_step_hyp_9664⟩, core_arithmetic_prop_lem_2620⟩
    obtain ⟨τ₂, ⟨polynomial_rings_le_lem_644, val_fld_2744⟩, hn2⟩ := hfind
    have polynomial_rings_eq_lem_148 : τ₂ ∉ closure (submoduleAbsDef h_step_hyp_27536 τ') := fun hc => hn2 (matrix_linear_mem_lem_276 h_step_hyp_27536 τ' val_fld_2744.1 hc)
    obtain ⟨τ, ⟨h_step_hyp_39528, prop_fld_1744⟩, h_ne_zero_hyp_266⟩ := ih (fun Y hY => h_mem_hyp_1302 Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨polynomial_rings_le_lem_644, polynomial_rings_eq_lem_148⟩, val_fld_2744⟩
    refine ⟨τ, ⟨h_step_hyp_39528.1, prop_fld_1744⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact h_step_hyp_39528.2 (subset_closure h1)
    · exact h_ne_zero_hyp_266 h1

theorem matrix_linear_mem_lem_1424 : MatrixLinearNs2856 := by
  intro g 𝔩 τ₀ h
  have ideal_mem_lem_130 : τ₀ ∈ submoduleAbsDef 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨ideal_mem_lem_130, fun τ hτ => ⟨matrix_linear_prop_lem_1066 h hτ, matrix_linear_eq_lem_4896 hτ, ?_⟩,
    fun τ hτ hc => matrix_linear_mem_lem_276 𝔩 τ₀ hτ hc, fun h_step_hyp_27536 h' => ?_, ?_⟩
  · unfold finrankDef_12
    rw [finrank_eq_lem_276 h hτ]
  · have key : submoduleAbsDef 𝔩 τ₀ ⊆ submoduleAbsDef h_step_hyp_27536 τ₀ ↔ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀ ≤ matrixLinearDef_666 h_step_hyp_27536 := by
      refine ⟨fun hsub => ?_, matrix_linear_subset_lem_48 h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := matrix_linear_exists_lem_1052 h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀ ≤ matrixLinearDef_666 h_step_hyp_27536 ⊓ norm_sum_le_lem τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (core_arithmetic_eq_lem_2146 g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (core_arithmetic_eq_lem_2146 g τ₀ h.1).2.2.2 h_step_hyp_27536 h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun h_finrank_le_hyp_74 => Subset.antisymm hsub (matrix_linear_subset_lem_48 h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO h_step_hyp_15398 hfin sumDef_264 hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, h_ne_zero_hyp_266⟩ := matrix_linear_exists_lem_186 h F
      (fun X hX => ⟨sumDef_264 X hX, hno X hX⟩) hO ⟨τ₀, h_step_hyp_15398, ideal_mem_lem_130⟩
    exact h_ne_zero_hyp_266 (hcov hτ)

end MatrixLinearNs2372
