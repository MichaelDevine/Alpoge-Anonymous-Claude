import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.General.AuxLemmas228
import Proofs.Polynomial.PolyMatrixDetEq9
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem aux_lem_21497 {𝔩 : Lie g} (h : auxDef_7669 𝔩) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_2941 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have aux_sym_5952 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [aux_sym_5952, hT, hA] at hA'
    exact hA'
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold aux_sym_2941 at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem aux_lem_5430 (𝔩 : Lie g) : IsClosed (aux_sym_4713 𝔩 : Set (AuxNs196 g ℝ)) :=
  Submodule.closed_of_finiteDimensional (aux_sym_4713 𝔩)

private theorem aux_mem_lem_298 (𝔩 : Lie g) (τ₀ : aux_sym_3628 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g)
    (hc : τ ∈ closure (aux_sym_179 𝔩 τ₀)) : τ ∈ aux_sym_179 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => aux_sym_822 τ - aux_sym_822 τ₀) (aux_sym_179 𝔩 τ₀) τ :=
    (((aux_lem_18853 g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => aux_sym_822 τ - aux_sym_822 τ₀) '' aux_sym_179 𝔩 τ₀ ⊆ aux_sym_4713 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (aux_lem_5430 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem aux_lem_14688 {𝔩 : Lie g} {τ₀ τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ₀) (hτ : τ ∈ aux_sym_179 𝔩 τ₀) :
    aux_sym_5787 𝔩 τ := by
  obtain ⟨-, aux_sym_2720, hn⟩ := h
  refine ⟨hτ.1, aux_sym_2720, fun A hA => ?_⟩
  have hb := ((aux_lem_17026 g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : aux_sym_822 τ * toR A - toR A * aux_sym_822 τ = (aux_sym_822 τ₀ * toR A - toR A * aux_sym_822 τ₀) +
      ((aux_sym_822 τ - aux_sym_822 τ₀) * toR A - toR A * (aux_sym_822 τ - aux_sym_822 τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem aux_eq_lem_5810 {𝔩 : Lie g} {τ₀ τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_179 𝔩 τ₀) :
    aux_sym_179 𝔩 τ = aux_sym_179 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem complex_ne_zero_lem_7 {τ₁ : aux_sym_3628 g} (h₁ : τ₁ ∈ aux_sym_5808 g) {s : aux_sym_3628 g} (hs : s.IsSymm)
    {U : Set (aux_sym_3628 g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ aux_sym_8326 τ₁ ∧ auxDef_12087 τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨h_step_19117, -, h_step_17925, -, ⟨O, hO, hdisc⟩, -, h_step_22523⟩ := aux_lem_3374 g τ₁ h₁
  have h0 : (0 : aux_sym_3628 g) ∈ aux_sym_8326 τ₁ := by
    have := (h_step_19117 τ₁ h₁).1
    rwa [h_step_17925] at this
  have h_step_42364 : auxDef_12087 τ₁ 0 = τ₁ := by
    have := (h_step_19117 τ₁ h₁).2
    rwa [h_step_17925] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have h_step_6769 : (0 : aux_sym_3628 g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have h_step_2205 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ aux_sym_8326 τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds h_step_6769
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[aux_sym_8326 τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_step_2205⟩
    simpa using hc.tendsto 0
  have h_step_39440 : ∀ᶠ t : ℝ in 𝓝 0, auxDef_12087 τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (h_step_22523 0 h0).tendsto.comp htend
    rw [h_step_42364] at hw
    exact hw (hU.mem_nhds hτ₁)
  have aux_sym_398 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ aux_sym_8326 τ₁ ∧ auxDef_12087 τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((h_step_2205.and h_step_39440).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := aux_sym_398.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem aux_subset_lem_118 {𝔩 h_step_24355 : Lie g} {τ₀ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ₀) (h' : aux_sym_5787 h_step_24355 τ₀)
    (hle : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀ ≤ aux_sym_4713 h_step_24355) : aux_sym_179 𝔩 τ₀ ⊆ aux_sym_179 h_step_24355 τ₀ := by
  intro τ hτ
  have hs := (aux_lem_11274 g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((aux_lem_2932 g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((aux_lem_2932 g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice h_step_24355 τ₀ :=
    (((aux_lem_2932 g τ₀ h'.1).2.2.2 h_step_24355 h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (aux_lem_11274 g h_step_24355 τ₀ h' τ hτ.1).2 hs'

private theorem complex_eq_lem_575 (τ₀ s : aux_sym_3628 g) (ε : ℝ) : auxDef_3694 τ₀ ((ε : ℂ) • s) = ε • auxDef_3694 τ₀ s := by
  ext i j
  simp [auxDef_3694, aux_sym_6817, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem aux_mem_lem_1903 {𝔩 h_step_24355 : Lie g} {τ₁ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ₁) (h' : aux_sym_5787 h_step_24355 τ₁)
    (hle : ¬ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₁ ≤ aux_sym_4713 h_step_24355) {U : Set (aux_sym_3628 g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ aux_sym_179 𝔩 τ₁, τ ∉ aux_sym_179 h_step_24355 τ₁ := by
  obtain ⟨Y, h_step_39665, h_step_29079⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨h_step_5914, h_step_46113⟩ := Submodule.mem_inf.1 h_step_39665
  have h7 := aux_lem_2932 g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_step_46113 (aux_lem_21497 h.2.1 h_step_5914)
  obtain ⟨ε, hε, hd, hU'⟩ := complex_ne_zero_lem_7 h.1 hsym hU hτ₁
  obtain ⟨h_step_16678, aux_sym_8282, -⟩ := (aux_lem_3374 g τ₁ h.1).2.1 _ hd
  have aux_sym_8119 : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ h_step_5914⟩
  refine ⟨auxDef_12087 τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun aux_sym_7472 => h_step_29079 ?_⟩
  · refine (aux_lem_11274 g 𝔩 τ₁ h _ h_step_16678).2 ?_
    rw [aux_sym_8282]
    exact (slice 𝔩 τ₁).smul_mem _ aux_sym_8119
  · have hsl' := (aux_lem_11274 g h_step_24355 τ₁ h' _ h_step_16678).1 aux_sym_7472
    rw [aux_sym_8282] at hsl'
    have hr := ((((aux_lem_2932 g τ₁ h'.1).2.2.2 h_step_24355 h').1 _).1 hsl').2
    rw [complex_eq_lem_575, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem finrank_continuous_eq_lem (𝔩 : Lie g) : ∃ F : AuxNs196 g ℝ → ℝ, Continuous F ∧
    ∀ τ, aux_sym_5787 𝔩 τ → F (aux_sym_822 τ) = finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (aux_sym_4713 𝔩)
  set P : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ := (aux_sym_4713 𝔩).subtype ∘ₗ (aux_sym_4713 𝔩).projectionOnto q hq with hP
  have h_step_12561 : ∀ Z, P Z ∈ aux_sym_4713 𝔩 := fun Z => (((aux_sym_4713 𝔩).projectionOnto q hq) Z).2
  have h_step_41677 : ∀ Z ∈ aux_sym_4713 𝔩, P Z = Z := fun Z aux_sym_5944 => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, aux_sym_5944⟩]
  let T : AuxNs196 g ℝ → (AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (AuxNs196 g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : AuxNs196 g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : AuxNs196 g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have aux_sym_5952 : aux_sym_822 τ * aux_sym_822 τ = -1 := ((aux_lem_18853 g).1 τ hN.1).1
    have h5 := (aux_lem_3471 g 𝔩 τ hN).1
    have h_step_23906 : LinearMap.IsProj (aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) (T (aux_sym_822 τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(aux_sym_4713 𝔩).smul_mem _ ((aux_sym_4713 𝔩).add_mem (h_step_12561 Z) (h5 _ (h_step_12561 Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : aux_sym_822 τ * (aux_sym_822 τ * W * aux_sym_822 τ) = -(W * aux_sym_822 τ) := by
          rw [show aux_sym_822 τ * (aux_sym_822 τ * W * aux_sym_822 τ) = (aux_sym_822 τ * aux_sym_822 τ) * W * aux_sym_822 τ by noncomm_ring, aux_sym_5952]
          noncomm_ring
        have e2 : aux_sym_822 τ * W * aux_sym_822 τ * aux_sym_822 τ = -(aux_sym_822 τ * W) := by
          rw [show aux_sym_822 τ * W * aux_sym_822 τ * aux_sym_822 τ = aux_sym_822 τ * W * (aux_sym_822 τ * aux_sym_822 τ) by noncomm_ring, aux_sym_5952]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show aux_sym_822 τ * W + -(W * aux_sym_822 τ) + (W * aux_sym_822 τ + -(aux_sym_822 τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨aux_sym_1266, hZ2⟩
        rw [hT, h_step_41677 Z aux_sym_1266]
        have aux_sym_5944 : aux_sym_822 τ * Z + Z * aux_sym_822 τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have aux_sym_7858 : aux_sym_822 τ * Z * aux_sym_822 τ = Z := by
          have : aux_sym_822 τ * Z = -(Z * aux_sym_822 τ) := eq_neg_of_add_eq_zero_left aux_sym_5944
          rw [this, neg_mul, mul_assoc, aux_sym_5952]
          simp
        rw [aux_sym_7858, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← h_step_23906.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem eq_of_continuous_lem_12 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have aux_sym_8482 : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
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
    exact absurd (hn' ▸ hft) (aux_sym_8482 n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (aux_sym_8482 n c)

private theorem finrank_eq_lem_69 {𝔩 : Lie g} {τ₀ τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ₀) (hτ : τ ∈ aux_sym_179 𝔩 τ₀) :
    finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) = finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀) := by
  obtain ⟨F, hF, h_step_45346⟩ := finrank_continuous_eq_lem 𝔩
  obtain ⟨h_step_19117, h_step_33173, h_step_17925, h_step_49345, -, -, h_step_16773⟩ := aux_lem_3374 g τ₀ h.1
  have h_step_21241 := aux_lem_11274 g 𝔩 τ₀ h
  have h_step_52148 : τ ∈ aux_sym_5808 g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (h_step_21241 τ h_step_52148).1 hτ
  have aux_sym_4289 : s ∈ aux_sym_8326 τ₀ := (h_step_19117 τ h_step_52148).1
  have h0 : (0 : aux_sym_3628 g) ∈ aux_sym_8326 τ₀ := by
    rw [← h_step_17925]
    exact (h_step_19117 τ₀ h.1).1
  have h_step_38872 : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ aux_sym_8326 τ₀ := fun t ht =>
    h_step_49345.smul_mem_of_zero_mem h0 aux_sym_4289 ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, auxDef_12087 τ₀ (t • s) ∈ aux_sym_179 𝔩 τ₀ := by
    intro t ht
    obtain ⟨h_step_16678, aux_sym_8282, -⟩ := h_step_33173 _ (h_step_38872 t ht)
    refine (h_step_21241 _ h_step_16678).2 ?_
    rw [aux_sym_8282]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (aux_sym_822 (auxDef_12087 τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((aux_lem_18853 g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact h_step_16773.comp (continuous_id.smul continuous_const).continuousOn fun t ht => h_step_38872 t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (aux_sym_822 (auxDef_12087 τ₀ (t • s))) = n := fun t ht =>
    ⟨_, h_step_45346 _ (aux_lem_14688 h (hws t ht))⟩
  have key := eq_of_continuous_lem_12 hf hn
  have e0 : auxDef_12087 τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← h_step_17925]
    exact (h_step_19117 τ₀ h.1).2
  have e1 : auxDef_12087 τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (h_step_19117 τ h_step_52148).2
  simp only [e0, e1] at key
  rw [h_step_45346 τ₀ h, h_step_45346 τ (aux_lem_14688 h hτ)] at key
  exact_mod_cast key.symm

private theorem i_union_mem_of_finset_lem_2 {𝔩 : Lie g} {τ₀ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ₀)
    (𝒳 : Finset (Set (aux_sym_3628 g))) (h_step_15878 : ∀ X ∈ 𝒳, (∃ h_step_24355 τ', aux_sym_5787 h_step_24355 τ' ∧ X = aux_sym_179 h_step_24355 τ') ∧ ¬ aux_sym_179 𝔩 τ₀ ⊆ X)
    {U : Set (aux_sym_3628 g)} (hU : IsOpen U) (aux_sym_8036 : (U ∩ aux_sym_179 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ aux_sym_179 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (aux_sym_3628 g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := aux_sym_8036
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨h_step_24355, τ', hN', rfl⟩, hns⟩ := h_step_15878 _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, h_step_45856, h_step_8494⟩ := aux_sym_8036
    have hfind : ∃ τ₂ ∈ U ∩ aux_sym_179 𝔩 τ₀, τ₂ ∉ aux_sym_179 h_step_24355 τ' := by
      by_cases aux_sym_7472 : τ₁ ∈ aux_sym_179 h_step_24355 τ'
      · have hN1 := aux_lem_14688 h h_step_8494
        have h_step_3412 := aux_lem_14688 hN' aux_sym_7472
        have e1 := aux_eq_lem_5810 h_step_8494
        have e2 := aux_eq_lem_5810 aux_sym_7472
        have hle : ¬ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₁ ≤ aux_sym_4713 h_step_24355 := fun hle => hns (by
          rw [← e1, ← e2]
          exact aux_subset_lem_118 hN1 h_step_3412 hle)
        obtain ⟨τ₂, ⟨aux_sym_3777, aux_sym_4620⟩, hn2⟩ := aux_mem_lem_1903 hN1 h_step_3412 hle hU h_step_45856
        rw [e1] at aux_sym_4620
        rw [e2] at hn2
        exact ⟨τ₂, ⟨aux_sym_3777, aux_sym_4620⟩, hn2⟩
      · exact ⟨τ₁, ⟨h_step_45856, h_step_8494⟩, aux_sym_7472⟩
    obtain ⟨τ₂, ⟨aux_sym_3777, aux_sym_4620⟩, hn2⟩ := hfind
    have aux_sym_446 : τ₂ ∉ closure (aux_sym_179 h_step_24355 τ') := fun hc => hn2 (aux_mem_lem_298 h_step_24355 τ' aux_sym_4620.1 hc)
    obtain ⟨τ, ⟨h_step_34917, aux_sym_8195⟩, h_step_8245⟩ := ih (fun Y hY => h_step_15878 Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨aux_sym_3777, aux_sym_446⟩, aux_sym_4620⟩
    refine ⟨τ, ⟨h_step_34917.1, aux_sym_8195⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact h_step_34917.2 (subset_closure h1)
    · exact h_step_8245 h1

theorem aux_lem_17283 : aux_sym_10759 := by
  intro g 𝔩 τ₀ h
  have aux_sym_6294 : τ₀ ∈ aux_sym_179 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨aux_sym_6294, fun τ hτ => ⟨aux_lem_14688 h hτ, aux_eq_lem_5810 hτ, ?_⟩,
    fun τ hτ hc => aux_mem_lem_298 𝔩 τ₀ hτ hc, fun h_step_24355 h' => ?_, ?_⟩
  · unfold aux_sym_5355
    rw [finrank_eq_lem_69 h hτ]
  · have key : aux_sym_179 𝔩 τ₀ ⊆ aux_sym_179 h_step_24355 τ₀ ↔ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀ ≤ aux_sym_4713 h_step_24355 := by
      refine ⟨fun hsub => ?_, aux_subset_lem_118 h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := aux_mem_lem_1903 h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀ ≤ aux_sym_4713 h_step_24355 ⊓ aux_sym_19 τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (aux_lem_2932 g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (aux_lem_2932 g τ₀ h.1).2.2.2 h_step_24355 h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun h_step_23904 => Subset.antisymm hsub (aux_subset_lem_118 h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO h_step_13602 hfin aux_sym_4336 hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, h_step_8245⟩ := i_union_mem_of_finset_lem_2 h F
      (fun X hX => ⟨aux_sym_4336 X hX, hno X hX⟩) hO ⟨τ₀, h_step_13602, aux_sym_6294⟩
    exact h_step_8245 (hcov hτ)

end aux_sym_9078
