module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1572
public import Proofs.CombinatoricsGraph.AbelianHeightsZmod376
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1504
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem matrix_linear_prop_lem_2318 {M d : ℕ} (hM : 0 < M) {G : combinatoricsGraphDef_64 g} (hG : G ∈ submoduleAbsDef_6 g M d) :
    ConvexMeasureNs942 ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (artin_galois_prop_lem_3078 hM (combinatorics_graph_le_lem_2118 g M hF.1)).mono le_top
  | zero => simpa using artin_galois_prop_lem_3114 (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem matrix_linear_eq_lem_6470 {M d : ℕ} (hM : 0 < M) {Γ Γ' : MatrixLinearNs1210 g M}
    (h : Γ.zmodDef_376 = Γ'.zmodDef_376) {G : combinatoricsGraphDef_64 g} (hG : G ∈ submoduleAbsDef_6 g M d) : Γ.matrixLinearDef_40 G = Γ'.matrixLinearDef_40 G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact MatrixLinearNs1210.combinatorics_graph_eq_lem_962 hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem matrix_linear_eq_lem_3526 {M d : ℕ} (Γ : MatrixLinearNs1210 g M) :
    ∃ L : submoduleAbsDef_6 g M d →ₗ[ℂ] submoduleAbsDef_6 g M d,
      ∀ G F : submoduleAbsDef_6 g M d, Γ.matrixLinearDef_40 (G : combinatoricsGraphDef_64 g) = F → L F = G := by
  set P : submoduleAbsDef_6 g M d →ₗ[ℂ] combinatoricsGraphDef_64 g := Γ.matrixLinearDef_40.toLinearMap ∘ₗ (submoduleAbsDef_6 g M d).subtype
  have hP : Function.Injective P := Γ.inj_eq_lem_470.comp Subtype.val_injective
  let p : Submodule ℂ (submoduleAbsDef_6 g M d) := (LinearMap.range P).comap (submoduleAbsDef_6 g M d).subtype
  let f : p →ₗ[ℂ] submoduleAbsDef_6 g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((submoduleAbsDef_6 g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F h_le_hyp_14450 => ?_⟩
  have hF : F ∈ p := ⟨G, h_le_hyp_14450⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, h_le_hyp_14450]

private theorem abs_le_lem_2326 {m : matrixDef_580 g → ℤ} (hm : ArtinGaloisNs900 m)
    (p : matrixDef_580 g) : |m p| ≤ sumDef_322 m := by
  have hdiag : ∀ j, 0 ≤ m (artinGaloisDef_1484 j) := fun j => by
    have h := hm (artinGaloisDef_1484 j)
    change 2 * |m (artinGaloisDef_1484 j)| ≤ m (artinGaloisDef_1484 j) + m (artinGaloisDef_1484 j) at h
    linarith [abs_nonneg (m (artinGaloisDef_1484 j)), le_abs_self (m (artinGaloisDef_1484 j))]
  have hle : ∀ j, m (artinGaloisDef_1484 j) ≤ sumDef_322 m := fun j =>
    Finset.single_le_sum (f := fun k => m (artinGaloisDef_1484 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem finrank_card_le_lem_16 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (submoduleAbsDef_6 g M d) ∧
      Module.finrank ℂ (submoduleAbsDef_6 g M d) ≤ C * (d + 1) ^ Fintype.card (matrixDef_580 g) := by
  classical
  have prop_fld_1538 : 0 < M := hL.nat_deg_exists_lem_2
  obtain ⟨C, hC⟩ := matrix_linear_eq_zero_lem_818 hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (CoreArithmeticNs3768 g M) × (CoreArithmeticNs3768 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (matrixDef_580 g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have h_step_hyp_9506 : ∀ k : K, ∃ L : submoduleAbsDef_6 g M d →ₗ[ℂ] submoduleAbsDef_6 g M d, ∀ Γ : MatrixLinearNs1210 g M, Γ.zmodDef_376 = k →
      ∀ G F : submoduleAbsDef_6 g M d, Γ.matrixLinearDef_40 (G : combinatoricsGraphDef_64 g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : MatrixLinearNs1210 g M, Γ.zmodDef_376 = k
    · obtain ⟨h_step_hyp_57172, h_step_hyp_49778⟩ := hk
      obtain ⟨L, hL⟩ := matrix_linear_eq_lem_3526 (d := d) h_step_hyp_57172
      refine ⟨L, fun Γ hΓ G F h_le_hyp_14450 => hL G F ?_⟩
      rw [matrix_linear_eq_lem_6470 prop_fld_1538 (h_step_hyp_49778.trans hΓ.symm) G.2, h_le_hyp_14450]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L h_step_hyp_9506 using h_step_hyp_9506
  let ι := K × (matrixDef_580 g → Set.Icc (-(T : ℤ)) T)
  let Φ : submoduleAbsDef_6 g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    matrixLinearDef_1414 M d (fun p => (i.2 p : ℤ)) ∘ₗ (submoduleAbsDef_6 g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG h_le_hyp_14450 m hm => ?_
    by_cases hadm : ArtinGaloisNs900 m
    · have matrix_linear_mem_lem_1702 : sumDef_322 m ≤ (T : ℤ) := by
        have h1 : (sumDef_322 m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have prod_prop_lem : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((abs_le_lem_2326 hadm p).trans matrix_linear_mem_lem_1702)
      have h_eq_hyp_4060 : L Γ.zmodDef_376 F = ⟨G, hG⟩ := h_step_hyp_9506 _ Γ rfl ⟨G, hG⟩ F h_le_hyp_14450
      have h0 := congr_fun hF (Γ.zmodDef_376, fun p => ⟨m p, prod_prop_lem p⟩)
      simpa [Φ, h_eq_hyp_4060] using h0
    · exact (matrix_linear_prop_lem_2318 prop_fld_1538 hG).convex_measure_eq_zero_lem_726 prop_fld_1538 d hadm
  have : FiniteDimensional ℂ (submoduleAbsDef_6 g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have h_card_eq_hyp_50 : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, h_card_eq_hyp_50, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (submoduleAbsDef_6 g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem finrank_card_le_lem_42 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (submoduleAbsDef_6 g M d) ∧
      Module.finrank ℂ (submoduleAbsDef_6 g M d) ≤ C * (d + 1) ^ Fintype.card (matrixDef_580 g) := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 => finrank_card_le_lem_16 (h_step_hyp_8892 M hM prop_fld_1538 h4)⟩

end Arithmetic2.AbelianHeights
