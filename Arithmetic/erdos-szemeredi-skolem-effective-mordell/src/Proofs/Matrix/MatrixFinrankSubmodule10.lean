module
public import Proofs.Matrix.MatrixSubmoduleSubfield
public import Proofs.Matrix.MatrixAlgHomZmod
public import Proofs.Derivation.DerivationMatrixRingHom2
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_lem_30193 {M d : ℕ} (hM : 0 < M) {G : aux_sym_765 g} (hG : G ∈ submoduleDef_18 g M d) :
    AuxNs3064 ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (aux_lem_32849 hM (aux_le_lem_7236 g M hF.1)).mono le_top
  | zero => simpa using alg_hom_complex_of_subfield_lem (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem aux_eq_lem_7577 {M d : ℕ} (hM : 0 < M) {Γ Γ' : AuxStruct158 g M}
    (h : Γ.zmodDef_276 = Γ'.zmodDef_276) {G : aux_sym_765 g} (hG : G ∈ submoduleDef_18 g M d) : Γ.aux_decl_258 G = Γ'.aux_decl_258 G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact AuxStruct158.aux_eq_lem_2970 hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem linear_map_complex_eq_lem_2 {M d : ℕ} (Γ : AuxStruct158 g M) :
    ∃ L : submoduleDef_18 g M d →ₗ[ℂ] submoduleDef_18 g M d,
      ∀ G F : submoduleDef_18 g M d, Γ.aux_decl_258 (G : aux_sym_765 g) = F → L F = G := by
  set P : submoduleDef_18 g M d →ₗ[ℂ] aux_sym_765 g := Γ.aux_decl_258.toLinearMap ∘ₗ (submoduleDef_18 g M d).subtype
  have hP : Function.Injective P := Γ.aux_injective_lem_330.comp Subtype.val_injective
  let p : Submodule ℂ (submoduleDef_18 g M d) := (LinearMap.range P).comap (submoduleDef_18 g M d).subtype
  let f : p →ₗ[ℂ] submoduleDef_18 g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((submoduleDef_18 g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F h_step_52251 => ?_⟩
  have hF : F ∈ p := ⟨G, h_step_52251⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, h_step_52251]

private theorem aux_le_lem_10124 {m : auxDef_8359 g → ℤ} (hm : AuxNs2141 m)
    (p : auxDef_8359 g) : |m p| ≤ aux_sym_5547 m := by
  have hdiag : ∀ j, 0 ≤ m (auxDef_12882 j) := fun j => by
    have h := hm (auxDef_12882 j)
    change 2 * |m (auxDef_12882 j)| ≤ m (auxDef_12882 j) + m (auxDef_12882 j) at h
    linarith [abs_nonneg (m (auxDef_12882 j)), le_abs_self (m (auxDef_12882 j))]
  have hle : ∀ j, m (auxDef_12882 j) ≤ aux_sym_5547 m := fun j =>
    Finset.single_le_sum (f := fun k => m (auxDef_12882 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem finrank_complex_le_lem_3 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ Fintype.card (auxDef_8359 g) := by
  classical
  have aux_sym_7333 : 0 < M := hL.aux_sym_233
  obtain ⟨C, hC⟩ := aux_eq_zero_lem_1068 hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (aux_sym_10374 g M) × (aux_sym_10374 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (auxDef_8359 g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have h_step_8352 : ∀ k : K, ∃ L : submoduleDef_18 g M d →ₗ[ℂ] submoduleDef_18 g M d, ∀ Γ : AuxStruct158 g M, Γ.zmodDef_276 = k →
      ∀ G F : submoduleDef_18 g M d, Γ.aux_decl_258 (G : aux_sym_765 g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : AuxStruct158 g M, Γ.zmodDef_276 = k
    · obtain ⟨h_step_50616, h_step_44069⟩ := hk
      obtain ⟨L, hL⟩ := linear_map_complex_eq_lem_2 (d := d) h_step_50616
      refine ⟨L, fun Γ hΓ G F h_step_52251 => hL G F ?_⟩
      rw [aux_eq_lem_7577 aux_sym_7333 (h_step_44069.trans hΓ.symm) G.2, h_step_52251]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L h_step_8352 using h_step_8352
  let ι := K × (auxDef_8359 g → Set.Icc (-(T : ℤ)) T)
  let Φ : submoduleDef_18 g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    measureIntegralLinearMapDef M d (fun p => (i.2 p : ℤ)) ∘ₗ (submoduleDef_18 g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG h_step_52251 m hm => ?_
    by_cases hadm : AuxNs2141 m
    · have aux_sym_6778 : aux_sym_5547 m ≤ (T : ℤ) := by
        have h1 : (aux_sym_5547 m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have aux_sym_903 : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((aux_le_lem_10124 hadm p).trans aux_sym_6778)
      have h_step_22934 : L Γ.zmodDef_276 F = ⟨G, hG⟩ := h_step_8352 _ Γ rfl ⟨G, hG⟩ F h_step_52251
      have h0 := congr_fun hF (Γ.zmodDef_276, fun p => ⟨m p, aux_sym_903 p⟩)
      simpa [Φ, h_step_22934] using h0
    · exact (aux_lem_30193 aux_sym_7333 hG).eq_zero_of_subfield_complex_lem aux_sym_7333 d hadm
  have : FiniteDimensional ℂ (submoduleDef_18 g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have h_step_32804 : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, h_step_32804, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (submoduleDef_18 g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem finrank_complex_le_lem_9 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ Fintype.card (auxDef_8359 g) := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => finrank_complex_le_lem_3 (h_step_7816 M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
