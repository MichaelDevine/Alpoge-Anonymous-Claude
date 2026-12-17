module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix2
public import Proofs.NumberField.NumberFieldMatrixComplexEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixIff
public import Proofs.Weierstrass.WeierstrassLinearMapRingHomEq
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassComplexEq5
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma eq_of_weierstrass_complex_lem_3 {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : weierstrassComplexDef_10 W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    aux_sym_8733 W' Λ u = aux_sym_8733 W' Λ w := by
  have e := eq_of_complex_lem_104 aux_sym_6140 hΛ (u - w) w
  rwa [sub_add_cancel, (iff_of_complex_lem_109 aux_sym_6140 hΛ _).2 h, zero_add] at e

private lemma zmod_eq_of_weierstrass_matrix_lem_2 {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : aux_sym_9908 X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (h_step_42910 : weierstrassComplexDef_10 W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h_step_2093 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (aux_sym_2315 τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * matrixDetComplexDef_48 X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (aux_sym_8733 W₁ Λ₁ z) = aux_sym_8733 W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = aux_sym_8733 W₁ Λ₁ (c₁ * aux_sym_728 p v τ₁))
    (he₂ : ∀ v, e₂ v = aux_sym_8733 W₂ Λ₂ (c₂ * aux_sym_728 p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine eq_of_weierstrass_complex_lem_3 h_step_42910 ((h_step_2093 _).2 ⟨_, zmod_mem_of_prime_lem_3 hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem zmod_exists_of_matrix_ring_hom_lem (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : aux_sym_4971 W ≠ 0)
    (hj' : aux_sym_4971 W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : aux_sym_9908 X (f.τ a) (f.τ b))
    (hgen : ∀ Z, aux_sym_9908 Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := aux_sym_6140
  obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_17 f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have aux_sym_5060 : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨h_step_30799, aux_sym_741, h_step_19756, hca, h_step_7929⟩ := complex_iff_of_ring_hom_lem_3 f hΔ a
  obtain ⟨h_step_5298, aux_sym_3044, h_step_36294, hcb, h_step_1685⟩ := complex_iff_of_ring_hom_lem_3 f hΔ b
  obtain ⟨h_step_51128, ca', h_step_53705, h_step_26302, h_step_25933⟩ := complex_iff_of_ring_hom_lem_3 f hΔ ((s : L →+* L).comp a)
  obtain ⟨h_step_10351, aux_sym_2063, h_step_50759, h_step_44413, h_step_48796⟩ := complex_iff_of_ring_hom_lem_3 f hΔ ((s : L →+* L).comp b)
  obtain ⟨aux_sym_10896, -, h_step_15935⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ a) p h_step_19756 hca h_step_7929
  obtain ⟨aux_sym_8738, -, h_step_42796⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ b) p h_step_36294 hcb h_step_1685
  obtain ⟨ea', -, h_step_54052⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ ((s : L →+* L).comp a)) p h_step_53705 h_step_26302 h_step_25933
  obtain ⟨eb', hbb', h_step_35851⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ ((s : L →+* L).comp b)) p h_step_50759 h_step_44413 h_step_48796
  obtain ⟨h_step_26742, h_step_34576, h_step_49188⟩ := ring_hom_zmod_eq_of_alg_hom_lem_3 f hj hj' hp s a τ hτ' h_step_19756 hca h_step_7929 h_step_53705 h_step_26302
    h_step_25933 (aux_sym_5060 a)
  obtain ⟨h_step_18298, h_step_31990, h_step_43592⟩ := ring_hom_zmod_eq_of_alg_hom_lem_3 f hj hj' hp s b τ hτ' h_step_36294 hcb h_step_1685 h_step_50759 h_step_44413
    h_step_48796 (aux_sym_5060 b)
  have hμ : ∀ ω ∈ (aux_sym_2315 (f.τ a)).lattice, matrixDetComplexDef_48 X (f.τ a) * ω ∈
      (aux_sym_2315 (f.τ b)).lattice := aux_mem_lem_2280 hX
  have h_step_45916 : aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741 ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (aux_ne_zero_lem_525 hX)) hca
  have hβ : ∀ ω ∈ h_step_30799.lattice, aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741 * ω ∈ h_step_5298.lattice := by
    intro ω hω
    obtain ⟨h_step_36316, h_step_46737, rfl⟩ := (h_step_7929 ω).1 hω
    refine (h_step_1685 _).2 ⟨_, hμ h_step_36316 h_step_46737, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := eq_of_weierstrass_complex_lem_12 hF h_step_19756 h_step_36294 hβ
  obtain ⟨h_step_34208, hcomm⟩ :=
    ring_hom_complex_eq_of_weierstrass_lem_5 hF τ (aux_sym_5060 a) (aux_sym_5060 b) h_step_19756 h_step_36294 h_step_53705 h_step_50759 h_step_45916 hβ
  obtain ⟨h_step_17131, h_step_44832⟩ := eq_of_weierstrass_complex_lem_12 hF h_step_53705 h_step_50759 h_step_34208
  have h_step_14121 : ca' * τ (aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741) / aux_sym_2063 ≠ 0 :=
    div_ne_zero (mul_ne_zero h_step_26302 ((map_ne_zero τ).2 h_step_45916)) h_step_44413
  have hμ' : ca' * τ (aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741) / aux_sym_2063 ∈
      aux_decl_480 (aux_sym_2315 (f.τ ((s : L →+* L).comp a))) (aux_sym_2315 (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (aux_sym_2315 (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (aux_sym_2315 (f.τ ((s : L →+* L).comp b))).lattice
    intro h_step_36316 h_step_46737
    obtain ⟨ω₁, hω₁, h1⟩ := (h_step_48796 _).1 (h_step_34208 _ ((h_step_25933 _).2 ⟨h_step_36316, h_step_46737, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff h_step_44413]
    linear_combination h1
  obtain ⟨Z, aux_sym_5944, h_step_1755⟩ := eq_of_complex_lem_385 hμ' h_step_14121
  obtain ⟨k, rfl⟩ := hgen Z aux_sym_5944
  have h_step_10428 := zmod_eq_of_weierstrass_matrix_lem_2 hX h_step_36294 hca hcb h_step_1685 rfl hΨ h_step_15935 h_step_42796
  have hγ : τ (aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741) =
      aux_sym_2063 * matrixDetComplexDef_48 (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [h_step_1755]
    field_simp
  have h_step_30492 := zmod_eq_of_weierstrass_matrix_lem_2 aux_sym_5944 h_step_50759 h_step_26302 h_step_44413 h_step_48796 hγ h_step_44832 h_step_54052 h_step_35851
  have key : ∀ v, eb' ((h_step_18298 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((h_step_26742 • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((h_step_18298 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = auxDef_8265 (τ : ℂ →+* ℂ) (aux_sym_5060 b) (aux_sym_8738 (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [h_step_35851, h_step_42796, h_step_43592]
      _ = auxDef_8265 (τ : ℂ →+* ℂ) (aux_sym_5060 b) (Ψ (aux_sym_10896 v)) := by rw [h_step_10428]
      _ = h_step_17131 (auxDef_8265 (τ : ℂ →+* ℂ) (aux_sym_5060 a) (aux_sym_10896 v)) := hcomm Ψ h_step_17131 hΨ h_step_44832 _
      _ = h_step_17131 (ea' ((h_step_26742 • f.S s a) *ᵥ v)) := by rw [h_step_54052, h_step_15935, h_step_49188]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((h_step_26742 • f.S s a) *ᵥ v)) := h_step_30492 _
  have h_step_47478 : (h_step_18298 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (h_step_26742 • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have h_step_33775 : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have h_step_33393 : h_step_18298 * h_step_18298 = 1 := by rcases h_step_31990 with rfl | rfl <;> simp
  have h_step_36461 : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (h_step_18298 * h_step_26742 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (h_step_18298 * h_step_18298) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [h_step_33393, one_smul]
      _ = h_step_18298 • ((h_step_18298 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = h_step_18298 • ((k • X').map ((↑) : ℤ → ZMod p) * (h_step_26742 • f.S s a)) := by rw [h_step_47478]
      _ = (h_step_18298 * h_step_26742 * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [h_step_33775, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = h_step_18298 * h_step_26742 * k := by
    rcases h_step_34576 with rfl | rfl <;> rcases h_step_31990 with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact h_step_36461⟩

end AuxNs3019.AuxNs273
