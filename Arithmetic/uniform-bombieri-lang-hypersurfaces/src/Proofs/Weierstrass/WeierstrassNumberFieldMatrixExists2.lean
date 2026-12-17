module
public import Proofs.NumberField.NumberFieldMatrixComplexEq2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero3
public import Proofs.Weierstrass.WeierstrassRingHomComplexEq2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassComplexNhdsNe
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem ring_hom_exists_of_alg_hom_lem_2 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, aux_sym_9908 X (f.τ a) (f.τ b)) :
    ∃ X', aux_sym_9908 X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have h_step_45916 := aux_ne_zero_lem_525 hX
  have hβ := aux_mem_lem_2280 hX
  obtain ⟨h_step_30799, aux_sym_741, h_step_19756, hca, h_step_20882⟩ := complex_iff_of_ring_hom_lem_3 f hΔ a
  obtain ⟨h_step_5298, aux_sym_3044, h_step_36294, hcb, h_step_30154⟩ := complex_iff_of_ring_hom_lem_3 f hΔ b
  have h_step_47238 : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : auxDef_13720 (W.map a) (W.map b) f.ι (aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741) := by
    refine ⟨h_step_30799, h_step_5298, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (h_step_20882 z).1 hz
    refine (h_step_30154 _).2 ⟨matrixDetComplexDef_48 X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := ring_hom_eq_lem_17 f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    aux_lem_33084 aux_lem_12242 aux_sym_6140 L (W.map a) (W.map b) f.ι _ σ
      (h_step_47238 a) (h_step_47238 b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, h_step_23900, hc₁, h_step_54603⟩ := complex_iff_of_ring_hom_lem_3 f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, h_step_42910, hc₂, h_step_53982⟩ := complex_iff_of_ring_hom_lem_3 f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    aux_eq_lem_399 (hM₁.1.trans h_step_23900.1.symm) (hM₁.2.trans h_step_23900.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    aux_eq_lem_399 (hM₂.1.trans h_step_42910.1.symm) (hM₂.2.trans h_step_42910.2.symm)
  set α := σ (aux_sym_3044 * matrixDetComplexDef_48 X (f.τ a) / aux_sym_741)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb h_step_45916) hca)
  have hγ : α * c₁ / c₂ ∈ aux_decl_480 (aux_sym_2315 (f.τ ((s : L →+* L).comp a)))
      (aux_sym_2315 (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (h_step_54603 _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', h_step_22505, heq⟩ := (h_step_53982 _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := eq_of_complex_lem_385 hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end AuxNs3019.AuxNs273
