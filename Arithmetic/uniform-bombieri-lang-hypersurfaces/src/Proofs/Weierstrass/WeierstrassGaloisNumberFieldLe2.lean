module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe9
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField14
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField13

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem le_of_weierstrass_number_field_lem_3 {B : ℕ → ℕ} (hB : weierstrassNumberFieldFinrankDef_71 B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : weierstrassRingHomComplexDef_3 W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ auxDef_4766 W} (he : weierstrassZmodDef_3 W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (aux_sym_10531 he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := galois_intermediate_field_le_of_weierstrass_lem he
  have h_step_39188 : E.fixingSubgroup ≤ H.comap (aux_sym_10531 he) := fun σ hσ => by
    have h1 : aux_sym_10531 he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', h_step_13967, h_step_25708, h_step_21202⟩ := galois_intermediate_field_le_of_alg_hom_lem E _ h_step_39188
  have h_step_40064 : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime h_step_40064 aux_sym_6589
  have hstab : ∀ σ ∈ F'.fixingSubgroup, aux_sym_5431 W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (h_step_21202 hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [matrix_zmod_eq_of_alg_hom_lem_2 he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := le_of_weierstrass_galois_lem_5 hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ h_step_25708) hm)
  rwa [hT] at key

end AuxNs3019.AuxNs273
