module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq5

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem det_le_of_matrix_finrank_lem {B : ℕ → ℕ} (hB : weierstrassNumberFieldFinrankDef_71 B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (aux_sym_7610 : weierstrassRingHomComplexDef_3 W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_36059 : aux_sym_9908 X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, aux_sym_9908 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, h_step_26621, hstab⟩ := det_ring_hom_eq_of_matrix_lem f hΔ a b h_step_36059 hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast h_step_26621 ▸ hlt
  set aux_sym_5717 : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set aux_sym_7932 : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := aux_sym_5717 ⊔ aux_sym_7932
  have h_step_11608 : ∀ y, a y ∈ K := fun y => le_sup_left (a := aux_sym_5717) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_step_33645 : ∀ y, b y ∈ K := fun y => le_sup_right (b := aux_sym_7932) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_step_8017 : finrank ℚ aux_sym_5717 = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have h_step_33835 : finrank ℚ aux_sym_7932 = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have aux_sym_8921 : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le aux_sym_5717 aux_sym_7932).trans ?_
    rw [h_step_8017, h_step_33835]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K h_step_11608
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := le_of_finrank_ring_hom_lem_3 hB hΔ aux_sym_7610 (f.ι.comp a) f' κ hf aux_sym_8921 P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, h_step_11608 y⟩) (fun y => hτ ⟨b y, h_step_33645 y⟩)
  rw [← h_step_26621]
  exact_mod_cast hbound

end AuxNs3019.AuxNs273
