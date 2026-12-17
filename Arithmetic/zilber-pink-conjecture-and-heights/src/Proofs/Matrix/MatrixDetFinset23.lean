import Proofs.MvPolynomial.MvpolyPolyFinset31
import Proofs.MvPolynomial.MvpolyMatrixDet214
import Proofs.Matrix.MatrixTraceSubmoduleLe5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs3076.Q
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_3620 (aux_sym_6058 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem aux_lem_7544 (h : aux_sym_4554 B q) : aux_sym_4554 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem prod_of_finset_lem_4 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, aux_sym_4554 B (f i)) : aux_sym_4554 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact aux_lem_19297 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : aux_sym_6058 R) (l : Fintype.card κ ≤ R) (h : AuxNs643 j R M)
include g l h
theorem det_lem_50 : aux_sym_3383 (j + 5) R M.det := by
  rw [det_apply]
  refine aux_sym_3383.aux_sym_39 g (Fintype.card_perm (α := κ) ▸ (Le.aux_decl_256 l).aux_lem_357) fun σ => ?_
  have : aux_sym_3383 (j + 2) R (∏ i, M (σ i) i) := ⟨_, prod_of_finset_lem_4 _ fun i => (h _ i).aux_sym_249 g, Le.pow (fun _ => le_rfl) (.aux_decl_256 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.aux_sym_191
theorem aux_lem_736 : AuxNs643 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine AuxNs643.smul ((det_lem_50 g l h).imp fun _ a => ⟨aux_lem_7544 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_lem_50 g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [aux_sym_3383.aux_sym_62, aux_sym_3383.aux_lem_591 False aux_sym_3383.aux_sym_62, h u v]
end
theorem aux_sym_378 : aux_sym_6671.aux_sym_532.matrixCardDef_3 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := aux_decl_248 A
  have m : ∀ j, AuxNs643 j R (A.submatrix id f) := fun j x y => .aux_decl_256 (h _ _) le_rfl
  have t : ∀ j, AuxNs643 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => aux_sym_3383.aux_sym_302 (k := 0) g (AuxNs643.mul g (l.trans lb) (AuxNs643.mul g (l.trans lb) (fun x y => AuxNs643.aux_sym_62 x (f y))
    (aux_lem_736 g (l.trans lb) (AuxNs643.mul g la (t 0) (m 0)))) (t _) x y)⟩
end aux_sym_4729.B.AuxNs3076.Q
