module
public import Proofs.MvPolynomial.MvpolyMatrixDet37

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open aux_sym_5167.One

namespace AuxNs4422
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem aux_lem_25841 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem aux_eq_lem_4395 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    aux_sym_14 (M.map f) τ i l = f (aux_sym_14 M τ i l) :=
  aux_lem_25841 f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AuxStruct121 σ s s' r)
  (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem aux_lem_21654 : κ.aux_sym_4531 (z.map f) = (κ.aux_sym_4531 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [AuxStruct121.aux_sym_4531, AuxNs4590.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem aux_eq_lem_9997 (i : Fin (s + r + 1)) : κ.auxDef_116 (z.map f) i = f (κ.auxDef_116 z i) := by
  unfold AuxStruct121.auxDef_116
  rw [aux_lem_21654, aux_lem_25841]

omit [Fintype σ] [DecidableEq σ] in
theorem aux_eq_lem_9280 : κ.aux_sym_363 (z.map f) = f (κ.aux_sym_363 z) := by
  unfold AuxStruct121.aux_sym_363
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem aux_sym_1708 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_lem_29 (a : Fin r') : (Matrix.of fun l' => Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [AuxNs4590.map]

end AuxNs4422

open AuxNs4422 in
theorem aux_lem_11414 : AuxNs4422 := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨aux_eq_lem_9997 f κ z, aux_eq_lem_9280 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [AuxStruct121.aux_sym_201, aux_sym_1708, aux_eq_lem_9997, aux_eq_lem_9280, aux_lem_21654, aux_eq_lem_4395, matrix_lem_29, aux_lem_25841, apply_ite f, map_ofNat]
  · simp [AuxStruct121.aux_sym_5421, aux_sym_1708, aux_eq_lem_9997, map_prod]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
