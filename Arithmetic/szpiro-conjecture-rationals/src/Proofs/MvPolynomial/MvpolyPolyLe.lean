module
public import Proofs.Galois.GaloisNumberFieldMvpoly3

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_le_lem_9889 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_26865 b')

theorem aux_sym_270.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X') (hb : b ≤ b') : aux_sym_270 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (aux_le_lem_9889 hX h_step_26865 hb)⟩

theorem AuxNs6277.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs6277 X b q) (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hb : b ≤ b') : AuxNs6277 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_step_26865 hb⟩

def AuxNs343.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : AuxNs343 X b s r a) (hX : 1 ≤ X) (h_step_26865 : X ≤ X')
    (hb : b ≤ b') : AuxNs343 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (aux_le_lem_9889 hX h_step_26865 hb),
    fun i j => (S.inv.2.2.2 i j).trans (aux_le_lem_9889 hX h_step_26865 hb)⟩
  scale := S.scale
  fld_286 := ⟨S.fld_286.1, S.fld_286.2.trans (aux_le_lem_9889 hX h_step_26865 hb)⟩
  eqn := S.eqn
  poly_fld_5 := fun i => ⟨(S.poly_fld_5 i).1, (S.poly_fld_5 i).2.1.mono hX h_step_26865 hb, (S.poly_fld_5 i).2.2⟩

theorem aux_lem_31361 : auxDef_6122 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_step_26865 hb => ⟨S.mono (by omega) h_step_26865 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_step_26865 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_step_26865 hκ, he⟩⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
