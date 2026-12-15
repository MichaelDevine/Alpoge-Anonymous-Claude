module
public import Proofs.LinearRecurrence.ArtinGaloisNs2960SymbolsMvpolyPolySupp

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem polynomial_rings_le_lem_1810 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_hyp_30444 b')

theorem ConvexMeasurePermNs.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : ConvexMeasurePermNs X' b' P :=
  ⟨h.1.trans hb, h.2.trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩

theorem MatrixLinearNs2674.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : MatrixLinearNs2674 X b q) (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : MatrixLinearNs2674 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_step_hyp_30444 hb⟩

def MatrixLinearStateNs.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X')
    (hb : b ≤ b') : MatrixLinearStateNs X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb),
    fun i j => (S.inv.2.2.2 i j).trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩
  scale := S.scale
  prop_fld_222 := ⟨S.prop_fld_222.1, S.prop_fld_222.2.trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩
  eqn := S.eqn
  prop_fld_488 := fun i => ⟨(S.prop_fld_488 i).1, (S.prop_fld_488 i).2.1.mono hX h_step_hyp_30444 hb, (S.prop_fld_488 i).2.2⟩

theorem polynomial_rings_eq_lem_6968 : IsAbsExistsPred172 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_step_hyp_30444 hb => ⟨S.mono (by omega) h_step_hyp_30444 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_step_hyp_30444 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_step_hyp_30444 hκ, he⟩⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
