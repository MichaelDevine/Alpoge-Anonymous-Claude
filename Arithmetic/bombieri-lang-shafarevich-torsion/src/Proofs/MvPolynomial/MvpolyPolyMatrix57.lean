import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe

set_option autoImplicit false
namespace AuxNs6005.AuxNs1895
open MvPolynomial Matrix AuxNs3482
open Fintype (card)
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_decl_967 : detAlgHomCardDef := fun Ω L τ ι ι' _ _ _ _ _ _ _ y v h => by
  classical
  obtain ⟨r, σ, α, c, s, d, X⟩ := det_alg_hom_ne_zero_lem h v
  refine ⟨r, σ, α, c, s, d, fun i n => ?_⟩
  obtain ⟨x, e⟩ := X i n
  exact ⟨U c i x, (aux_eq_lem_8805 n).trans (by simp), fun i' p q => (aux_eq_lem_8805 p).trans (by simp [q]), fun a => (sum_eq_lem_224 _).trans (e a)⟩

theorem aux_decl_255 (al : auxDef_9491) (aux_sym_7971 : auxDef_9092) : auxDef_3462 := by
  intro k Ω L β τ τ' ι ι' V _ _ _ _ _ _ _ _ _ _ _ _ _ _ g b S y v φ t fb aux_sym_6865 ⟨u, u0, aux_sym_5270⟩
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain e | ⟨⟨a₀⟩⟩ := isEmpty_or_nonempty ι'
  · obtain ⟨l, n⟩ : ∃ l, φ (Pi.single l 1) ≠ 0 := by
      by_contra! n
      exact u0 (by rw [(Pi.basisFun Ω ι).ext (f₁ := φ) (f₂ := 0) fun l => by rw [Pi.basisFun_apply]; exact n l]; rfl)
    refine ⟨_, n, e.elim, fun l' => ⟨if l' = l then 1 else 0, ?_⟩⟩
    rw [Pi.single_apply]
    split_ifs <;> simp
  have I := aux_sym_294 t (fun l => (fb.2.2 l).imp fun _ h => ⟨h.1, h.2.2⟩) (aux_sym_6865 a₀).1
  obtain ⟨r, ψ, α, c, i, x, aux_sym_7974, sh, n, aux_sym_5336, d, cr⟩ := det_alg_hom_ne_zero_of_linear_map_lem I v φ u0 aux_sym_5270
  have c1 := (aux_sym_6865 a₀).2.1
  have r1 : r ≤ card ι := by simpa using Fintype.card_le_of_embedding c
  have c2 : card (Fin r × ι) ≤ g * g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have F : aux_sym_9203 k (g + g * g + 1) (Sum.elim (algebraMap Ω (AlgebraicClosure L) ∘ b ∘ S) (algebraMap L _ ∘ y))
      fun p : Fin r × ι => ψ p.1 (v (α p.1) p.2) := by
    refine ⟨?_, by omega, fun p => ?_⟩
    · convert (aux_sym_6865 a₀).1.map' (f := IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (algebraMap L _).injective using 1
      exact funext (Sum.rec (fun _ => IsScalarTower.algebraMap_apply Ω L _ _) fun _ => rfl)
    obtain ⟨P, p0, dg, e⟩ := (aux_sym_6865 (α p.1)).2.2 p.2
    obtain ⟨Q, q0, dq, e'⟩ := shift (y' := Sum.elim (algebraMap Ω (AlgebraicClosure L) ∘ b ∘ S) (algebraMap L _ ∘ y))
      ((ψ p.1).restrictScalars k) (Sum.rec (fun _ => ⟨0, ((ψ p.1).commutes _).trans (by simp)⟩) (sh p.1)) p0 e
    exact ⟨Q, q0, dq.trans (dg.trans (by omega)), e'⟩
  have D : ∀ f : Fin r → ι, aeval (fun p : Fin r × ι => ψ p.1 (v (α p.1) p.2)) (of fun j j' => (X (j, f j') : MvPolynomial _ k)).det =
      (of fun j j' => ψ j (v (α j) (f j'))).det := fun f => (AlgHom.map_det _ _).trans (congrArg det (Matrix.ext fun _ _ => aeval_X _ _))
  have g1 : g ≤ T 8 (g + g * g + 1) := aux_sym_8093 8
  have Q : ∀ l, auxDef_9635 k (T 20 (T 8 (g + g * g + 1))) b (x l) := fun l => by
    obtain ⟨P, p, dg, e⟩ := (al k _ _ _ _ _ _ F).1 (.C (of fun j j' => X (j, c j')).det * .X +
      .C (of fun j j' => X (j, Function.update c l i j')).det) (algebraMap Ω _ (x l)) (Polynomial.natDegree_linear_le.trans (by omega))
      (fun m => by
        have := fun f => (aux_sym_4684 (Ω := k) (ι := Fin r × ι) f).trans (show r ≤ g + g * g + 1 by omega)
        rcases m with _ | _ | m <;> simp [this, Polynomial.coeff_X])
      (fun z => d (by simpa [D] using congrArg (·.coeff 1) z)) (by simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, D] using cr l)
    exact aux_sym_7971 k Ω τ β _ _ b ⟨fb.1, fb.2.1.trans g1, fun l => (fb.2.2 l).imp fun _ h => ⟨h.1, h.2.1.trans g1, h.2.2⟩⟩
      (Set.range_comp_subset_range S b) _ (t ▸ trivial) ((spec (I.map' (f := IsScalarTower.toAlgHom Ω L (AlgebraicClosure L))
        (algebraMap L _).injective) p e).imp fun _ h => ⟨h.1, h.2.1.trans dg, h.2.2⟩)
  obtain ⟨s, s0, P⟩ := aux_sym_713 (k := k) (b := b) (u := U c i x) (G := T 20 (T 8 (g + g * g + 1))) fun l => by
    obtain ⟨l, rfl⟩ | m := em (l ∈ Set.range c)
    · rw [aux_eq_lem_14949 aux_sym_7974]; exact Q l
    · refine ⟨if l = i then 1 else 0, 1, ?_⟩
      rw [aux_eq_lem_8805 m]
      split_ifs <;> simp
  have a : ∀ j, Le j (T 0 g) g := fun _ => .aux_decl_256 (aux_le_lem_4708 0 g)
  have g2 : T 20 (T 8 (g + g * g + 1)) ≤ T 33 g := aux_le_lem_10082 (k := 12) (aux_le_lem_10082 (k := 3) (aux_decl_769 3 0 (((a 1).add ((a 0).mul (a 0))).add .aux_sym_373)))
  refine ⟨s • U c i x, by rw [map_smul]; exact smul_ne_zero s0 n, fun a => ?_, fun l => (P l).imp fun _ h => ⟨h.1.trans
    (aux_decl_769 2 33 ((Le.aux_decl_256 g2).add ((Le.aux_decl_256 (aux_sym_8093 33)).mul (.aux_decl_256 g2)))), h.2⟩⟩
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, aux_sym_5336, smul_zero]

end AuxNs6005.AuxNs1895
