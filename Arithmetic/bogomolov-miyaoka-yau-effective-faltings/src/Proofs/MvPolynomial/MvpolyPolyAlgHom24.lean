import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486

open aux_sym_5167.AuxNs6291

theorem alg_hom_aeval_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) (Q : aux_sym_9762 k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.aux_decl_218 0 (v i)) (aux_sym_6589 : ∀ i, Q.aux_decl_218 m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.aux_decl_218 m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.aux_sym_3120 k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.aux_sym_3120 k F Q m _ _ ?_ ?_
    · simpa using Q.aux_sym_1014 hL.aux_sym_7194 hg (hreg i)
    · simpa using Q.aux_sym_1014 hL.aux_sym_7194 (Q.aux_sym_1816 hL.fld_124 _) (aux_sym_6589 i)

theorem aeval_lem_66 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) (Q : aux_sym_9762 k F) (v : Fin 2 → F) (hreg : ∀ i, Q.aux_decl_218 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.aux_decl_218 0 (MvPolynomial.aeval v g) := by
  have h := alg_hom_aeval_lem_6 hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.aux_sym_3120 k F Q 0 _ _ h (Q.aux_sym_1816 hL.fld_124 _)

noncomputable def mvpolyPolyAevalDef_13 {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486
