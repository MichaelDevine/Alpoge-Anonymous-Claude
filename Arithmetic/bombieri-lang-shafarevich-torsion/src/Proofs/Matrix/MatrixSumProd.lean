import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Topology.RingHomComplexContinuousNeZero
import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixRingHomComplex4
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_685 : aux_sym_3085.auxDef_4336 := by
  intro h e W c ε θ aux_sym_5355 T _ x τ ρ P
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_3085.P.RingHomComplexNs.aux_sym_216 e (F := AuxNs2092.K.aux_sym_317 4 W)
    (continuous_pi fun b => (AuxNs2092.K.aux_sym_8435.continuous_lem_6 (AuxNs2092.K.aux_sym_8435.aux_sym_79 aux_sym_5355.sg (AuxNs2092.K.aux_sym_4990.aux_sym_5811 aux_sym_5355.sg) (AuxNs2092.K.aux_sym_283 b))).comp (continuous_const_smul _)) (aux_sym_2950.T.aux_lem_33308 aux_sym_5355.sg).ne (r := aux_sym_1701.aux_sym_152)
    (aux_sym_3085.P.RingHomComplexNs.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := aux_sym_2950.T.aux_sym_4814.inj aux_sym_5355.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := aux_sym_1701.aux_sym_10744 4 ε θ) (c := c) fun a => funext (aux_sym_4240.aux_sym_2264.aux_eq_lem_931 aux_sym_5355 a)
  have k : ∀ (L : aux_sym_3085.aux_sym_4778 (AuxNs2092.K.aux_sym_6119 (Fin h) 4)) y y', aux_sym_3085.aux_decl_3 L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [aux_sym_3085.aux_decl_3, Matrix.mulVec, dotProduct, aux_sym_3085.aux_sym_4751, aux_sym_3085.aux_sym_176]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨aux_sym_6438, fun a b => ?_⟩⟩
  rw [k]
  exact aux_sym_6135 L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
