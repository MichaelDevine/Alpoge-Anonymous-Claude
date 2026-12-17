import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Matrix.MatrixLinearMapComplexNeZero
import Proofs.Galois.GaloisIntermediateFieldMatrixEq
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry aux_sym_3085 aux_sym_3085.P.AuxNs709
theorem aux_sym_3085.P.AuxNs709.aux_decl_371 {K : aux_decl_563} (A : aux_sym_5167.aux_sym_6953.AuxNs6036 K) {k : aux_sym_789} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : aux_sym_3085.AuxNs243 A) : aux_sym_7594 l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((aux_sym_7594 l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AuxNs372.ring_hom_alg_hom_eq_lem_40]
  exact AuxNs372.aux_sym_3628.ext ((reassoc_of% e) (AuxNs372.aux_sym_3628.aux_decl_92 (A := aux_sym_7835 A) (i := RingHom.id K) P))
theorem aux_sym_3085.P.aux_sym_138 (aux_sym_1184 : aux_sym_3085.auxDef_13933) (aux_sym_729 : aux_sym_3085.ringHomDef_59) (aux_sym_685 : aux_sym_3085.auxDef_4336) (aux_sym_6944 : aux_sym_3085.auxDef_12274) (ind : aux_sym_3085.auxDef_3543) (mon : aux_sym_3085.auxDef_11167) (can : aux_sym_3085.auxDef_11640) : aux_sym_3085.auxDef_4220 := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.aux_sym_1139 P
    obtain ⟨b, v⟩ := aux_sym_625 s.aux_sym_5355.sg.2 (N.mulVec z)
    exact (aux_sym_1323 N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨aux_sym_2778, y2, h_step_28263, -⟩ := (aux_sym_1184 K A m c).2.2 s.y s.emb.aux_sym_1184
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.aux_sym_5355.sg.aux_ne_zero_lem_1108 (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (aux_sym_685 _ _ _ _ _ _ s.aux_sym_5355 T x τ ρ p).2.1
  refine aux_sym_35 (x0 _) fun γ => ?_
  have := (aux_sym_729 _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (aux_sym_7594 s.le γ)) (fun a => ⟨aux_sym_2778 a, x0 _⟩) y2 aux_sym_1492 (h_step_28263 (aux_sym_7594 s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.aux_sym_8675.aux_sym_1139 _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (aux_sym_7594 s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.aux_sym_8675.aux_sym_1139 a o
    have e' : aux_sym_7594 s.le γ • s.π a = s.π a' := e.symm
    show aux_sym_5591 (x (F ψ (aux_sym_7594 s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', aux_sym_4257, aux_sym_4257]
    exact aux_decl_49 γ.toRingEquiv (d _) (aux_sym_6944 K A m c s ψ h γ a a' e') (d _)) (up A P)
  change aux_sym_5591 (x (F ψ (aux_sym_7594 s.le γ • up A P))) _ at this
  rw [aux_decl_371] at this
  exact this
