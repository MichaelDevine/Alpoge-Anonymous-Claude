import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.NumberField.NumberFieldPadicFinrankLe
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module Additive NumberField
open aux_sym_5167.aux_sym_6953 (AuxNs6036)

theorem aux_sym_9380.aux_sym_35 {K : aux_decl_563} {A : AuxNs6036 K} (g : AuxNs181 K) (P : aux_sym_3085.AuxNs243 A) : g • up A P = up A P := AuxNs372.aux_sym_3628.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AuxNs372.ring_hom_alg_hom_eq_lem_40])

theorem aux_sym_8494 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (aux_sym_3907 : aux_sym_3085.algHomDef_153) (aux_sym_729 : aux_sym_3085.ringHomDef_59) (aux_sym_8060 : aux_sym_3085.auxDef_2992) (aux_sym_1184 : aux_sym_3085.auxDef_13933) (aux_sym_7358 : aux_sym_3085.auxDef_12607) (ind : aux_sym_3085.auxDef_3543) (aux_sym_951 : aux_sym_3085.matrixComplexDef_176) (gen : aux_sym_3085.aux_sym_8992)
    (aux_sym_8571 : aux_sym_3085.auxDef_13442) (rat : aux_sym_3085.auxDef_4220) : aux_sym_3085.finrankIdealLogDef_8 := by
  intro K _ A m c s hA t H t0 ge aux_sym_7230
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := aux_sym_8060 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355
  have aux_sym_5355 := aux_sym_8571 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, aux_sym_7858, -⟩ := aux_sym_7358 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨aux_sym_7635, aux_sym_4725, -, aux_sym_6145, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, aux_sym_10146, -⟩ := (aux_sym_1184 K A m c).2.2 s.y s.emb.aux_sym_1184
  obtain ⟨N, aux_sym_3759, aux_sym_9989, hN⟩ := aux_sym_3907 _ T _ s.k _ _ x _ τ aux_sym_5355 K (AuxStruct92 A) (fun γ => DistribMulAction.toAddEquiv (AuxStruct92 A) (aux_sym_7594 le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.aux_decl_273 P ≤ t}) (17 * t) H (aux_sym_6145 aux_sym_7858) (mul_nonneg (by norm_num) t0) aux_sym_7230 (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 aux_sym_7635 (e1 4).2 P
      have hP' : c.aux_decl_273 P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => aux_sym_9380.aux_sym_35 _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := aux_sym_9380.aux_sym_9687 K N aux_sym_3759
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := aux_sym_9380.aux_sym_734 e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : aux_decl_845 A) (b : AuxStruct92 A) (n' : ℕ), IsMonHom f ∧ b ∈ aux_decl_224 s.y (AddSubgroup.closure (up A '' {P | c.aux_decl_273 P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, aux_sym_7594 le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, aux_sym_8407, aux_sym_6691, aux_sym_5404, rfl⟩ := h
        have aux_sym_9087 : aux_sym_7594 le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 aux_sym_6691) aux_sym_5404
          (((aux_sym_729 (AuxStruct92 A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (AuxStruct92 A) (aux_sym_7594 le_rfl σ)) (fun a => ⟨c1 a, (aux_sym_5355.ext L hL).ne _⟩) c2 aux_sym_4725
            (aux_sym_10146 (aux_sym_7594 le_rfl σ))).1 _).2 aux_sym_8407)
        rw [← (aux_sym_951 K A m c s f f1).2.1, aux_sym_9087]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact aux_sym_9380.aux_sym_373 _ _ _ _ _ finrank_pos s.fd.2 (aux_sym_7488.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (aux_sym_7488.2.1 5 _))
      ((aux_sym_7488.2.2.1 5 _ _ le_rfl).trans ((aux_sym_7488.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (aux_sym_9380.aux_sym_1197 A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (aux_sym_7230 0 Fin.elim0)) t0 aux_sym_9989 s2

end aux_sym_3085.P
