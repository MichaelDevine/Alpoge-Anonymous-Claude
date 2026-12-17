module
public import Proofs.Derivation.DerivationMvpolyAlgHom5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

theorem aux_lem_17972 : AuxNs2311 := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.aux_sym_3628 k)
  obtain ⟨ht, M, c, hhom, h_step_3470, h_step_13865⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, h_step_25479⟩ := hL k r ι ρ T
  let ω : AuxNs3590 ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      aux_sym_931 := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (h_step_3470 a b)
        simp [auxDef_5937, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← AuxNs2311.aeval_sum_eq_of_mvpoly_lem_4 (hhom a b) (h_step_3470 a b) hb,
          ← AuxNs2311.aeval_sum_eq_of_mvpoly_lem_4 (hhom a b') (h_step_3470 a b') hb']
        exact AuxNs2311.aux_sym_229 T hρ hT h_step_13865 hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.aux_sym_3628 L ≃ ω.AuxStruct13 L := fun L _ _ =>
    AuxNs2311.auxDef_8654 T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.aux_sym_3628 L) x, (E L P).AuxNs346 x ↔ T.AuxNs346 P x := fun L _ _ P x =>
    AuxNs2311.aux_iff_lem_1645 T hρ hΛ hT P x
  have h_step_42058 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.AuxStruct13 L) x, P.AuxNs346 x → T.AuxNs346 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.aux_sym_3628 L) (b : Fin (r + 1)) x, T.AuxNs346 P x → ω.auxDef_5983 b x →
      T.aux_sym_6738 P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using AuxNs5725.aux_lem_9597 T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.AuxStruct13 L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.AuxStruct13 L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.AuxNs4382 :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (h_step_25479 L _ _ x y (h_step_42058 L P x hP) (h_step_42058 L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((h_step_25479 L _ _ x y (h_step_42058 L P x hP) (h_step_42058 L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ aux_sym_2174 hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact AuxNs2311.aux_lem_11405 T h0 ht h_step_13865 (hat L _ o₁ x (h_step_42058 L P x hP) h₁) (hat L _ o₂ y (h_step_42058 L Q y hQ) h₂)
          (hat L _ aux_sym_2174 z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.aux_sym_4273 (hT b) hx.2.1 hx.2.2
    exact AuxNs2311.aux_eq_zero_lem_433 T h0 h_step_13865 hP D hD l
  · exact hC k r ι ρ T o e c h0 ht h_step_13865 L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end AuxNs3019.AuxNs3294
