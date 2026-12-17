module
public import Proofs.MvPolynomial.MvpolyFinsetAeval7
public import Proofs.MvPolynomial.MvpolyIdealLocalizationDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs4122
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)
  {L : Type} [Field L] [Algebra k L] {ω : AuxNs3590 ρ}

theorem aux_lem_593 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) (P : T.aux_sym_3628 L) :
    ∃ (P' : ω.AuxStruct13 L) (x : Fin (r + 1) → L), P'.AuxNs346 x ∧ T.AuxNs346 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.aux_sym_4737 hx
  obtain ⟨P', hP'⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.aux_sym_4741 hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', AuxNs2311.aux_lem_4720 T hx⟩

def toAuxStruct13 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) (P : T.aux_sym_3628 L) : ω.AuxStruct13 L :=
  (aux_lem_593 T hρ hΛ P).choose

theorem aux_iff_lem_151 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) (P : T.aux_sym_3628 L)
    (x : Fin (r + 1) → L) : (toAuxStruct13 T hρ hΛ P).AuxNs346 x ↔ T.AuxNs346 P x := by
  obtain ⟨x₀, h1, h2⟩ := (aux_lem_593 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h1 h
    exact AuxNs2311.aux_lem_27231 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := AuxNs2311.aux_ne_zero_lem_436 T h2 h
    exact h1.smul hu

theorem aux_bijective_lem_23 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) :
    Function.Bijective (toAuxStruct13 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (aux_lem_593 T hρ hΛ P).choose_spec
    have h3 : (toAuxStruct13 T hρ hΛ Q).AuxNs346 x := hPQ ▸ h1
    exact AuxNs2311.aux_eq_lem_13837 T h2 ((aux_iff_lem_151 T hρ hΛ Q x).mp h3)
  · have hrep := AuxNs3590.AuxStruct13.aux_lem_21389 P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have aux_sym_6589 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.aux_sym_4273 ((hΛ j).mp hj) (by simp [hj']) (aux_sym_6589.aeval_lem_2 hρ)
    exact ⟨P, AuxNs3590.AuxStruct13.AuxNs346.ext ((aux_iff_lem_151 T hρ hΛ P _).mpr (AuxNs2311.aux_lem_4720 T hP)) aux_sym_6589⟩

def auxDef_8654 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AuxStruct170 b) : T.aux_sym_3628 L ≃ ω.AuxStruct13 L :=
  Equiv.ofBijective _ (aux_bijective_lem_23 T hρ hΛ)

end AuxNs4122

theorem aux_lem_10489 : AuxNs4122 := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ h_step_13865
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.aux_sym_42 a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, AuxNs3590.aux_sym_42]
  have h_step_46660 := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, h_step_25479⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.aux_sym_3628 L ≃ ω.AuxStruct13 L := fun L _ _ =>
    AuxNs4122.auxDef_8654 T hρ h_step_46660
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.aux_sym_3628 L) x, (E L P).AuxNs346 x ↔ T.AuxNs346 P x := fun L _ _ P x =>
    AuxNs4122.aux_iff_lem_151 T hρ h_step_46660 P x
  have h_step_42058 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.AuxStruct13 L) x, P.AuxNs346 x → T.AuxNs346 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.aux_sym_3628 L) (b : Fin (r + 1)) x, T.AuxNs346 P x → ω.auxDef_5983 b x →
      T.aux_sym_6738 P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using AuxNs5725.aux_lem_9597 T h ((h_step_46660 b).mp hb.1) (by simp [hb.2.1])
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
        simp only [hc]
        exact AuxNs2311.aux_lem_11405 T h0 ht h_step_13865 (hat L _ o₁ x (h_step_42058 L P x hP) h₁) (hat L _ o₂ y (h_step_42058 L Q y hQ) h₂)
          (hat L _ aux_sym_2174 z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.aux_sym_4273 ((h_step_46660 b).mp hx.1) hx.2.1 hx.2.2
    refine AuxNs2311.aux_eq_zero_lem_433 T h0 h_step_13865 hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht h_step_13865 L b x ((h_step_46660 b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end AuxNs3019.AuxNs3294
