import Proofs.NumberField.NumberFieldPlaceMvpoly122
import Proofs.NumberField.NumberFieldPlaceMvpoly129

noncomputable section

namespace aux_sym_4781.AuxNs508.AuxNs279

open _root_.aux_sym_4157 NumberField MvPolynomial Module

def numberFieldMvpolyFinrankDef_4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs6132 σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (ρ i)) → S.AuxNs597 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v →
        S.mvpolyAevalDef c (x ∘ .inl) →
        numberFieldPlaceSumDef_2 g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (x ∘ .inl) ∨
            ∃ (S' : AuxNs6132 σ) (c' : S'.γ → F), S'.AuxNs597 (G g) ∧
            S'.mvpolyAevalDef c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def auxDef_6599 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → aux_sym_5167.V.aux_sym_7037.numberFieldDef_146 G → auxDef_5819 G → numberFieldMvpolyFinrankDef_4 G'

def auxDef_3368 : Prop :=
  ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' → numberFieldMvpolyFinrankDef_4 G → numberFieldMvpolyFinrankDef_66 G'

theorem aux_lem_25772 (aux_sym_8186 : aux_sym_5167.V.aux_sym_7037.auxDef_9374) (level : auxDef_6599)
    (final : auxDef_3368) :
    auxDef_7837 :=
  fun G _ h next step => final _ _ ((aux_sym_8186 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end aux_sym_4781.AuxNs508.AuxNs279
