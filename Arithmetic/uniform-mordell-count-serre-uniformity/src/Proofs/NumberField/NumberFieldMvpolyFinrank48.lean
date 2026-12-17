module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField MvPolynomial Module

def AuxNs200 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), mvpolyFinsetAevalDef_14 T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    mvpolyFinsetAevalDef_14 (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def AuxNs345 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : AuxNs343 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → S.AuxNs32 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), AuxNs332 ρ x v → S.aux_sym_6738 c (x ∘ .inl) → numberFieldDef_210 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        aux_sym_6190 (G g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def auxDef_8546 : Prop := AuxNs200 → auxDef_11361
def auxDef_9135 : Prop := ∀ G G', AuxNs156 1 G G' → numberFieldDef_146 G → numberFieldMvpolyCardDef_4 G → AuxNs345 G'
def auxDef_3368 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs345 G → numberFieldMvpolyCardDef G'

theorem aux_lem_25772 (aux_sym_8186 : auxDef_9374) (level : auxDef_9135) (final : auxDef_3368) : auxDef_12397 :=
  fun G _ h next step => final _ _ ((aux_sym_8186 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end aux_sym_5167.V.aux_sym_7037.AuxNs279
