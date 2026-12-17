module
public import Proofs.NumberField.NumberFieldMvpolyFinrank48

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Core
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

def mvpolyAevalDef_103 : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, aux_sym_388 g H → aux_sym_388 g h) ∧ aeval c h = 0

def numberFieldMvpolyCardDef_2 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : AuxNs343 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.AuxNs32 g → S.aux_sym_6738 c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, aux_sym_388 g H → aeval (S.aux_decl_202 c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T.card < S.T.card

def numberFieldMvpolyCardDef_5 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : AuxNs343 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.AuxNs32 g → S.aux_sym_6738 c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → aux_sym_388 g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def numberFieldCardDef_2 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : AuxNs343 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.AuxNs32 g → S.aux_sym_6738 c t →
  ∀ r : ℝ, (mvpolyDef_257 g r fun i : S.T => t i) → ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def auxDef_10023 : Prop := AuxNs279.AuxNs200 → ∀ G G', Lift G G' → numberFieldMvpolyCardDef_2 G'
def auxDef_2684 : Prop := AuxNs279.AuxNs200 → ∀ G G', Lift G G' → numberFieldMvpolyCardDef_5 G'
def AuxNs6131 : Prop := AuxNs279.AuxNs200 → ∀ G G', Lift G G' → numberFieldCardDef_2 G'

end aux_sym_5167.AuxNs105.AuxNs2938.Core
