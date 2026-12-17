import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation40
import Proofs.Scheme.SchemeDerivationAlgHom

noncomputable section
namespace aux_sym_5167.aux_sym_6426.AuxNs3439
open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

def finsetDef_154 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, auxDef_210 s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * aux_decl_426 s ^ (2 * aux_decl_113 ((e 3 + 3) ^ 3))
def finsetProdDef_3 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → auxDef_210 (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * aux_decl_113 ((e 3 + 3) ^ 3) + 1)

def auxDef_10628 : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), auxDef_210 u →
  ¬ AuxNs1900.auxDef_8992 fun i => (u i : R)
def aux_sym_280 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), AuxNs699 K F → aux_decl_37 D → (∀ i, u i ≠ 0) → u 0 = 1 →
  auxDef_14074 K u (fun _ e => 8 ∣ e) → aux_sym_9762 K v → (∃ t, aux_sym_9748 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), AuxNs699 K L ∧ aux_sym_2928 K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ aux_decl_252 K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def polyDef_157 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → aux_sym_126 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → AuxNs284 p t z →
  ¬ AuxNs381 (aux_sym_378 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def auxDef_9016 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  AuxNs295 n Ψ c f → aux_sym_126 Ψ a b d L x y → AuxNs1384 Ψ c f x y

def auxDef_507 : Prop := primeNormDef_2 → AuxNs400 → auxDef_3301 → normDef_33 → normDef_30 → auxDef_8287 → polyDef_177 → sumDef_83 → aux_sym_280 →
  auxDef_860 → AuxNs1900.auxDef_10922 → aux_sym_4461.AuxNs1902 → aux_sym_4461.valuationDerivationDef_3 → AuxNs1900.AuxNs2639 → auxDef_10628 → polyDef_157
def auxDef_805 : Prop := auxDef_3405 → auxDef_860 → polyDef_157 → auxDef_9016
def auxDef_7201 : Prop := ∀ e K G ρ, AuxNs587 e K → polyCoeffDef_47 ρ → AuxNs5824 G → AuxNs972 → AuxNs364 → auxDef_101 →
  auxDef_9016 → AuxNs5669 → auxDef_134 → AuxNs5498 → AuxNs303 → finsetDef_154 e K G ρ ∧ finsetProdDef_3 e K G ρ

end aux_sym_5167.aux_sym_6426.AuxNs3439
