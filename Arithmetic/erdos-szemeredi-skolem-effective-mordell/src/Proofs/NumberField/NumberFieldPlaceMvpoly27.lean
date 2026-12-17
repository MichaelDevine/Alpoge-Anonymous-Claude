module
public import Proofs.NumberField.NumberFieldPlaceMvpoly30
public import Proofs.General.AuxLemmas160

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def aux_sym_100 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def numberFieldPlaceMvpolyDef_16 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, aux_sym_388 (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 (aux_sym_100 R) x v →
      aux_sym_6190 (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def auxDef_681 (E : ℕ → ℕ → ℕ) : Prop :=
  numberFieldPlaceMvpolyDef_16 (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def auxDef_2572 (a β : ℕ) : ℕ := aux_sym_8097 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def auxDef_2698 : Prop := auxDef_681 auxDef_2572

def auxDef_9291 (g : ℕ) : ℕ := aux_sym_8097 5 (10 ^ 8 * (g + 1) ^ 3)

def auxDef_12403 : Prop := AuxNs1934.numberFieldPlaceMvpolyDef_14 auxDef_9291 auxDef_9291 ∧ AuxNs1934.numberFieldPlaceFinrankDef_95 auxDef_9291 auxDef_9291

end aux_sym_5167.V.AuxNs1303
