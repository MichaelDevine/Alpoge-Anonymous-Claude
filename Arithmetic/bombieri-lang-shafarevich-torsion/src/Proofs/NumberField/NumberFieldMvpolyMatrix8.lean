import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
import Proofs.NumberField.NumberFieldMvpolyPoly23
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation5
set_option autoImplicit false

namespace AuxNs6818
open MvPolynomial Module AuxNs aux_sym_10004 aux_sym_10004.L
noncomputable section

def AuxNs2056 {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : aux_sym_10004.aux_sym_328 K N e) (ε : ℝ) : Set (auxDef_270 K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.aux_sym_47^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def aux_sym_9859 : Prop := ∀ N (f : aux_sym_5412 N) (q : P N), 2 ≤ f.d → Prime q → AuxNs781 q → aux_sym_34 f q → q.IsHomogeneous 1
def auxDef_3277 : Prop := ∀ N (f f' : aux_sym_5412 N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : aux_sym_7787), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → aux_sym_34 f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def auxDef_11668 : Prop := ∀ N (f f' : aux_sym_5412 N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → auxDef_6619 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → aux_sym_9993 γ ∨ AuxNs21 f
def auxDef_2713 : Prop := aux_sym_9859 → auxDef_3277 → auxDef_11668
def auxDef_12057 : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.aux_sym_328 K N δ) (σ : K →+* aux_sym_7787)
  (g : aux_sym_5412 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → AuxNs21 g → c * finrank ℚ K * ε ≤ 1 →
    ¬ AuxStruct27 (c * finrank ℚ K ^ c) (AuxNs2056 f ε)
def auxDef_6466 : Prop := aux_sym_9859 → auxDef_6554 → auxDef_12057
def auxDef_10264 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : aux_sym_10004.aux_sym_328 K N s)
  (X Y : Set (auxDef_270 K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + numberFieldLogDef_14 K) ≤ U → Φ.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y →
    ∃ u : GL (Fin (N + 1)) K, aux_sym_10349 b X fun x => ht (u.1.mulVec x) ≤ η * U
def auxDef_14215 : Prop := numberFieldDerivationFinrankDef → ∀ N, 1 ≤ N → auxDef_10264 N
def auxDef_6280 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.aux_sym_328 K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ AuxStruct27 (c * finrank ℚ K ^ κ) (AuxNs2056 f ε)
def auxDef_3709 : Prop := auxDef_6554 → (∀ N, auxDef_5558 N) → auxDef_11668 → auxDef_12057 → (∀ N, 1 ≤ N → auxDef_10264 N) → auxDef_6280
def auxDef_8710 : Prop := auxDef_6280 → numberFieldFinrankDef_13 ∧ numberFieldMvpolyFinrankDef_68

end
end AuxNs6818
