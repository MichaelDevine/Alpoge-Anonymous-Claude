import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix14
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom35
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.V
open IntermediateField GT aux_sym_10583 Submodule Set Filter Module
open aux_sym_9017 hiding aux_sym_9184
open AuxNs2186.W (aux_sym_9049 aux_sym_2532)
open AuxNs5267.aux_sym_2504 (aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7879 aux_sym_22)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
def aux_sym_9497 (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ aux_sym_2532 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev aux_sym_262 {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def aux_sym_4881 (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ aux_sym_4644 D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule aux_sym_7787 L, M.FG ∧
  (∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι m ((card τ + 1) * m) (aux_sym_262 t) g ∧ g ∈ ∏ i, (aux_sym_4644 D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in aux_sym_8188, p % s = 1 → AuxNs4273 W ι p (F p) M
end
def auxDef_12381 : Prop := auxDef_8161 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), auxDef_13048 Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ aux_sym_4644 D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  aux_sym_6412 Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ aux_sym_251 Ω x
def auxDef_11148 : Prop := aux_sym_9017.auxDef_9744 aux_sym_7787 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, aux_sym_22 W → ∀ M (x : Fin M → R) θ e N, aux_sym_6412 Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, aux_sym_4881 W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * aux_sym_251 Ω x, g ∈ W R p → g ∈ F p
def auxDef_4074 : Prop := aux_sym_9017.auxDef_9744 aux_sym_7787 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, aux_sym_22 W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis aux_sym_7787 (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ aux_sym_4644 D l) → ∃ s > 1, ∃ F, aux_sym_4881 W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in aux_sym_8188, p % s = 1 → ∃ h ∈ F p, aux_sym_4713 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, aux_sym_4713 (W R p) g = aux_sym_4713 _ h * aux_sym_4713 _ (z i)
def aux_sym_10325 (k : Type) [Field k] (Q : ℕ) : Prop := aux_sym_9017.auxDef_9744 k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), auxDef_6619 Ω ψ ∧ (∀ i, ψ i ∈ aux_sym_4644 D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), auxDef_3532 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => aux_sym_8606 k t y ι m ((Q + card τ + 1) * m) (aux_sym_262 t) (g • aux_sym_1028 ψ ι)
def auxDef_4010 : Prop := AuxNs6091.auxDef_5693 → aux_sym_10325 aux_sym_7787 0
def auxDef_4428 : Prop := aux_sym_10325 aux_sym_7787 0 → ∀ (k : Type) [Field k] [Algebra aux_sym_7787 k] (Q : ℕ), AuxNs15 aux_sym_7787 k → Algebra.trdeg aux_sym_7787 k ≤ Q → aux_sym_10325 k Q
def aux_sym_1601 (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ aux_sym_9049 k z s ![θ]
def auxDef_11659 : Prop := aux_sym_9497 1 fun s C => auxDef_8161 fun k K _ _ _ _ _ _ z D => aux_sym_1601 k s z → ∀ m ≤ s, finrank k (aux_sym_4644 D m) ≤ C ∧ ∀ g g', AuxStruct77 D m (fun O => ht z O ^ s) g → AuxStruct77 D m (fun O => ht z O ^ s) g' → aux_sym_9049 k z C ![g / g']
def mvpolyPolyAevalDef_11 : Prop := aux_sym_9497 1 fun s C => auxDef_959 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), aux_sym_1601 k s z → IsTranscendenceBasis k u → aux_sym_9049 k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ aux_sym_9049 k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → aux_sym_9612 O θ χ
def cardDef_30 : Prop := aux_sym_9497 1 fun s C => auxDef_2177 fun k _ => aux_sym_9017.auxDef_9744 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => aux_sym_1601 k s (Sum.elim (algebraMap Ω R ∘ t) y) → aux_sym_1601 Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], auxDef_3532 (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => aux_sym_1601 (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def aux_sym_6220 (k : Type) [Field k] (s : ℕ) : Prop := aux_sym_9017.auxDef_9744 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => aux_sym_1601 k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ aux_sym_2532 6 (100 ^ 3 * (s + 1)) s ∧
  auxDef_3532 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, auxDef_13048 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def auxDef_11421 : Prop := auxDef_2177 fun k _ => ∀ s, aux_sym_10325 k s → aux_sym_6220 k s
def aux_sym_2593 : Prop := AuxNs6091.auxDef_5693 → auxDef_4010 → auxDef_4428 → auxDef_11421 → intermediateFieldMvpolyAlgHomDef_2
end AuxNs2186.V
