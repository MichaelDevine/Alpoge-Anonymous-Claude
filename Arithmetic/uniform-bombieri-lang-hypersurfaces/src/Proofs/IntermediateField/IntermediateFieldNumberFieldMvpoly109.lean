import Proofs.General.AuxLemmas1055
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldMvpolyAeval3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open aux_sym_9017 (auxDef_8165 auxDef_959 auxDef_2714 AuxNs6835 AuxNs15 aux_sym_311 AuxNs360)
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)
open AuxNs2186.W (aux_sym_2532)
open AuxNs2186.S (aux_decl_671 aux_sym_638)
open AuxNs5378 (AuxNs30 AuxNs1704 aux_sym_11009 U)
open aux_sym_10583 (aux_sym_407)
open Fintype (card)
open AuxNs5946 (aux_sym_7787 auxDef_7465)
def aux_sym_9497 (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ aux_sym_2532 k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra aux_sym_7787 K]
def aux_sym_304 (T : Set (MvPolynomial (ι ⊕ ν) aux_sym_7787)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def aux_sym_8442 (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) aux_sym_7787, AuxNs30 n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def auxDef_11751 (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra aux_sym_7787 K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) aux_sym_7787) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra aux_sym_7787 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, AuxNs30 s A) → p K ι N T κ
def AuxNs383 : Prop := aux_sym_9497 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, aux_sym_1217.aux_sym_7037.aux_sym_9536 g (x ∘ T) (x b)) → auxDef_13048 ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → aux_sym_407 ℚ x ≤ aux_sym_407 ℚ y →
    aux_sym_1217.aux_sym_7037.aux_sym_6190 C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def aux_sym_4504 : Prop := aux_sym_9497 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra aux_sym_7787 K] [Fintype σ] (w : σ → K), AuxNs1704 g w → auxDef_13048 aux_sym_7787 (adjoin aux_sym_7787 (range w)) → adjoin aux_sym_7787 (range w) ≠ ⊥ →
  ∃ P ∉ aux_sym_407 aux_sym_7787 w, AuxNs30 C P ∧ ∀ y : σ → aux_sym_7787, (∀ i, y i ∈ AuxNs6474.aux_sym_789 g) → aux_sym_407 aux_sym_7787 w ≤ aux_sym_407 aux_sym_7787 y → eval y P = 0
def auxDef_4192 : Prop := ∀ (K ι : Type) [Field K] [Algebra aux_sym_7787 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, AuxNs1704 n ξ ∧ aux_sym_11009 (G n) (aux_sym_407 aux_sym_7787 ξ) t
def mvpolyOptionAevalDef_11 : Prop := AuxNs6835 fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → aux_sym_407 k η ≤ aux_sym_407 k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ aux_decl_671 F' w' → auxDef_13048 F' L' → auxDef_13048 F L
def auxDef_3619 : Prop := AuxNs6091.auxDef_5693 → aux_sym_9497 7 3 fun s C => auxDef_11751 s fun K ι _ _ _ _ T κ => ∀ η : ι → K, AuxNs1704 s η → aux_sym_11009 C (aux_sym_407 aux_sym_7787 η) κ → (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e (aux_sym_304 T κ)) → ∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e (aux_sym_304 T η)
def auxDef_1119 : Prop := auxDef_8165 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => aux_sym_638 β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ aux_decl_671 k (w p)}
  AuxNs15 k L → auxDef_7465 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, auxDef_13048 k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def auxDef_9884 : Prop := aux_sym_9497 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra aux_sym_7787 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → AuxNs5378.aux_sym_7622 s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ aux_sym_407 K p ∧ ∀ l, aux_sym_8442 C κ (p l)
def mvpolyCoeffOptionDef_4 : Prop := AuxNs6091.auxDef_5693 → aux_sym_9497 7 4 fun s C => auxDef_11751 s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ aux_sym_304 T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), auxDef_13048 K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, aux_sym_8442 C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def auxDef_8236 : Prop := aux_sym_9497 7 2 fun s C => AuxNs6835 fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → AuxNs360 Ω R → aux_sym_311 F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.aux_sym_1601 k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → auxDef_13048 F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ auxDef_13048 Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def auxDef_5232 : Prop := AuxNs6091.auxDef_5693 → intermediateFieldMvpolyAlgHomDef_2 → aux_sym_9497 8 1 fun s C => auxDef_11751 s fun K _ _ _ _ N T η => AuxNs1704 s η → (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e (aux_sym_304 T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ aux_sym_304 T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ aux_sym_304 T η) → aux_sym_407 aux_sym_7787 (Sum.elim η ξ) ≤ aux_sym_407 aux_sym_7787 (Sum.elim η x)) ∧
    ∃ W ≤ adjoin aux_sym_7787 (range (Sum.elim η ξ)), W ≠ ⊥ ∧ auxDef_13048 aux_sym_7787 W
def mvpolyAevalEvalDef : Prop := AuxNs6091.auxDef_5693 → intermediateFieldMvpolyAlgHomDef_2 → aux_sym_9497 19 3 fun s C => auxDef_11751 s fun K ι _ _ _ N T η => AuxNs1704 s η → (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e (aux_sym_304 T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) aux_sym_7787, AuxNs30 C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ aux_sym_304 T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), aux_sym_407 aux_sym_7787 η ≤ aux_sym_407 aux_sym_7787 (fun i => (κ i : aux_sym_7787)) →
    (∀ i, (fun l => (x (i, l) : aux_sym_7787)) ∈ aux_sym_304 T fun i => (κ i : aux_sym_7787)) → eval (fun o => ((Sum.elim κ x o : ℚ) : aux_sym_7787)) P = 0
def auxDef_4789 (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := aux_sym_9497 k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def mvpolyCoeffEvalDef_2 : Prop := AuxNs6091.auxDef_5693 → intermediateFieldMvpolyAlgHomDef_2 → auxDef_4789 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e X) → AuxNs397 C Ω X
def linearMapEvalIUnionDef : Prop := aux_sym_9497 7 3 fun s C => auxDef_8165 fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), AuxNs200 s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, AuxNs200 C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def auxDef_10081 : Prop := AuxNs6091.auxDef_5693 → intermediateFieldMvpolyAlgHomDef_2 → auxDef_4789 21 1 fun s C Ω X => AuxNs200 s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ aux_decl_252 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 C Z ∧ ∀ e, ¬ aux_sym_9017.AuxStruct27.AuxNs4911 e Z
def aux_sym_1345 : Prop := AuxNs6091.auxDef_5693 → intermediateFieldMvpolyAlgHomDef_2 → AuxNs395.auxDef_122 ∧ AuxNs395.AuxNs5666 ∧ AuxNs395.AuxNs20
end AuxNs2186.Y
