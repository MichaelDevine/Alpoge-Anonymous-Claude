import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly30
import Proofs.General.AuxLemmas351
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe4
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.B
open MvPolynomial IntermediateField Module aux_sym_10583 AuxNs aux_sym_10004 AuxNs6818.aux_sym_6058 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333 Height
open aux_sym_5167.V (AuxStruct13)
open Fintype (card)
noncomputable section

def auxDef_3761 : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, aux_sym_388 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), mvpolyAevalDef_79 Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ aux_sym_388 (auxDef_6344 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), mvpolyAevalDef_79 Y c → aeval c μ = 0
def aux_sym_3096 : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] (c : ι → F)
  (k₀ : ℕ), 1 ≤ k₀ → ∃ (k : ℕ) (S : Finset ι), k₀ ≤ k ∧ k ≤ G^[card ι] k₀ ∧ ¬ aux_sym_6190 (G k) (fun t : S => c t) ∧
    ∀ i, aux_sym_9536 k (fun t : S => c t) (c i)
def mvpolyOptionAevalDef_9 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ aux_sym_6190 k t → aux_sym_9536 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, aux_sym_388 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def mvpolyCardDef_10 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | aux_sym_388 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def cardDef_83 : Prop := ∀ (K τ : Type) [Field K] [Fintype τ] (ν n e : ℕ) (t : τ → K) (X : Set (auxDef_270 K ν)), ¬ aux_sym_6190 e t →
  AuxStruct27 (T 12 (e + card τ + n * ν)) X → ∃ y : Fin n → auxDef_270 K ν, (∀ i, y i ∈ X ∧ y i 0 ≠ 0) ∧
    ¬ aux_sym_6190 e (Sum.elim t fun p : Fin n × Fin ν => y p.1 p.2.succ / y p.1 0)

def AuxStruct302 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, aux_sym_9536 g y (w l)
def auxDef_9491 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  AuxStruct302 g y w → AuxNs6360 g w a → aux_sym_9536 (T 8 g) y a
def auxDef_4396 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), AuxStruct302 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, aux_sym_388 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

structure aux_sym_6412 {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F) (k G : ℕ) : Type 1 where
  L : Type
  [aux_sym_4696 : Field L]
  [aux_sym_6144 : CharZero L]
  [aux_sym_9845 : IsAlgClosed L]
  ξ : ι → L
  η : π → L
  z : AuxStruct13 L F
  aux_sym_425 : AuxStruct302 k (Sum.elim (fun t : S => ξ t) η) (Sum.elim ξ η)
  alg : ∀ i, aux_sym_9536 k (fun t : S => ξ t) (ξ i)
  val : (∀ i, z.val (ξ i) = c i) ∧ ∀ p, z.val (η p) = y p
  aux_sym_10488 : ∀ a, AuxNs6360 G (Sum.elim ξ η) a → a ∈ z.A
attribute [instance] aux_sym_6412.aux_sym_4696 aux_sym_6412.aux_sym_6144 aux_sym_6412.aux_sym_9845
def auxDef_229 : Prop := ∀ (F ι π : Type) [Field F] [CharZero F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F)
  (k G : ℕ), 2 * (card ι + card π) ≤ k → T 2 k ≤ G → (∀ i, aux_sym_9536 k (fun t : S => c t) (c i)) →
  ¬ aux_sym_6190 (T 10 G) (Sum.elim (fun t : S => c t) y) → Nonempty (aux_sym_6412 c S y (T 2 k) G)
def auxDef_9009 : Prop := ∀ (L F τ κ ι ι' B κ' : Type) [Field L] [CharZero L] [Field F] [NumberField F] [Fintype τ] [Fintype κ]
  [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ'] (g r : ℕ) (y : τ → L) (w : κ → L) (z : AuxStruct13 L F) (a : ι → L) (b : ι' → L)
  (g₀ : L) (j : B → L) (u : B → κ' → L) (C : ℝ), AuxStruct302 g y w → r ≤ g → (∀ x, AuxNs6360 (T 2 g) w x → x ∈ z.A) → a ≠ 0 → g₀ ≠ 0 →
  (∀ x ∈ insert g₀ (Set.range a ∪ Set.range b), AuxNs6360 g w x) →
  (∀ β, j β ≠ 0 ∧ AuxNs6360 g w (j β) ∧ ∀ i, u β i ≠ 0 ∧ AuxNs6360 g w (u β i)) →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ β, (∀ i, O.valuation (u β i) = 1) ∧
    O.valuation g₀ * aux_sym_9734 O a ≤ O.valuation (j β) ^ r * aux_sym_9734 O b) →
  (∀ α β, aux_sym_5526 (fun v => Real.log (aux_sym_2804 v)) (fun β => z.val (j β)) (fun β i => z.val (u β i)) α β ≤ C) →
  logHeight (fun i => z.val (a i)) ≤ logHeight (fun i => z.val (b i)) + r * C + finrank ℚ F * (T 50 g : ℕ)
def auxDef_8112 : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [CharZero L] (ξ : ι → L) (κ : Subfield L) (ν s b₀ : ℕ)
  (Φ : Fin (ν + 1) → AuxNs223 L ν) (A : Fin (ν + 1) → Fin (ν + 1) → AuxNs223 L ν) (x : auxDef_270 L ν) (K j : ℕ), (∀ i, ξ i ∈ κ) →
  (∀ a, (Φ a).IsHomogeneous s) → (∀ a α, (Φ a).coeff α ∈ insert 0 (Set.range ξ)) → (∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) → x 0 = 1 →
  (AlgebraicIndependent κ fun a : Fin ν => x a.succ) → 0 < j → 2 * (j + ν) ≤ K →
  ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
    (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
    (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧
    (∀ u ∈ U, auxDef_7729 D u ≠ 0 ∧ ∀ b, AuxNs6360 (T 12 (s + K)) (Sum.elim ξ fun a : Fin ν => x a.succ) (u b : L)) ∧
    ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, aux_sym_4881 O (Φ a) e) →
      (∀ a b, aux_sym_4881 O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ζ β, AuxNs444 O Φ K (j + ν) (e ^ 2) ζ β ∧
        O.valuation β * aux_sym_9734 O x ^ s = aux_sym_9734 O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (aux_decl_770 ζ).det ^ (j * j) * e ^ (2 * ν * j) *
          (O.valuation (auxDef_7729 D u).1 * aux_sym_9734 O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))
def aux_sym_4952 {L F κ : Type} [Field L] [Field F] [NumberField F] (w : κ → L) (z : AuxStruct13 L F) (g : ℕ)
    (f : ∀ O : ValuationSubring L, O.ValueGroup) (h : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  (∀ i, AuxNs6360 g w (b i) ∧ b i ∈ z.A) ∧ (fun i => z.val (b i)) ≠ 0 ∧ (∀ O, aux_sym_9734 O b = f O) ∧ aux_sym_2211 (fun i => z.val (b i)) = h
def numberFieldCardSumDef : Prop := ∀ (L F κ : Type) [Field L] [Field F] [NumberField F] (w : κ → L) (z : AuxStruct13 L F),
  (∀ g g' f h, g ≤ g' → aux_sym_4952 w z g f h → aux_sym_4952 w z g' f h) ∧
  (∀ g g' f f' h h', aux_sym_4952 w z g f h → aux_sym_4952 w z g' f' h' → aux_sym_4952 w z (g + g') (fun O => f O * f' O) (h + h')) ∧
  (∀ g f h (n : ℕ), aux_sym_4952 w z g f h → aux_sym_4952 w z (n * g) (fun O => f O ^ n) (n * h)) ∧
  ∀ (ι : Type) [Fintype ι] g (f : ι → ∀ O : ValuationSubring L, O.ValueGroup) (h : ι → ℝ), (∀ i, aux_sym_4952 w z g (f i) (h i)) →
    aux_sym_4952 w z (card ι * g) (fun O => ∏ i, f i O) (∑ i, h i)
def auxDef_12860 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (n ν k g r : ℕ) (c : ι → F) (S : Finset ι)
  (y : Fin n × Fin ν → F) (M : aux_sym_6412 c S y k (T 10 g)) (κ : Subfield M.L) (H : ℝ), k ≤ g → r ≤ g → n ≤ g → 0 ≤ H → (∀ i, M.ξ i ∈ κ) →
  ¬ aux_sym_6190 (T 30 g) (Sum.elim (fun t : S => c t) y) → (∀ l, aux_sym_2211 ![1, Sum.elim c y l] ≤ H) →
  ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range fun a => M.η (i, a))) (adjoin κ (Set.range fun a => M.η (i, a))))
    (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range fun a => M.η (i, a)))),
  (∀ i a b, D i a ⟨M.η (i, b), subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) →
  (∀ i, ∀ u ∈ U i, auxDef_7729 (D i) u ≠ 0 ∧ ∀ b, AuxNs6360 g (Sum.elim M.ξ fun a => M.η (i, a)) (u b : M.L)) →
  ∀ (g₀ : M.L) (a : ∀ O : ValuationSubring M.L, O.ValueGroup) (f : Fin n → ∀ O : ValuationSubring M.L, O.ValueGroup) (h h' : ℝ),
  g₀ ≠ 0 → AuxNs6360 g (Sum.elim M.ξ M.η) g₀ → aux_sym_4952 (Sum.elim M.ξ M.η) M.z g a h →
  (∀ i, ∃ h₁ ≤ h', aux_sym_4952 (Sum.elim M.ξ M.η) M.z g (f i) h₁) →
  (∀ O : ValuationSubring M.L, (∀ q : ℚ, (q : M.L) ∈ O) → ∀ i, ∃ u ∈ U i, (∀ b, O.valuation (u b : M.L) = 1) ∧
    O.valuation g₀ * a O ≤ O.valuation (auxDef_7729 (D i) u).1 ^ r * f i O) →
  n * h ≤ n * h' + r * (2 * (card ι : ℝ) ^ 2 + 1) * H + (T 70 g : ℕ) * (finrank ℚ F + numberFieldLogDef_14 F)
def auxDef_3558 : Prop := ∀ ν s, 2 ≤ s → ∃ b₀ c : ℕ, b₀ + c ≤ T 12 (ν + s) ∧ ∀ (K : Type) [Field K] [NumberField K] (Φ : aux_sym_10004.aux_sym_328 K ν s)
  (X Y : Set (auxDef_270 K ν)) (U η : ℝ) (m : ℕ), 1 ≤ U → Φ.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y →
  (∀ u : GL (Fin (ν + 1)) K, ¬ aux_sym_10349 (c + m) X fun x => ht (u.1.mulVec x) ≤ η * U) →
  ∃ (r : K) (A : Fin (ν + 1) → Fin (ν + 1) → AuxNs223 K ν) (z : aux_sym_6957 ν m → Fin (ν + 1) ⊕ Fin (ν + 1) → auxDef_270 K ν), r ≠ 0 ∧
    (∀ a, MvPolynomial.X a ^ b₀ = ∑ i, A a i * (C r * Φ.F i)) ∧ (∀ a b, (A a b).IsHomogeneous (b₀ - s)) ∧
    (∀ a α, aux_sym_2211 ![1, r * (Φ.F a).coeff α] ≤ c * U ∧ ∀ b, aux_sym_2211 ![1, (A a b).coeff α] ≤ c * U) ∧
    (∀ i t, z i t 0 = 1 ∧ ∃ e : K, e • z i t ∈ X) ∧ (∀ i, η * U < aux_sym_2211 (aux_sym_7739 (z i))) ∧
    ∀ t (G : AuxNs223 K ν), G.IsHomogeneous m → (∀ i, eval (z i t) G = 0) → G = 0
def auxDef_11889 : Prop := aux_sym_3096 → cardDef_83 → auxDef_229 → auxDef_8112 → numberFieldCardSumDef → auxDef_12860 → auxDef_3558 → ∀ N, 1 ≤ N → numberFieldMatrixFinrankDef_12 N

end
end AuxNs3482.B
