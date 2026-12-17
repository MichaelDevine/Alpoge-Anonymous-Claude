import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.NumberField.NumberFieldMvpolyMatrix135
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace106
import Proofs.Finset.ExpFinsetCardEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs2420
open Matrix Complex MvPolynomial aux_sym_6671 aux_sym_6671.H aux_sym_6671.AuxStruct54 NumberField
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4958 mvpolyPolyCoeffDef_5)
open aux_sym_9078.aux_sym_6091 (AuxNs3849)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_3620 (E)
open aux_sym_6671.H.AuxNs6496 (aux_sym_1905)

def aux_sym_10453 {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, mvpolyPolyCoeffDef_5 p X ∧ p.eval₂ (aux_sym_1037 T) a = 0
def aux_sym_9478 : Prop := ∀ j R, aux_sym_6058 R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def auxDef_768 : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  aux_sym_6058 X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, aux_sym_10453 T (ν * w i) X) → aux_sym_10453 w a X → aux_sym_10453 T (ν ^ aux_sym_9078.aux_sym_3096.aux_sym_787.aux_sym_638 X * a) (E 1 X)
def AuxNs6120 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), aux_sym_6058 X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, aux_sym_4958 (q.coeff k) X (2 ^ X)) → q.eval₂ (aux_sym_1037 T) a = 0 →
    aux_sym_10453 T (aux_sym_1037 T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, aux_sym_10453 T a X) → (∃ p, mvpolyPolyCoeffDef_5 p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (aux_sym_1037 T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ aux_sym_4958 F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, aux_sym_10453 T (aux_sym_1037 T F / a) (E 2 X)
structure AuxNs4035 {κ : Type} (s : κ → ℂ) (G : aux_sym_1905 κ) (pt : aux_sym_4464 G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, aux_sym_10453 G.x (G.M * G.ξ i) X
  aux_sym_5331 : ∀ j, aux_sym_10453 G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  aux_sym_10411 : ∀ a, aux_sym_10453 G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, aux_sym_4958 f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, AuxNs30 X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def auxDef_3883 : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), aux_sym_6058 R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ AuxNs4035 s G pt X (E k X)
def finsetDef_159 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), aux_sym_6058 X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ aux_sym_10453 x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ aux_sym_10453 x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, AuxNs1472 Ψ N e a t ∧ ∀ ψ ∈ Ψ, aux_sym_10453 t (N * ψ) Y
def auxDef_6409 : Prop := ∀ n R : ℕ, aux_sym_6058 R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, aux_sym_9078.aux_sym_3096.aux_sym_4240 T (x i) Y (2 ^ Y)) →
  Module.finrank (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range x)) ≤ Y → (∀ φ : aux_sym_4464 T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (aux_decl_700 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : aux_decl_700 T) ∈ 𝔪
def numberFieldFinrankComplexDef_9 : Prop := ∀ (ζ : ℂ) R, aux_sym_6058 R → IsIntegral ℤ ζ → aux_sym_1701 R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.AuxNs677 c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → AuxNs3849 O σ → σ ζ = ζ) ∧
  ∀ (k : AuxStruct297) [NumberField k], ∃ (k' : AuxStruct297) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : AuxStruct54} (C : D.AuxNs171) (ζ : ℂ)
def mvpolyComplexEvalDef_33 (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, AuxNs30 R P) ∧ ∀ u, aux_sym_10349 C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ aux_sym_138 (C.θ 3) c₀ x = u)
def aux_sym_3535 (R : ℕ) : Prop := aux_sym_6058 R ∧ C.r 3 + 2 ≤ R ∧ aux_sym_1701 R ζ ∧ mvpolyComplexEvalDef_33 C R
def AuxNs4690 (m c : ℕ) : Prop := ∀ l Y (Λ : aux_sym_899 C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, aux_sym_138 (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def numberFieldFinrankPrimeDef_5 (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : AuxStruct297) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.AuxStruct101 k y →
  C.AuxNs211 k y η → auxDef_4041 D U y → D.AuxNs244 U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (aux_sym_9380 C y O ↔ ¬ t) ∧ (t → ∃ σ, AuxNs3849 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ AuxStruct27 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_step_29881 ∈ ℱ,
    ∃ (I : AuxStruct7 C m) (x : _) (k' : AuxStruct297) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ aux_sym_6738 I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ algHomPrimeComplexDef I ζ m₀ c P' x y' v h_step_29881 w
theorem aux_iff_lem_1501 (t : Bool) : H.AuxNs2056 t ↔ auxDef_8836 fun _ C ζ => ∀ m₀, auxDef_2716 C → ∃ m c, numberFieldFinrankPrimeDef_5 C ζ t m₀ m c := Iff.rfl
def auxDef_595 : Prop := auxDef_8836 fun _ C ζ => ∀ m R, aux_sym_3535 C ζ R → m ≤ R → AuxNs4690 C ζ m (A 3 R)
open Classical in
def aux_sym_672 : Prop := auxDef_8836 fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, auxDef_2716 C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (aux_sym_138 (C.θ 3) c₀ p)) →
  aux_sym_6058 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → AuxNs4690 C ζ m₀ X → (∀ ψ ∈ Ψ, aux_sym_10453 t (N * ψ) X) →
  ∀ a m (I : AuxStruct7 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : AuxStruct297) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), AuxNs1472 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → aux_sym_6738 I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    auxDef_4041 D U (x false) → D.AuxNs244 U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → algHomPrimeComplexDef I ζ m₀ (E 9 X) P x y v 𝒬 w
def AuxNs2056 (t : Bool) : Prop := auxDef_8836 fun _ C ζ => ∀ m₀ R, aux_sym_3535 C ζ R → m₀ ≤ R → auxDef_2716 C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ numberFieldFinrankPrimeDef_5 C ζ t m₀ m c
def auxDef_2678 : Prop := aux_sym_9478 → AuxNs6120 → auxDef_3883 → auxDef_6409 → mvpolyFinsetOptionDef_7 → mvpolyOptionAevalDef_5 → auxDef_595
def auxDef_2392 : Prop := AuxNs6120 → auxDef_5028 → mvpolyOptionAevalDef_5 → auxDef_3080 → mvpolyPolyAlgHomDef_34 → N.auxDef_9151 → aux_sym_672
def auxDef_1050 : Prop := aux_sym_9478 → numberFieldFinrankComplexDef_9 → auxDef_595 → auxDef_5028 → aux_sym_9078.aux_sym_6091.complexDef_83 → aux_sym_9078.aux_sym_6091.finrankDef_7 → AuxNs2056 true
def auxDef_12165 : Prop := aux_sym_9478 → auxDef_768 → AuxNs6120 → auxDef_3883 → finsetDef_159 → numberFieldFinrankComplexDef_9 → auxDef_595 → aux_sym_672 → aux_sym_9078.aux_sym_6091.auxDef_10264 → aux_sym_9078.aux_sym_6091.finrankDef_7 → AuxNs2056 false
end aux_sym_4729.AuxNs2420
