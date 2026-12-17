module
public import Proofs.Derivation.DerivationMatrixDet20
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340
open NumberField Module aux_sym_4157 Filter Matrix Height

def numberFieldPolyFinrankDef_48 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (h_step_8963 : AuxNs6563 U J fun _ => ℚ) (𝔸 : AuxNs6563 U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : h_step_8963.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (h_step_8963.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial h_step_8963.L, g.Monic ∧ g.eval₂ j x = 0

structure NumberFieldFinrankRingHomStruct (P : Pair) (𝒰 : AuxNs296.AuxNs100 P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : AuxNs6563 U J F
  ι : P.K →+* 𝔸.L
  aux_sym_9646 : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    aux_sym_5267 (fun β => 𝔸.val i (ι (P.aux_sym_10671 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] NumberFieldFinrankRingHomStruct.field NumberFieldFinrankRingHomStruct.numberField

def auxDef_1527 : Prop := ∀ (P : Pair) (𝒰 : AuxNs296.AuxNs100 P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (NumberFieldFinrankRingHomStruct P 𝒰 d ε)

structure AuxStruct14 (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  aux_sym_4310 : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def sumDef_226 {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def AuxNs562 {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, sumDef_226 ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    sumDef_226 ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def numberFieldAlgHomFinsetDef : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : AuxStruct14 K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      AuxNs562 N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def AuxNs1808 : Prop := ∀ (P : Pair) (𝒰 : AuxNs296.AuxNs100 P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : AuxStruct14 K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', aux_sym_5267 (fun β => z.val (ι (P.aux_sym_10671 (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          aux_sym_5267 (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def auxDef_7966 {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def AuxNs5821 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, auxDef_7966 (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.aux_sym_7139 X.D f) a)

def AuxNs5228 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def AuxNs4491 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def cardDef_77 : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → auxDef_7966 E Λ f m →
    (∀ β k, AuxNs562 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, aux_sym_5267 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def AuxNs5811 : Prop := ∀ (𝒮 : AuxNs1802) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : AuxNs1544 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : AuxStruct14 X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def AuxNs4612 : Prop := AuxNs370.aux_decl_646 → AuxNs370.AuxNs1781 → numberFieldPolyFinrankDef_48
def AuxNs6283 : Prop := AuxNs289.intermediateFieldDerivationFinsetDef_2 → numberFieldAlgHomFinsetDef
def AuxNs3406 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs370.intermediateFieldRingHomDef_4 → AuxNs432 →
  AuxNs296.numberFieldFinrankSumDef_6 → AuxNs1808
def auxDef_9373 : Prop :=
  AuxNs370.AuxNs1781 → AuxNs5957.intermediateFieldDerivationDef_13 → aux_sym_66.auxDef_78 → finsetDef_74 → AuxNs5821
def AuxNs3447 : Prop := AuxNs5228 → AuxNs4491 → cardDef_77
def AuxNs1273 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → auxDef_8798 → AuxNs5811
def AuxNs5819 : Prop := numberFieldTendstoFilterDef → AuxNs370.AuxNs1781 → AuxNs370.numberFieldRingHomEventuallyDef → numberFieldPolyFinrankDef_48 → AuxNs5811 →
  AuxNs1808 → numberFieldAlgHomFinsetDef → AuxNs5821 → cardDef_77 → auxDef_1527
def AuxNs2438 : Prop := numberFieldTendstoFilterDef → AuxNs370.AuxNs1781 → AuxNs296.numberFieldDef_66 → AuxNs296.AuxNs3106 →
  AuxNs296.numberFieldSumDef_6 → auxDef_1527 → ∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => L + C

theorem aux_lem_24168 (dual : auxDef_12438) (ext : AuxNs5957.intermediateFieldDerivationDef_13) (contraction : AuxNs432)
    (aux_sym_10633 : auxDef_10996) (aux_sym_2645 : numberFieldTendstoFilterDef) (aux_sym_8886 : auxDef_8798) (free : finsetDef_74)
    (aux_sym_6661 : AuxNs370.aux_decl_646) (values : AuxNs370.AuxNs1781) (points : AuxNs370.numberFieldRingHomEventuallyDef)
    (constants : AuxNs370.intermediateFieldRingHomDef_4) (adjoin : aux_sym_66.auxDef_78) (bound : AuxNs289.intermediateFieldDerivationFinsetDef_2)
    (compare : AuxNs296.numberFieldFinrankSumDef_6) (aux_sym_1762 : AuxNs296.numberFieldDef_66) (coordinate : AuxNs296.AuxNs3106)
    (le : AuxNs296.numberFieldSumDef_6) (aux_sym_7738 : AuxNs5228) (rankOne : AuxNs4491) (aux_sym_4310 : AuxNs4612)
    (expansion : AuxNs6283) (aux_sym_2661 : AuxNs3406) (pole : auxDef_9373) (sum : AuxNs3447)
    (aux_sym_8097 : AuxNs1273) (contradiction : AuxNs5819) (frames : AuxNs2438) : auxDef_11775 :=
  aux_sym_10633 (frames aux_sym_2645 values aux_sym_1762 coordinate le
    (contradiction aux_sym_2645 values points (aux_sym_4310 aux_sym_6661 values) (aux_sym_8097 dual ext aux_sym_8886)
      (aux_sym_2661 dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum aux_sym_7738 rankOne)))

end aux_sym_5167.V.aux_sym_6479.aux_sym_340
