module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 AuxNs4790

def algHomDef_203 (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def AuxNs681 : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, algHomDef_203 k τ c (MvPolynomial.aeval τ q * b i)

def AuxNs4859 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → algHomDef_203 k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def intermediateFieldLinIndepDef : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, algHomDef_203 k b e (f j)) → N ≤ C * (e + 1) ^ n

def auxDef_8338 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (ι : Type) [Finite ι]
  (D : ι → V.AuxNs84), ∃ (q s : ℕ) (𝒜 : V.AuxStruct20 q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).auxDef_9563 (𝒜.U i) f

def numberFieldDef_170 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (A : V.AuxNs84), A.AuxNs6264 →
  ∃ m σ, A.auxDef_3255 m σ

def numberFieldNormDef_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F)
    (w : aux_sym_9762 F), (∀ j, AuxNs1037 P.pt (t j)) → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
      AuxNs1037 P.pt f ∧ w.norm (P.aux_sym_42 f) ≤ w.bound N'

def AuxNs6009 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, AuxNs1037 y (g a) ∧ AuxNs1037 y (c a) ∧ (AuxNs5534 y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → AuxNs1037 y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, AuxNs1037 y (g a ^ e * f)

def numberFieldNormLogDef_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (D : V.AuxNs84) (l : V.AuxNs5602)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.numberFieldNormLogDef_8 l → D.auxDef_9563 U f →
  aux_decl_704 U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F),
    P.pt ∈ U.1 → P.pt ∉ D.aux_decl_382 → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.aux_sym_42 f))| ≤ Real.log (w.bound N')

def numberFieldDef_145 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (D : V.AuxNs84) (l : V.AuxNs5602),
  D.numberFieldNormLogDef_8 l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ D.aux_decl_382 →
    (l F P).support.Finite

def AuxNs965 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, AuxNs5534 x f) ∧
  (∀ D : V.AuxNs84, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.aux_decl_382 ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def AuxNs4785 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (aux_sym_9762 k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (aux_sym_9762 F)), (∀ w ∈ T, ∃ v ∈ S, w.auxDef_100 v) →
    ∑ w ∈ T, w.aux_sym_4393 ≤ C * finrank k F

def AuxNs1167 : Prop := AuxNs681 → AuxNs4859 → intermediateFieldLinIndepDef
def AuxNs1179 : Prop := intermediateFieldNumberFieldDef_3 → AuxNs4914 → AuxNs1423 → kaehlerLinIndepSumDef → auxDef_8338
def AuxNs2915 : Prop := intermediateFieldLinIndepDef → auxDef_8338 → auxDef_13547 → AuxNs3617 → numberFieldDef_170
def AuxNs3939 : Prop := AuxNs1230 → numberFieldNormDef_3
def AuxNs2018 : Prop := AuxNs1230 → numberFieldNormDef_3 → AuxNs6009 → numberFieldNormLogDef_2
def AuxNs1281 : Prop := AuxNs1230 → numberFieldDef_145
def AuxNs5575 : Prop := AuxNs1230 → AuxNs4785
def AuxNs973 : Prop := AuxNs1230 → auxDef_8338 → numberFieldDef_170 → auxDef_13547 → AuxNs6223 → numberFieldDerivationLinearMapDef →
  numberFieldNormDef_3 → numberFieldNormLogDef_2 → AuxNs965 → ∀ G₀, numberFieldNormDef G₀ → ∀ G,
    (auxDef_6118 G → numberFieldFinrankFinsetDef_19) ∧ (auxDef_13427 G → numberFieldFinrankLogDef_119)
def AuxNs3769 : Prop := AuxNs1230 → numberFieldDef_145 → AuxNs965 → AuxNs4785 →
  (numberFieldFinrankFinsetDef_19 → numberFieldFinrankFinsetDef_30 ∧ numberFieldFinrankFinsetDef_11) ∧ (numberFieldFinrankLogDef_119 → numberFieldFinrankFinsetDef_27)

end aux_sym_5167.AuxNs416
