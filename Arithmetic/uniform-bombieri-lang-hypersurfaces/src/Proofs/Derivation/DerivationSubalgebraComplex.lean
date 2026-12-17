import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomDefs
import Proofs.General.AuxLemmas941
import Proofs.Convex.ConvexIntegralComplex

noncomputable section

open Set Module aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 AuxNs4911)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev AuxNs5089 : Type := AuxStruct20 k (![0, 1] : Fin (0 + 2) → K) n

def AuxNs28.AuxNs2198 (P : AuxNs28 K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def auxDef_7880 (A : AuxNs5089 k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def auxDef_8304 (A : AuxNs5089 k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.aux_sym_10069 b / AuxNs225 (a b) (A.z b)

def auxDef_11526 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : AuxNs28 K),
  Nonempty (AuxNs400 k K) → HasTrdeg2 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, AuxNs4911 k (P.w 2) (P.w 3 l)) →
  ∃ Y : AuxNs400 k K, ∀ b, Algebra.FormallySmooth k (Y.aux_sym_7565 b) ∧ ∀ q : PrimeSpectrum (Y.aux_sym_7565 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), KaehlerFinsetSumStruct k ![0, 1] (subalgebraDef_22 (Y.aux_sym_7565 b) q) z 0 ∧
      P.AuxNs2198 (subalgebraDef_22 (Y.aux_sym_7565 b) q) z a l

def auxDef_7247 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : AuxNs28 K),
  Nonempty (AuxNs400 k K) → HasTrdeg2 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, AuxNs4911 k (P.w 2) (P.w 3 l)) →
    ∃ (A : AuxNs5089 k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.AuxNs2198 (A.ring b) (A.z b) (a b) (l b)

def auxDef_5636 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : AuxNs28 K)
  (A : AuxNs5089 k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.AuxNs2198 (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.auxDef_9412 c ∧
    auxDef_7880 A c (auxDef_8304 A a) ∧ auxDef_7880 A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def derivationProdDef : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (auxDef_13294 D u) = O.valuation (aux_sym_211 D z / AuxNs225 a z)

def auxDef_2419 : Prop := complexDef_54 fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.AuxNs627 Λ → (∀ γ, (T γ).aux_sym_72 Λ) →
  U.AuxNs124 Λ (c * (n + 2))

def continuousExpEnnrealDef : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (T : Fin N → AuxNs444 X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.auxDef_10289 → AuxNs295 U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).AuxNs202 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).AuxNs202 κ fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def complexContinuousDef_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ φ' : X → ℝ),
  (∀ (T : AuxNs444 X n) (l l' : AuxStruct22 n → ℂ) (e : ℤ), T.AuxNs202 φ l → T.AuxNs202 φ' l' →
    T.AuxNs202 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : AuxNs444 X n) (e : ℤ), T.aux_sym_72 0 ∧ (T.aux_sym_72 φ → T.aux_sym_72 φ' → T.aux_sym_72 (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → AuxNs444 X n), U.auxDef_10289 → AuxNs295 U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).AuxNs202 φ l ∧ (T γ).AuxNs202 φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.aux_decl_379 φ ⊆ U.aux_decl_379 φ' ∧ (U.aux_sym_7037 φ → U.aux_sym_7037 φ') ∧
    (U.Le φ' φ → ∀ A : AuxStruct14 X, A.auxDef_70 U φ → A.auxDef_70 U φ'))

def auxDef_2953 : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ φ' B : X → ℝ), U.auxDef_10289 →
  (∀ ε > (0 : ℝ), U.aux_sym_7037 (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.aux_sym_7037 (φ' + ε • U.α)) → U.Le 0 B →
    U.aux_sym_7037 ((e : ℝ) • B - U.α) → U.aux_sym_7037 ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def complexContinuousLogDef : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.auxDef_10289 → (∀ i, U.AuxNs3221 (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.aux_sym_7037 Λ → ∃ g ∈ U.aux_decl_76 (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + aux_sym_273 y x)), g ≠ 0

def auxDef_8097 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : AuxStruct14 X) (κ Λ : X → ℝ),
  U.mvpolyEvalDef_9 → A.auxDef_10442 U κ Λ → U.aux_decl_76 Λ ⊆ U.aux_decl_379 (κ + Λ)

variable [Algebra k ℂ]

def aux_decl_386 (A : AuxNs5089 k K n) {R : Subalgebra k K} (U : aux_sym_2191 (aux_sym_7939 R) n) (c : ℕ) (ω : Fin A.N → K) (φ : aux_sym_7939 R) : ℝ :=
  Real.log (aux_sym_1914 (φ.aux_sym_317 fun b => A.σ b ^ c * ω b)) - c * U.α φ

def AuxNs28.aux_sym_7269 (P : AuxNs28 K) {R : Subalgebra k K} (φ : aux_sym_7939 R) : ℝ := Real.log (1 + aux_sym_1914 (φ.aux_sym_317 (P.w 4)))

def subalgebraComplexDerivDef_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : AuxNs5089 k K n)
  (R : Subalgebra k K) (U : aux_sym_2191 (aux_sym_7939 R) n), A.auxDef_9412 c → A.AuxNs1035 R → DerivationStruct U A.auxDef_261 A.D →
  (∀ ω, auxDef_7880 A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.AuxNs670 (aux_decl_386 A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.AuxNs2932 b T → T.AuxNs6217 U → T.AuxNs202 (aux_decl_386 A U c ω) (aux_sym_7939.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.AuxNs2932 b T → T.AuxNs6217 U → (∀ s ∈ R, DifferentiableOn ℂ (aux_sym_7939.val s ∘ T.ι) T.aux_sym_94) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.AuxNs202 (fun φ => Real.log (aux_sym_1914 (φ.aux_sym_317 w))) (aux_sym_7939.val s ∘ T.ι)

def subalgebraComplexDef_7 (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : AuxNs5089 k K n), AuxNs28 K → (Fin A.N → Fin n → ℕ) → aux_sym_2191 (aux_sym_7939 R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : AuxNs28 K) (A : AuxNs5089 k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : aux_sym_2191 (aux_sym_7939 R) n), (∀ b, P.AuxNs2198 (A.ring b) (A.z b) (a b) (l b)) →
    A.auxDef_9412 c → auxDef_7880 A c (auxDef_8304 A a) → (auxDef_7880 A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.AuxNs1035 R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → DerivationStruct U A.auxDef_261 A.D → 0 < P.m → Q A P a U c

def prodDef_58 : Prop := subalgebraComplexDef_7 fun A P a U c => (∀ i, U.AuxNs670 (P.aux_decl_202 i)) ∧ U.AuxNs670 P.aux_sym_7269 ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → AuxNs444 _ _) (aux_sym_6518 ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.continuousDef_25 (aux_sym_7939.aux_sym_317 ![0, 1]) ∧ aux_decl_856 U (aux_sym_7939.aux_sym_317 ![0, 1]) aux_sym_6518 T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.AuxNs670 ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.AuxNs670 (aux_decl_386 A U c (auxDef_8304 A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).AuxNs202 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).AuxNs202 (aux_decl_386 A U c (auxDef_8304 A a)) fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a (b γ)) ζ) ∧
      (T γ).aux_sym_72 U.α ∧ (T γ).aux_sym_72 ((P.m : ℝ) • ψ) ∧ (T γ).aux_sym_72 (aux_decl_386 A U c (auxDef_8304 A a)) ∧
      (T γ).aux_sym_72 P.aux_sym_7269 ∧ ∀ i, (T γ).aux_sym_72 (P.aux_decl_202 i)

def target (A : AuxNs5089 k K n) (P : AuxNs28 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : aux_sym_2191 (aux_sym_7939 R) n)
    (c M j e r : ℕ) : aux_sym_7939 R → ℝ :=
  (M : ℝ) • aux_decl_386 A U c (auxDef_8304 A a) - (j : ℝ) • (P.aux_decl_202 0 - P.aux_decl_202 1) - (e : ℝ) • P.aux_decl_202 4 + (r : ℝ) • P.aux_sym_7269

def auxDef_3511 : Prop := subalgebraComplexDef_7 fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : AuxStruct14 _, 0 < n → B.auxDef_70 U P.ψ →
  B.auxDef_11063 U P.θ → U.AuxNs324 P.θ → (∀ ε > (0 : ℝ), U.aux_sym_7037 (aux_decl_386 A U c (auxDef_8304 A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.aux_decl_76 (target A P a U c M j e r) ⊆ U.aux_decl_379 (target A P a U c (M + 1) j e r)

def auxDef_11237 : Prop := subalgebraComplexDef_7 fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.aux_decl_379 (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (auxDef_8304 A a b) ^ M

structure AuxStruct184 : Prop where
  aux_sym_8186 : AuxNs263
  point : auxDef_8153
  aux_sym_5960 : AuxNs5459.AuxNs376.AuxNs6543
  aux_sym_3263 : AuxNs5459.AuxNs2882
  aux_sym_1508 : derivationDef_119
  away : subalgebraDef_9
  aux_sym_10485 : auxDef_9999
  aux_sym_10806 : intermediateFieldSubalgebraDef_2
  two : derivationSubalgebraDef
  glue : AuxNs1830
  aux_sym_7269 : aux_sym_6058
  aux_sym_2615 : derivationSubalgebraComplexDef_4
  projection : AuxNs318
  aux_sym_2006 : auxDef_7516
  aux_sym_8105 : auxDef_13183
  common : measureComplexNhdsDef
  aux_sym_8886 : complexContinuousDistDef_4
  cover : integralContinuousNormDef
  integral : integralDistNormDef
  limit : continuousNormExpDef
  level : AuxNs3762
  bound : auxDef_7614
  fld_2996 : auxDef_7180
  aux_sym_9253 : AuxNs896.prodDef_14
  aux_sym_889 : AuxNs896.continuousProdDef
  positive : auxDef_11865

def auxDef_11339 : Prop := AuxStruct184 → auxDef_11526
def auxDef_10595 : Prop := AuxStruct184 → auxDef_11526 → auxDef_7247
def auxDef_7913 : Prop := AuxStruct184 → auxDef_5636
def auxDef_12436 : Prop := AuxStruct184 → complexContinuousDef_4
def auxDef_7902 : Prop := AuxStruct184 → complexContinuousDef_4 → auxDef_2419
def auxDef_14078 : Prop := AuxStruct184 → continuousExpEnnrealDef
def auxDef_12886 : Prop := AuxStruct184 → auxDef_2953
def auxDef_9368 : Prop := AuxStruct184 → complexContinuousLogDef
def auxDef_6133 : Prop := AuxStruct184 → auxDef_8097
def auxDef_5362 : Prop := AuxStruct184 → subalgebraComplexDerivDef_2
def auxDef_1298 : Prop := AuxStruct184 → complexContinuousDef_4 → subalgebraComplexDerivDef_2 → prodDef_58
def auxDef_3213 : Prop := AuxStruct184 → complexContinuousDef_4 → auxDef_2419 → continuousExpEnnrealDef → auxDef_8097 → prodDef_58 → auxDef_3511
def auxDef_4255 : Prop := AuxStruct184 → prodDef_58 → auxDef_11237
def auxDef_11433 : Prop := AuxStruct184 → auxDef_7247 → auxDef_5636 → derivationProdDef → auxDef_2953 → complexContinuousLogDef → auxDef_3511 →
  auxDef_11237 → intermediateFieldDerivationAlgHomDef_9
def auxDef_1076 : Prop := intermediateFieldDerivationAlgHomDef_9 → auxDef_11920

theorem of_sum_lem_16 (loc : auxDef_11339) (atlas : auxDef_10595) (cocycles : auxDef_7913) (frame : derivationProdDef)
    (principal : auxDef_12436) (exact : auxDef_7902) (finite : auxDef_14078) (sum : auxDef_12886)
    (adjoint : auxDef_9368) (base : auxDef_6133) (weights : auxDef_5362) (aux_sym_2006 : auxDef_1298)
    (aux_sym_5639 : auxDef_3213) (form : auxDef_4255) (aux_sym_4531 : auxDef_11433) (h : AuxStruct184) : intermediateFieldDerivationAlgHomDef_9 :=
  have hd := aux_sym_2006 h (principal h) (weights h)
  aux_sym_4531 h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (aux_sym_5639 h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end aux_sym_5167.aux_sym_7962.Cone
