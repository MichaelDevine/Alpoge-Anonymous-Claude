import Proofs.NumberField.NumberFieldPlaceMvpoly56
import Proofs.IntermediateField.IntermediateFieldValuationDerivation37

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

def numberFieldDef_40 (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] (n : ℕ),
    AuxNs1909 F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K]
  [AuxNs699 aux_sym_7787 K] (n : ℕ) (C : AuxNs1909 F K n), p F K n C

def auxDef_5274 (p : ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] (_ : Frame aux_sym_7787 K) (s : ℕ), (Fin s → aux_sym_7787) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787),
    AuxNs364 X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ} (C : AuxNs1909 F K n)
  (β : Valuation aux_sym_7787 ℝ≥0) (X : Frame aux_sym_7787 K) {s : ℕ} (b : Fin s → aux_sym_7787) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure AuxStruct207 (N : ℕ) : Prop where
  branch : AuxNs364 X b
  points : AuxNs395 F b
  rat : C.AuxNs243 F X.x
  le : aux_sym_377 X + s ≤ N

def AuxNs1402 : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def AuxNs397 (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, AuxNs444 β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure aux_sym_8606 (ν : ℕ) : Prop where
  aux_sym_3679 : ∀ w ∈ W, aux_sym_7087 (aux_decl_53 β) X b w (G w) 0
  low : AuxNs1402 β X W G
  thin : AuxNs397 β X b W G ν

abbrev aux_sym_192 (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def AuxNs458 [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue aux_sym_7787 ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, aux_sym_7087 v X b w (G w) (t * κ l)

end

def linIndepSumDef_2 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame aux_sym_7787 K, C.AuxNs243 F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → aux_sym_7787), LinearIndependent aux_sym_7787 e → (∀ i, C.AuxNs243 F (e i)) →
    C.AuxNs243 F (∑ i, a i • e i) → ∀ i, AuxStruct101 F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → aux_sym_7787) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.AuxNs243 F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def auxDef_13403 : Prop := AuxNs2638 → AuxNs1230 → linIndepSumDef_2

def ringHomAlgHomDef_35 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s N : ℕ) (b : Fin s → aux_sym_7787),
  AuxStruct207 C X b N → C.AuxNs243 F (aux_sym_310 X b) ∧ ∀ φ, C.AuxNs243 F φ → traceAevalDef X φ → ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787,
    (aux_sym_79 X φ).map (γ : aux_sym_7787 →+* aux_sym_7787) = aux_sym_79 X φ
def AuxNs1283 : Prop := Val.AuxNs263 → ringHomAlgHomDef_35

def algHomDef_89 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s N : ℕ) (b u : Fin s → aux_sym_7787),
  AuxStruct207 C X b N → (∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.AuxNs243 F η → AuxStruct101 F (aux_sym_352 X b u η)
def AuxNs4984 : Prop := AuxNs1230 → Val.AuxNs263 → ringHomAlgHomDef_35 → algHomDef_89

def aux_decl_748 : Prop := ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (X : Frame aux_sym_7787 K),
  (∀ g w : ℕ, aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → 2 ≤ w → finrank aux_sym_7787 (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span aux_sym_7787 (.range e) = X.R w 0 → LinearIndependent aux_sym_7787 e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame aux_sym_7787 K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, auxDef_7111 X A w φ → auxDef_7111 Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span aux_sym_7787 (.range e) = X.R w 0 →
      Submodule.span aux_sym_7787 (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def auxDef_11177 : Prop := AuxNs2638 → aux_decl_748

def placeDef_28 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame aux_sym_7787 K) (g ν : ℕ) (l : FinitePlace F),
  C.AuxNs243 F X.x → C.AuxNs243 F Y.x → auxDef_2616 C X g l ν → auxDef_2616 C Y g l ν
def auxDef_6997 : Prop := linIndepSumDef_2 → aux_decl_748 → placeDef_28

def finsetSumDef_151 : Prop := ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (e p : ℕ → aux_sym_7787) (n : ℕ) (z : aux_sym_7787) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def auxDef_2905 : Prop := finsetSumDef_151

def finsetEvalSumDef_2 : Prop := auxDef_5274 fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : aux_sym_9762 aux_sym_7787 K, Q.aux_decl_218 0 X.x →
  Q.val X.x ∉ Set.range b → Q.aux_decl_218 0 φ ∧ ∃ e : ℕ → aux_sym_7787, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (aux_sym_377 X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (aux_sym_377 X - j) = 0
def auxDef_2780 : Prop := AuxNs2638 → Val.AuxNs263 → sumDef_3 → finsetEvalSumDef_2

def integralPolyComplexDef : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def auxDef_13954 : Prop := integralPolyComplexDef

def ringHomComplexNormDef_14 : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ numberFieldDef_40 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame aux_sym_7787 K)
  (s : ℕ) (b : Fin s → aux_sym_7787) (σ : aux_sym_7787 →+* ℂ), AuxStruct207 C Y b N → ∀ φ ∈ X.R m 0, integralPolyTraceDef C X σ m φ →
    ∀ Q : aux_sym_9762 aux_sym_7787 K, Q.aux_decl_218 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def auxDef_6825 : Prop := Val.AuxNs263 → aux_decl_748 → finsetSumDef_151 → finsetEvalSumDef_2 → integralPolyComplexDef → ringHomComplexNormDef_14

def valuationAlgHomNnrealDef_17 : Prop := auxDef_5274 fun K _ _ X _ _ => ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (β : Valuation aux_sym_7787 ℝ≥0) (N : ℕ),
  ⇑v = aux_decl_53 β → aux_sym_377 X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → algHomDef_30 μ.valuationSubring v ∧
    (∀ a, μ (algebraMap aux_sym_7787 K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (auxDef_7111 X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (auxDef_7111 X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def auxDef_12392 : Prop := Val.AuxNs263 → valuationAlgHomNnrealDef_17

def auxDef_12663 : Prop := auxDef_5274 fun K _ _ X _ b => ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (N m : ℕ), IsNonarchimedean v →
  aux_sym_377 X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, algHomDef_30 V v → auxDef_7111 X V m φ) → ∀ Q : aux_sym_9762 aux_sym_7787 K, Q.aux_decl_218 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def auxDef_6944 : Prop := Val.AuxNs263 → finsetSumDef_151 → finsetEvalSumDef_2 → valuationAlgHomNnrealDef_17 → auxDef_12663

def auxDef_10671 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s N : ℕ) (b : Fin s → aux_sym_7787)
  (β : Valuation aux_sym_7787 ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), AuxStruct207 C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, AuxNs444 β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.AuxNs243 F φ} ∈ T}.Finite
def auxDef_4541 : Prop := Val.AuxNs263 → ringHomAlgHomDef_35 → auxDef_10671

def AuxNs1902 : Prop := auxDef_5274 fun K _ _ X _ _ => ∀ (β : Valuation aux_sym_7787 ℝ≥0) (N w : ℕ), aux_sym_377 X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : aux_sym_7787), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap aux_sym_7787 K a) < 1 →
    μ (ψ / θ ^ w - algebraMap aux_sym_7787 K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def auxDef_12754 : Prop := Val.AuxNs263 → AuxNs1902

def valuationSubmoduleLinIndepDef : Prop := auxDef_5274 fun K _ _ X _ b => ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (β : Valuation aux_sym_7787 ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = aux_decl_53 β → aux_sym_377 X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent aux_sym_7787 e → Submodule.span aux_sym_7787 (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → aux_sym_7787) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, algHomDef_30 V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → aux_sym_7087 v X b w e 0
def auxDef_6005 : Prop := Val.AuxNs263 → valuationSubmoduleLinIndepDef

def placeFinsetDef_2 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s N g ν : ℕ) (b : Fin s → aux_sym_7787)
  (l : FinitePlace F) (W : Finset ℕ), AuxStruct207 C X b N → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → auxDef_2616 C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.AuxNs243 F (G w j)) ∧
    ∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W G ν
def AuxNs2261 : Prop := AuxNs1230 → aux_decl_748 → valuationAlgHomNnrealDef_17 → auxDef_10671 → AuxNs1902 → valuationSubmoduleLinIndepDef → placeFinsetDef_2

def valuationMatrixNnrealDef : Prop := auxDef_5274 fun K _ _ X _ b => ∀ (β : Valuation aux_sym_7787 ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → aux_sym_8606 β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) aux_sym_7787,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → aux_sym_8606 β X b W G' ν
def auxDef_5955 : Prop := Val.AuxNs263 → valuationMatrixNnrealDef

def valuationNnrealDef_24 : Prop := auxDef_5274 fun K _ _ X _ b => ∀ (β : Valuation aux_sym_7787 ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : aux_sym_7787), 0 < n₀ → Odd n₁ → β q < 1 → aux_sym_8606 β X b (aux_decl_303 n₀ n₁) G ν →
    ∀ η ∈ aux_decl_334 (aux_decl_53 β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ aux_sym_7356 (aux_decl_53 β) X b 2 η (b i) ρ}.Finite
def auxDef_2908 : Prop := Val.AuxNs263 → aux_decl_748 → valuationNnrealDef_24

def placeDef_11 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue aux_sym_7787 ℝ) (l : FinitePlace F), C.AuxNs243 F X.x → AuxNs4698 v l →
  (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (G w j)) → ∀ η ∈ aux_decl_334 v X n₀ n₁ G (up q) ν,
    η ∈ aux_sym_113 (k := aux_sym_7787) v {η' ∈ aux_decl_334 v X n₀ n₁ G (up q) ν | C.AuxNs243 F η'}
def auxDef_4156 : Prop := AuxNs1230 → linIndepSumDef_2 → placeDef_11

def placeValuationLogDef : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (P : AuxNs72 F) (X : Frame aux_sym_7787 K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue aux_sym_7787 ℝ) (β : Valuation aux_sym_7787 ℝ≥0) (l : FinitePlace F), AuxStruct207 C X b N → AuxNs6129 F b u η →
  0 < n₀ → Odd n₁ → AuxNs4698 v l → ⇑v = aux_decl_53 β → q ≠ 0 → l q < 1 → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (G w j)) →
  aux_sym_8606 β X b (aux_decl_303 n₀ n₁) G ν → AuxNs306 v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def AuxNs6400 : Prop := Val.AuxNs263 → AuxNs3860 → algHomDef_89 → valuationNnrealDef_24 → placeDef_11 → placeValuationLogDef

def placeMatrixDetDef_2 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (X : Frame aux_sym_7787 K) (s N g ν : ℕ) (b : Fin s → aux_sym_7787)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue aux_sym_7787 ℝ) (t κ : ℝ),
  AuxStruct207 C X b N → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → auxDef_2616 C X g l ν →
  (∀ w ∈ W, ∀ j, C.AuxNs243 F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, aux_sym_7087 v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W (aux_sym_192 e c) ν
def auxDef_3799 : Prop := Val.AuxNs263 → linIndepSumDef_2 → aux_decl_748 → placeFinsetDef_2 → valuationMatrixNnrealDef → placeMatrixDetDef_2

def auxDef_3403 : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ numberFieldDef_40 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : AuxNs72 F)
  (X : Frame aux_sym_7787 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), AuxStruct207 C X b N →
  AuxNs6129 F b u η → aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)) →
  AuxNs458 F X b (aux_decl_303 n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ auxDef_2616 C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1) ∧
    (∀ k, ∀ w ∈ aux_decl_303 n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, aux_sym_225 l + aux_decl_142 F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, AuxNs4698 v l →
      AuxNs306 v X b n₀ n₁ (aux_sym_192 e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def auxDef_7305 : Prop := AuxNs1230 → Val.AuxNs263 → placeValuationLogDef → placeMatrixDetDef_2 → auxDef_3403

structure AuxStruct260 : Prop where
  form : aux_decl_748
  fld_2592 : placeDef_28
  eq : finsetEvalSumDef_2
  inf : ringHomComplexNormDef_14
  fin : auxDef_12663
  aux_sym_5773 : auxDef_3403

end aux_sym_5167.AuxNs6225.AuxNs9
