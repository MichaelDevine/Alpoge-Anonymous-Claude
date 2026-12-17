import Proofs.MvPolynomial.MvpolyMatrixLinIndep5
import Proofs.NumberField.NumberFieldMvpolyPoly119
import Proofs.General.AuxLemmas1322

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial _root_.NumberField _root_.aux_sym_4157 aux_sym_5167.V.aux_sym_7037
  aux_sym_5167.V.AuxNs5038.AuxNs609
open Fintype (card)

def mvpolyAevalDef_104 {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |aux_sym_6637 e v (ξ i)| ≤ |aeval e (ξ i)| ∧ mvpolyPrimeAevalDef_13 M e v (ξ i)) → v = 0

def mvpolyAevalDef_83 {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def mvpolyOptionDef_11 (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def AuxNs6667 : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, mvpolyAevalDef_104 ξ c M (e j)) →
  (∀ j, mvpolyAevalDef_83 ξ η (e (some j)) (e none)) → ∃ aux_sym_3630 : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ mvpolyAevalDef_7 (mvpolyOptionDef_11 k ξ) (fun l => e l.1 l.2) M ρ aux_sym_3630

def AuxNs1917 : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, aux_sym_388 c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        mvpolyAevalDef_83 ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def mvpolyExpCardDef_2 : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, aux_sym_388 (2 ^ a) (ξ i)) →
  c ≤ aux_sym_8097 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ aux_sym_9341 (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, mvpolyAevalDef_104 ξ c M fun l => e j l) →
  (∀ j, mvpolyAevalDef_83 ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    logDef_88 m (aux_sym_9341 (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def mvpolyExpFinsetDef_4 : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, aux_sym_388 (2 ^ a) (ξ i)) → c ≤ aux_sym_8097 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (aux_sym_8097 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ mvpolyAevalDef_104 ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def auxDef_9174 (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def auxDef_11063 {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), AuxNs5212 w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (aux_sym_6637 (aux_decl_325 z) (aux_sym_1606 z β) (ξ i)) ≤
      Λ * w (aeval (aux_decl_325 z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * aux_sym_6637 z β x) ≤ Λ

def mvpolySumDef_33 {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → auxDef_11063 B ξ (∑ a, C (lam a) * X a)

def mvpolyOptionDef_14 : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  aux_sym_388 ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, aux_sym_388 (aux_sym_8097 2 ((g + 2) ^ 4)) (ξ i)) ∧
        auxDef_11063 (aux_sym_8097 2 ((g + 2) ^ 2)) ξ x

def mvpolyCardDef_2 : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, aux_sym_388 (aux_sym_8097 2 ((g + 3) ^ 4)) (ξ i)) ∧ mvpolySumDef_33 (aux_sym_8097 2 ((g + 3) ^ 2)) g ξ

def numberFieldMvpolyPolyDef_10 : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      mvpolySumDef_33 B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → AuxNs2405.polyPrimeComplexDef m (τ (z a)) →
      (aux_decl_325 z = fun i => (e i : F)) →
  ((aux_sym_1606 z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, mvpolyPrimeAevalDef_13 (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def mvpolyPolyComplexDef_18 : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      mvpolySumDef_33 B (n + 1) ξ → AuxNs2405.aux_decl_161 m π z →
  (minpoly ℚ (z 0)).natDegree = d → mvpolyAevalDef_104 ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def complexNormExpDef_4 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (aux_sym_8097 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, AuxNs2405.aux_decl_161 m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def auxDef_6899 : Prop := AuxNs5023.finrankPrimeDef fun g => aux_sym_8097 6 (7 * (g + 4) ^ 4)

def auxDef_5519 : Prop := aux_sym_2335.AllCountsWithInternal fun g => aux_sym_8097 6 ((g + 2) ^ 27)

def AuxNs575 : Prop := AuxNs3435 → mvpolyExpCardDef → AuxNs6667 → mvpolyExpCardDef_2
def AuxNs2810 : Prop := AuxNs3483 → AuxNs1917 → mvpolyExpCardDef_2 → mvpolyExpFinsetDef_4
def AuxNs3970 : Prop := AuxNs3435 → mvpolyOptionAevalDef_8 → mvpolyCardCoeffDef fun g => auxDef_9174 (2 * g + 1)
def AuxNs3703 : Prop := AuxNs3435 → AuxNs697 → AuxNs2880 → AuxNs308 → AuxNs4155 →
  (mvpolyCardCoeffDef fun g => auxDef_9174 (2 * g + 1)) → mvpolyOptionDef_14
def AuxNs3843 : Prop := AuxNs3435 → mvpolyOptionDef_14 → mvpolyCardDef_2
def AuxNs5520 : Prop := AuxNs2616.aux_sym_340.AuxNs5228 → AuxNs2405.numberFieldPlacePolyDef_10 →
    AuxNs3156 → AuxNs6643 →
    numberFieldMvpolyPolyDef_10
def AuxNs2842 : Prop := AuxNs3156 → AuxNs4810 → numberFieldPolyRingHomDef_4 → numberFieldMvpolyPolyDef_10 →
    mvpolyPolyComplexDef_18
def auxDef_6518 : Prop :=
  AuxNs5706 → mvpolyCardDef_2 → mvpolyPolyComplexDef_18 → mvpolyExpFinsetDef_4 → complexNormExpDef_4
def AuxNs4947 : Prop := AuxNs2405.numberFieldRingHomPrimeDef_2 → intermediateFieldNumberFieldFinrankDef_21 →
    complexNormExpDef_4 →
    auxDef_6899
def AuxNs6396 : Prop := auxDef_6899 → auxDef_5519

structure AuxStruct341 : Prop where
  aux_sym_8186 : AuxNs3435
  aux_sym_5528 : AuxNs2616.AuxNs370.placeIdealDef_3
  aux_sym_7738 : AuxNs2616.aux_sym_340.AuxNs5228
  radical : AuxNs2405.numberFieldPlacePolyDef_10
  discriminant : AuxNs2405.numberFieldRingHomPrimeDef_2
  generated : intermediateFieldNumberFieldFinrankDef_21
  aux_sym_4606 : AuxNs5706
  short : expDef_15
  roots : AuxNs609.AuxNs5867
  mono : aux_sym_9190.AuxNs4048.matrixDef_47

structure AuxNs5867 : Prop where
  cut : aux_sym_9120
  aux_sym_2690 : AuxNs4598
  aux_sym_5421 : AuxNs4308
  height : AuxNs4646
  step : AuxNs4440
  frames : AuxNs5931
  aux_sym_2021 : AuxNs5428
  avoid : AuxNs3483
  aux_sym_9998 : AuxNs6667
  cells : AuxNs1917
  cluster : AuxNs575
  count : AuxNs2810
  aux_sym_4807 : AuxNs3970
  speed : AuxNs3703
  linear : AuxNs3843
  integral : AuxNs5520
  aux_sym_2534 : AuxNs2842
  minimal : auxDef_6518
  core : AuxNs4947
  all : AuxNs6396

theorem aux_lem_1253 (k : AuxStruct341) (s : AuxNs5867) (aux_sym_2624 : aux_sym_9190.AuxNs4048.auxDef_12697) :
    auxDef_5519 :=
  have aux_sym_2021 := s.aux_sym_2021 k.aux_sym_8186 k.short
      (s.frames s.cut (s.step s.aux_sym_2690 (s.aux_sym_5421 k.aux_sym_5528) k.mono s.height aux_sym_2624))
  have linear := s.linear k.aux_sym_8186 (s.speed k.aux_sym_8186 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.aux_sym_4807 k.aux_sym_8186 (k.roots.roots k.aux_sym_8186)))
  s.all (s.core k.discriminant k.generated (s.minimal k.aux_sym_4606 linear
    (s.aux_sym_2534 k.roots.aux_sym_939 k.roots.aux_sym_1606 k.roots.split
    (s.integral k.aux_sym_7738 k.radical k.roots.aux_sym_939 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.aux_sym_8186 aux_sym_2021 s.aux_sym_9998))))

end aux_sym_4781.aux_sym_2335.AuxStruct14
