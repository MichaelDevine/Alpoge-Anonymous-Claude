module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace aux_sym_4157

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def mvpolyFinsetEvalDef_7 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (aux_sym_9553 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def numberFieldMvpolyAevalDef_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  intermediate_field_fld_3 : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def aux_sym_7565 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def AuxNs2595 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.aux_sym_7565 b)) (y : P.K) : Prop :=
  ∃ s : P.aux_sym_7565 b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.aux_sym_7565 b

def aevalDef_2 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.aux_sym_7565 b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.AuxNs2595 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.AuxNs2595 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def aux_sym_10671 (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.aux_sym_1508 j (u i) / u i).det

def prodDef_20 (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.AuxNs2595 b q (c a)) ∧ (∀ a e i, P.aevalDef_2 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.aux_sym_10671 (u a e)

noncomputable def logSumDef_13 {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure AuxNs5284 {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  aux_sym_6316 : ∀ i, P.x i ∈ A
  aux_sym_4011 : ∀ i, f i ∈ A

def numberFieldFinrankAlgHomDef_32 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.AuxNs5284 f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.aux_sym_4011 i⟩) / d ≤ m * P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def auxDef_7018 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.AuxNs5284 f) (C : ℝ), P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => C * (1 + L)

def auxDef_9005 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ ε > 0, ∃ U : P.AuxNs5284 f, ∀ d, ∃ C : ℝ, P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => C * (1 + L)

def auxDef_11775 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.AuxNs5284 f) (C : ℝ), P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => m * (L / d) + C

def auxDef_8874 : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.prodDef_20 m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.AuxNs5284 f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.logSumDef_13 fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩

end aux_sym_4157
