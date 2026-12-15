import Proofs.ArtinGalois.ArtinGaloisNs304Place

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Classical Arithmetic2.CoreArithmeticNs2070 Polynomial IntermediateField Module

section WittSubspaceNs958
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def MatrixLinearNs232 : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def core_arithmetic_eq_lem_2900 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def genus : ℕ := finrank k (core_arithmetic_eq_lem_2900 k K)
def points_2 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def ConvexMeasureNs64 (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def Mordell : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], MatrixLinearNs232 F K → genus F K = g → (points_2 F K).encard ≤ B
def ArtinGaloisNs490 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → ConvexMeasureNs64 f t y → genus k K = (f.natDegree - 1) / 2
def IsMatrixMatrixEqPred : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + genus k K = n * finrank k⟮t⟯ K + 1
def MvpolyPolyStruct348 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end WittSubspaceNs958

def IsMvpolyPolyFinrankExistsPred92 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), MatrixLinearNs232 k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ points_2 k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def ArtinGaloisNs1942 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ ConvexMeasureNs64 f t y
def IsInjNatDegEqPred : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], MatrixLinearNs232 k L →
  genus k L ≤ 1 → (points_2 k L).Nonempty → ArtinGaloisNs1942 k L
def IsNcardAbsExistsPred30 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], MatrixLinearNs232 k L →
  ∀ g : L, g ≠ 0 → {O ∈ points_2 k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def WittSubspaceNs8 : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, ArtinGaloisNs90 z c η Φ → ∃ H : CoreArithmeticNs228 D z c, H.MatrixLinearNs364 η
def IsArtinGaloisEqPred1852 : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, ArtinGaloisNs90 z c η Φ → ∀ H : CoreArithmeticNs228 D z c, H.MatrixLinearNs364 η → MatrixLinearNs1334 z c η
def CoreArithmeticNs144 : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, IsNormNeZeroPred12 p l → ArtinGaloisNs90 z c η Φ → ∀ H : CoreArithmeticNs228 D z c, H.MatrixLinearNs364 η →
  ∀ a ρ, ConvexMeasureNs1540 c a ρ → ∃ δ : F → F, ConvexMeasureNs14 p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def WittSubspaceNs1084 : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, IsNormNeZeroPred12 p l → ArtinGaloisNs90 z c η Φ → D z ≠ 0 →
  ∃ H : ComplexAnalyticNs64 l D z c, H.toCoreArithmeticNs228.MatrixLinearNs364 η ∧ MatrixLinearNs1334 z c η
def ConvexMeasureStruct48 : Prop := Over fun p _ F _ _ D => ∀ l z c (H : ComplexAnalyticNs64 l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ ConvexMeasureNs14 p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, matrixLinearDef_900 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def IsLogSuppCoeffExistsPred : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', ArtinGaloisNs90 z (0 : PadicAlgCl p) η Φ →
  MatrixLinearNs1334 z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, IsPolynomialRingsIffPred48 (w g) = 0) → (∀ t : PadicAlgCl p, matrixLinearDef_900 (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ core_arithmetic_eq_lem_236 z (0 : PadicAlgCl p) η, w g ≤ 1) → ConvexMeasureNs14 p w δ → ConvexMeasureNs14 p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def IsArtinGaloisNePred4 : Prop := Over fun _ _ _ _ _ D => ∀ α x y, FinPlaceStruct8 D α x y → α ^ 3 ≠ 27 → IsDerivNormExistsPred D
def CoreArithmeticNs3170 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, IsNormNeZeroPred12 p l → FinPlaceStruct8 D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (MatrixLinearNs52 l D)
def IsFinrankLePred46 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, IsNormNeZeroPred12 p l → FinPlaceStruct8 D α x y → 1 < ‖α‖ → Nonempty (MatrixLinearNs52 l D)
def CombinatoricsGraphNs42 (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (sum_eq_lem_2612 : (F → F) → Set F), base.Finite → (∀ δ, (sum_eq_lem_2612 δ).Finite) →
    ∃ C : Complex p K F D base sum_eq_lem_2612, Nonempty (Core C)
def TensorLiouvilleNs4 : Prop := Over fun p _ _ _ _ D => ∀ l, IsDerivNormExistsPred D → MatrixLinearNs52 l D → CombinatoricsGraphNs42 p D
def IsPrimeExistsPred234 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, ArtinGaloisNs2378 α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def ConvexMeasureNs16 (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → ConvexMeasureNs64 f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ points_2 k L, ∃ u, Place (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def ArtinGaloisNs80 : Prop := ConvexMeasureNs16 fun _ _ _ _ _ D => ∃ α x y, ArtinGaloisNs2378 α ∧ FinPlaceStruct8 D α x y
def ConvexMeasureNs70 : Prop := ConvexMeasureNs16 fun p _ _ _ _ D => IsDerivNormExistsPred D ∧ CombinatoricsGraphNs42 p D
def CoreArithmeticNs2430 : Prop := IsMvpolyPolyFinrankExistsPred92 ArtinGaloisNs1942

def IsMatrixLinearEqPred1614 : Prop := WittSubspaceNs8 → IsArtinGaloisEqPred1852 → CoreArithmeticNs144 → WittSubspaceNs1084
def IsArtinGaloisEqPred1994 : Prop := WittSubspaceNs1084 → ConvexMeasureStruct48 → IsLogSuppCoeffExistsPred → IsArtinGaloisNePred4 → CoreArithmeticNs3170
def IsMatrixLinearEqPred1498 : Prop := WittSubspaceNs1084 → ConvexMeasureStruct48 → IsLogSuppCoeffExistsPred → IsArtinGaloisNePred4 → IsFinrankLePred46
def IsArtinGaloisEqPred904 : Prop := IsPrimeExistsPred234 → ArtinGaloisNs80
def IsArtinGaloisEqPred1286 : Prop := IsPrimeNormExistsPred4 → ArtinGaloisNs80 → IsArtinGaloisNePred4 → CoreArithmeticNs3170 → IsFinrankLePred46 → TensorLiouvilleNs4 → ConvexMeasureNs70
def ArtinGaloisNs2418 : Prop := IsMatrixMatrixEqPred → ArtinGaloisNs490 → IsInjNatDegEqPred
def IsArtinGaloisEqPred626 : Prop := MvpolyPolyStruct348 → IsMvpolyPolyFinrankExistsPred92 fun _ _ _ _ _ => True
def IsHasDerivIffPred : Prop := (IsMvpolyPolyFinrankExistsPred92 fun _ _ _ _ _ => True) → Mordell → IsInjNatDegEqPred → CoreArithmeticNs2430

theorem polynomial_rings_eq_lem_6540 (h0 : IsPrimeNormExistsPred4) (h1 : WittSubspaceNs8) (h2 : IsArtinGaloisEqPred1852) (h3 : CoreArithmeticNs144) (h4 : IsMatrixLinearEqPred1614) (h5 : ConvexMeasureStruct48) (core_arithmetic_eq_lem_23628 : IsLogSuppCoeffExistsPred)
    (h7 : IsArtinGaloisNePred4) (h_dvd_hyp_98 : IsArtinGaloisEqPred1994) (h_eq_hyp_32 : IsMatrixLinearEqPred1498) (h_step_hyp_48100 : TensorLiouvilleNs4) (h_step_hyp_13094 : IsPrimeExistsPred234) (h12 : IsArtinGaloisEqPred904) (h13 : IsArtinGaloisEqPred1286) : ConvexMeasureNs70 :=
  h13 h0 (h12 h_step_hyp_13094) h7 (h_dvd_hyp_98 (h4 h1 h2 h3) h5 core_arithmetic_eq_lem_23628 h7) (h_eq_hyp_32 (h4 h1 h2 h3) h5 core_arithmetic_eq_lem_23628 h7) h_step_hyp_48100

theorem mvpoly_poly_ideal_prop_lem_8 (core_arithmetic_le_lem_4728 : MvpolyPolyStruct348) (core_arithmetic_le_lem_2850 : Mordell) (core_arithmetic_le_lem_3670 : IsMatrixMatrixEqPred) (core_arithmetic_le_lem_3792 : ArtinGaloisNs490) (h1 : ArtinGaloisNs2418) (h2 : IsArtinGaloisEqPred626)
    (h3 : IsHasDerivIffPred) : CoreArithmeticNs2430 := h3 (h2 core_arithmetic_le_lem_4728) core_arithmetic_le_lem_2850 (h1 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792)

end Arithmetic2.ArtinGaloisNs304
