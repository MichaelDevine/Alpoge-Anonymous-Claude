import Proofs.MatrixLinear.CoreArithmeticNs50Gen

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def MatrixLinearStruct152 (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L], P K L

def IsMatrixLinearMemPred20 (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  MatrixLinearStruct152 fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def IsMatrixLinearEqPred1850 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def IsMatrixLinearPropPred114 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → CoreArithmeticNs226 K L}, ArtinGaloisNs3152 W f Q → Prop) : Prop :=
  IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) (ν : ArtinGaloisNs3152 W f Q), P ν

def MatrixLinearNs116 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, ConvexMeasureNs1152 K V.V x ↔ Transcendental (ResidueField W) (V.zmodZmodDef x)) ∧ ∀ x, ConvexMeasureNs1152 K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : MatrixLinearNs118 L W, WittSubspaceWeightNs2 W b.ring ∧ ∀ x, ¬ ConvexMeasureNs1152 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) < 1)) ∧
  ∀ Q : CoreArithmeticNs226 K L, WittSubspaceWeightNs2 W (SchemesCurvesStruct118 W Q) ∧ ∀ x, ¬ ConvexMeasureNs1152 K (SchemesCurvesStruct118 W Q) x ∧ (x ∈ SchemesCurvesStruct118 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((SchemesCurvesStruct118 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def ArtinGaloisNs8 : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => (tot_deg_sum_prod_exists_lem W f).Finite ∧ (tot_deg_sum_prod_exists_lem W f).Nonempty ∧ tot_deg_sum_prod_exists_lem W f⁻¹ = tot_deg_sum_prod_exists_lem W f ∧
  (∀ x, x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f ↔ ∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ tendsto_eq_lem_112 W.toSubring f ↔ x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) ∧
  (∀ x ∈ tendsto_eq_lem_112 W.toSubring f, ∃ p, IsMatrixLinearEqPred782 f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ tendsto_eq_lem_112 W.toSubring f) ∧
  (∀ V ∈ tot_deg_sum_prod_exists_lem W f, ∀ x ∈ V.V, ∃ s ∈ tendsto_eq_lem_112 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ tendsto_eq_lem_112 W.toSubring f) ∧
  ∀ y : ∀ V : Comp2 L W, V.PolynomialRingsStruct14, ∃ x, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V ∧ V.zmodZmodDef x = y V

def Frame : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, finrank (ResidueField W)⟮V.zmodZmodDef f⟯ V.PolynomialRingsStruct14 = finrank K⟮f⟯ L ∧
  (∀ y ∈ tendsto_eq_lem_112 W.toSubring f, (∀ β ∈ tendsto_eq_lem_112 W.toSubring f, ∀ p n, IsMatrixLinearEqPred782 f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ tendsto_eq_lem_112 W.toSubring f) ∧
    (∀ a a', IsMatrixLinearEqPred782 f (β a * β a') (p a a')) ∧ IsMatrixLinearNeZeroPred60 W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → ∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (β.repr x a : L) ∈ V.V

def CombinatoricsGraphNs40 : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : tot_deg_sum_prod_exists_lem W f) => V.1.zmodZmodDef (e i)) ∧
      ∀ x, ArtinGaloisNs544 W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V

def IsDerivSumExistsPred4 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : Comp2 L W) x, ConvexMeasureNs1152 K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.PolynomialRingsStruct14 V.PolynomialRingsStruct14, δ (V.zmodZmodDef x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.zmodZmodDef (d y / d x) = δ (V.zmodZmodDef y)

def IsValIffPred6 : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, WittSubspaceWeightNs2 W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ core_arithmetic_eq_lem_236 W f U ↔ ∃ s ∈ tendsto_eq_lem_112 W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ tendsto_eq_lem_112 W.toSubring φ) ∧ core_arithmetic_eq_lem_236 W f⁻¹ U = core_arithmetic_eq_lem_236 W f U ∧ core_arithmetic_eq_lem_236 W f U ≤ U.toSubring ∧
  (∀ x ∈ core_arithmetic_eq_lem_236 W f U, U.valuation x = 1 → x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U) ∧ (∀ x, IsIntegral (core_arithmetic_eq_lem_236 W f U) x → x ∈ core_arithmetic_eq_lem_236 W f U) ∧
  (ConvexMeasureNs1152 K U f → core_arithmetic_eq_lem_236 W f U = U.toSubring) ∧
  (¬ ConvexMeasureNs1152 K U f → ∀ x ∈ core_arithmetic_eq_lem_236 W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', WittSubspaceWeightNs2 W U' → (core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U' ↔ ∀ x ∈ core_arithmetic_eq_lem_236 W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ core_arithmetic_eq_lem_236 W f U ∨ f'⁻¹ ∈ core_arithmetic_eq_lem_236 W f U → core_arithmetic_eq_lem_236 W f' U ≤ core_arithmetic_eq_lem_236 W f U ∧
    ∀ U', WittSubspaceWeightNs2 W U' → core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f U' → core_arithmetic_eq_lem_236 W f' U = core_arithmetic_eq_lem_236 W f' U'

def IsMatrixLinearExistsPred420 : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f →
  (∃ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f ∧ b.core_arithmetic_eq_lem_236 f = core_arithmetic_eq_lem_236 W f U) ∧ (∃ Q, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = core_arithmetic_eq_lem_236 W f U) ∧
  (∀ V ∈ tot_deg_sum_prod_exists_lem W f, core_arithmetic_eq_lem_236 W f U ≤ V.V.toSubring → ∃ P, MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f = core_arithmetic_eq_lem_236 W f U) ∧
    ∀ Q : CoreArithmeticNs226 K L, (∀ x ∈ core_arithmetic_eq_lem_236 W f U, Q.1 x ≤ 1) → core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = core_arithmetic_eq_lem_236 W f U

def IsMatrixLinearLePred18 : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f → ∀ x,
  (∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = core_arithmetic_eq_lem_236 W f U → x ∈ b.1.V) →
  (∀ Q : CoreArithmeticNs226 K L, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = core_arithmetic_eq_lem_236 W f U → Q.1 x ≤ 1) → x ∈ core_arithmetic_eq_lem_236 W f U

def IsMvpolyPolyAbsNeZeroPred : Prop := IsMatrixLinearEqPred1850 fun {_ L} _ _ _ W f => ∀ S ⊆ tot_deg_sum_prod_exists_lem W f, S.Nonempty →
  (∀ b b' : MatrixLinearNs118 L W, b.1 ∈ S → b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b'.1 ∈ S) → S = tot_deg_sum_prod_exists_lem W f

def ConvexMeasureNs280 : Prop := MatrixLinearStruct152 fun K L _ _ _ => (∀ D : CoreArithmeticNs1746 K L, 2 * (genus K L : ℤ) - 1 ≤ D.degree →
  (tensorLiouvilleDef_12 D : ℤ) + genus K L = D.degree + 1) ∧ ∀ D E : CoreArithmeticNs1746 K L, E ≤ D → 2 * (genus K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ MatrixLinearNs2008 D, ∃ x ∈ matrixDef_200 D, (α - fun _ => x) ∈ MatrixLinearNs2008 E

def IsWeightedHomogPrimeTotDegExistsPred : Prop := IsMatrixLinearEqPred1850 fun {K _} _ _ _ W f => (∀ (c : MatrixLinearNs1722 W f), (∀ U, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f →
    c.t (core_arithmetic_eq_lem_236 W f U) ≠ 0) ∧ ∀ x ∈ matrixDef_200 c.D, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) →
  (∀ U, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f → x / c.t (core_arithmetic_eq_lem_236 W f U) ∈ core_arithmetic_eq_lem_236 W f U) ∧ c.IsPolynomialRingsExistsPred340 fun V => V.zmodZmodDef x) ∧
  (∃ c : MatrixLinearNs1722 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (val_iff_lem_160 K f)⁻ ∧
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f, c.E V = (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f))⁻) ∧
  ∀ (c c' : MatrixLinearNs1722 W f) (n : ℤ), ∃ c'' : MatrixLinearNs1722 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def IsSchemesCurvesLePred42 : Prop := IsMatrixLinearEqPred1850 fun {K L} _ _ _ W f => ∀ (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)),
  (∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f) → c.D.degree + ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (c.E V).degree + ((genus K L : ℤ) - 1) + (N.image fun b => b.core_arithmetic_eq_lem_236 f).card

def PolynomialRingsNs34 : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f _ Q} ν => 2 * (genus K L : ℤ) - 2 = ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : MatrixLinearNs118 L W, b''.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = b''.core_arithmetic_eq_lem_236 f → b'' = b ∨ b'' = b') ∧
  (∀ c : MatrixLinearNs1722 W f, c.D.degree = ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (c.E V).degree) ∧
  ∃ ν' : ArtinGaloisNs3152 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.core_arithmetic_eq_lem_14220 = ν.core_arithmetic_eq_lem_14220

def Lift : Prop := IsMatrixLinearPropPred114 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : MatrixLinearNs1722 W f) (S : Set (Comp2 L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b = b') →
  (∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ∉ S → 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree) →
    ∀ y, c.IsPolynomialRingsExistsPred340 y → ∃ x ∈ matrixDef_200 c.D, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V ∧ V.zmodZmodDef x = y V

def IsArtinGaloisPropPred : Prop := IsMatrixLinearEqPred1850 fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (tendsto_eq_lem_112 W.toSubring f : Set L) ∧
  ∀ x ∈ tendsto_eq_lem_112 W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def CoreArithmeticEvalNs : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : Comp2 L W, V.PolynomialRingsStruct14,
  (∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ tendsto_eq_lem_112 W.toSubring f, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef x = y V) ∧
  ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b ∉ ν.N → ∀ Q : CoreArithmeticNs226 K L, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = b.core_arithmetic_eq_lem_236 f →
    (∃ c : MatrixLinearNs1722 W f, c.D = IsConvexMeasureExistsPred2 Q ∧ c.E b.1 = IsConvexMeasureExistsPred2 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.core_arithmetic_eq_lem_236 f, b.2.nat_deg_exists_lem (b.1.zmodZmodDef u) = 1 → Q.1 u < 1 → Q.nat_deg_exists_lem u = 1 ∧
      ∀ Q' : CoreArithmeticNs226 K L, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q') = b.core_arithmetic_eq_lem_236 f → Q'.1 u < 1 → Q' = Q

def CoreArithmeticNs202 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ tot_deg_sum_prod_exists_lem W f = ⋃ x ∈ s, tot_deg_sum_prod_exists_lem W x ∧ ∀ U, WittSubspaceWeightNs2 W U → ∀ x ∈ s, x ∈ core_arithmetic_eq_lem_236 W f U ∨ x⁻¹ ∈ core_arithmetic_eq_lem_236 W f U

def IsTendstoNeZeroPred4 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (CoreArithmeticNs226 K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (genus K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (genus K L : ℤ) - 2 + A.card)

def CoreArithmeticNs2408 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L), Function.Injective Q →
  ∃ f, Nonempty (ArtinGaloisNs3152 W f Q)

def MatrixLinearFieldNs2 : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * genus K L + m → ¬ ν.IsStable →
  ∃ f', Nonempty (ArtinGaloisNs3152 W f' Q) ∧ (tot_deg_sum_prod_exists_lem W f').ncard < (tot_deg_sum_prod_exists_lem W f).ncard

def ArtinGaloisStruct368 : Prop := IsMatrixLinearPropPred114 fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : MatrixLinearNs1722 W f,
  (∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g + 2 * ν.mvpolyPolyDef_276 V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : ArtinGaloisNs3152 W f' Q),
    val_iff_lem_160 _ η + c.D = (val_iff_lem_160 _ f')⁻ ∧ tot_deg_sum_prod_exists_lem W f' = tot_deg_sum_prod_exists_lem W f ∧ ν'.N = ν.N ∧ ν'.core_arithmetic_eq_lem_14220 = ν.core_arithmetic_eq_lem_14220 ∧ ν'.ConvexMeasureAlgebraNs ∧
      ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation η = 1 ∧ (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f'))⁻.degree = (c.E V).degree

def ComplexAnalyticNs64.IsCoeffNeZeroPred4 {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : ComplexAnalyticNs64 K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ tendsto_eq_lem_112 W.toSubring c.φ ∧ tendsto_eq_lem_112 W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def Plane : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f m _} ν => ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → ∃ a ∈ W, b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1) →
  ∃ c : ComplexAnalyticNs64 K L m, c.φ = f ∧ c.IsCoeffNeZeroPred4 W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def IsDerivMvpolyPolyNeZeroPred {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : CoreArithmeticNs1746 K L) (φ η : L) : Prop := (∀ V ∈ tot_deg_sum_prod_exists_lem W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : CoreArithmeticNs226 K L, P.1 φ ≤ 1 → P.nat_deg_exists_lem η = -(k • D) P

def WittSubspaceNs1084 : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f m Q} ν => ν.ConvexMeasureAlgebraNs → ∀ (d : Derivation K L L) C, d ≠ 0 → SchemesCurvesNs732 d C →
  (∃ ν' : ArtinGaloisNs3152 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.core_arithmetic_eq_lem_14220 = ν.core_arithmetic_eq_lem_14220 ∧ ν'.ConvexMeasureAlgebraNs) ∧ (∃ c : MatrixLinearNs1722 W f,
    c.D = C + ∑ j, IsConvexMeasureExistsPred2 (Q j) + val_iff_lem_160 K (d f) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (c.E V).degree = 2 * V.g - 2 + ν.mvpolyPolyDef_276 V) ∧
  ∀ k η, IsDerivMvpolyPolyNeZeroPred W d k (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)) f η → ∀ U, WittSubspaceWeightNs2 W U → ¬ ConvexMeasureNs1152 K U f → f ∈ U → ∃ c : ComplexAnalyticNs64 K L m,
    c.φ = f ∧ c.IsCoeffNeZeroPred4 W U ∧ c.CoreArithmeticNs3170 W.toSubring Q ∧ IsMatrixLinearNeZeroPred60 (c.ring W.toSubring) (η / c.log_eq_lem_2 Q d ^ k)

def CoreArithmeticNs2236 : Prop := IsMatrixLinearPropPred114 fun {K L} _ _ _ {W f m Q} ν => ν.ConvexMeasureAlgebraNs → ∀ (d : Derivation K L L) C, d ≠ 0 → SchemesCurvesNs732 d C →
  ∀ k η, IsDerivMvpolyPolyNeZeroPred W d k (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)) f η → ∃ (c : ComplexAnalyticNs64 K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.IsCoeffNeZeroPred4 W ⊤ ∧ c.CoreArithmeticNs3170 W.toSubring Q ∧ IsMatrixLinearNeZeroPred60 (c.ring W.toSubring) (η / c.log_eq_lem_2 Q d ^ k)

def Generate : Prop := IsMatrixLinearPropPred114 fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f))⁻.degree) →
    tendsto_eq_lem_112 W.toSubring f ≤ gen W.toSubring {x | x ∈ matrixDef_200 (2 • (val_iff_lem_160 K f)⁻) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V}

def CombinatoricsGraphNs148 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * genus K L + m → d ≠ 0 → ∃ Δ : SchemesCurvesNs262 K L m, Δ.CoreArithmeticNs3170 W.toSubring Q d 16

def IsDerivCoeffDegIffPred : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) (R : Subring K) (c : ComplexAnalyticNs64 K L m),
  c.CoreArithmeticNs3170 R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def IsMatrixLinearExistsPred4 {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def CoreArithmeticNs48 : Prop := MatrixLinearStruct152 fun K L _ _ _ => (∀ (s : Set L) y, IsMatrixLinearExistsPred4 fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → CoreArithmeticNs226 K L) d k (Δ : SchemesCurvesNs262 K L m), (IsMatrixLinearExistsPred4 fun R => Δ.CoreArithmeticNs3170 R Q d k) ∧ ∀ R R', Δ.CoreArithmeticNs3170 R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def AbelianHeightsNs4 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) d k (Δ : SchemesCurvesNs262 K L m), d ≠ 0 →
  Δ.CoreArithmeticNs3170 W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = tendsto_eq_lem_112 W.toSubring (Δ.φ b)) ∧ ∀ y, ArtinGaloisNs544 W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : Comp2 L W) x, ConvexMeasureNs1152 K V.V x → y / d x ^ k ∈ V.V

def PolynomialRingsStruct176 : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def IsMatrixLinearNeZeroPred68 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) d k (Δ : SchemesCurvesNs262 K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.CoreArithmeticNs3170 R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (convexMeasureDef_748 (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (convexMeasureDef_748 (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def LinIndepStruct : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, ArtinGaloisNs544 W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (mvpoly_poly_finrank_eq_zero_lem ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, mvpoly_poly_finrank_eq_zero_lem ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ mvpoly_poly_finrank_eq_zero_lem ρ j ∧ ∀ a, ArtinGaloisNs544 (mvpoly_poly_finrank_eq_zero_lem ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def PolynomialRingsStruct268 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) (d : Derivation K L L) (Δ : SchemesCurvesNs262 K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * genus K L + m → d ≠ 0 → Δ.CoreArithmeticNs3170 ⊤ Q d 16 →
    ∃ A : MatrixLinearNs52 Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (mvpoly_poly_finrank_eq_zero_lem A.ρ j : Set K)

end Arithmetic2.CoreArithmeticNs50
