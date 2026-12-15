import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open Matrix NumberField CategoryTheory AlgebraicGeometry

abbrev MatrixLinearNs726 : Type := ∀ N : ℕ+, ZMod N

abbrev ConvexMeasureNs60 (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure MatrixLinearNs780 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def CoreArithmeticNs522 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : matrixMatrixDef_220 j →+ ℤ, ∃ b : matrixMatrixDef_220 j, ∀ a : matrixMatrixDef_220 j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def CombinatoricsGraphNs14 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def MatrixLinearNs944 (r r' : Matrix κ κ MatrixLinearNs726) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def MatrixLinearNs1224 (r : Matrix κ κ MatrixLinearNs726) (c : MatrixLinearNs726) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def MatrixLinearNs512 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    MatrixLinearNs1224 (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → MatrixLinearNs1224 (ρ s) (χ s) E E

end

def MatrixLinearNs316 {K : schemesCurvesDef_174} (χ : primeDef_36 K →* MatrixLinearNs726) : Prop :=
  ∀ (s : primeDef_36 K) (N : ℕ+) (ζ : ArtinGaloisStruct462), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure SchemesCurvesNs684 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) (g : ℕ) where
  artin_galois_eq_lem_7100 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, artin_galois_eq_lem_7100)
  exp : (Fin g → ℂ) →+ SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462))
  period : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ
  complex : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ
  torsion : (ConvexMeasureNs60 g → ℚ) →+ SchemesCurvesStruct194 A
  law : primeDef_36 K →* Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) MatrixLinearNs726
  dim_eq : schemesCurvesDef_674 A = g
  val_fld_6328 : SchemesCurvesStruct172 parameter exp
  val_fld_1082 : MatrixLinearNs2484 period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : ConvexMeasureNs60 g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  prop_fld_370 : ∀ (s : primeDef_36 K) (N : ℕ+) (m m' : ConvexMeasureNs60 g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def IsSchemesCurvesExistsPred94 : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K], (∃ χ : primeDef_36 K →* MatrixLinearNs726, MatrixLinearNs316 χ) ∧
  ∀ (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ), Nonempty (SchemesCurvesNs684 A e (schemesCurvesDef_674 A)) ∧
    ∀ g (F : SchemesCurvesNs684 A e g) (N : ℕ+),
    ∃ Z : Finset ArtinGaloisStruct462, ∀ s : primeDef_36 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def SchemesCurvesNs18 : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A B : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) (g : ℕ)
  (F : SchemesCurvesNs684 A e g)
  (F' : SchemesCurvesNs684 B e g) (a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ), CombinatoricsGraphNs14 F.complex F'.complex a →
    (∀ s, ∃ a', CombinatoricsGraphNs14 F.complex F'.complex a' ∧ MatrixLinearNs944 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B),
        (∀ P, (φ P).schemesCurvesDef_356 = P.schemesCurvesDef_356 ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def IsSchemesCurvesEqPred280 : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) (g : ℕ)
  (F : SchemesCurvesNs684 A e g) χ,
  MatrixLinearNs316 χ → ∀ E k, MatrixLinearNs780 F.complex E k → MatrixLinearNs512 F.complex F.law χ E

def IsMatrixComputableCardExistsPred4 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (matrixMatrixDef_220 j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → CoreArithmeticNs522 j t.factorial → (∀ s, MatrixLinearNs780 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : matrixMatrixDef_220 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → matrixMatrixDef_220 j),
    MatrixLinearNs780 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def IsMatrixComputableCardExistsPred : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → CoreArithmeticNs522 j t.factorial → MatrixLinearNs780 j E t.factorial →
    MatrixLinearNs512 j ρ χ E →
  (∀ s a, CombinatoricsGraphNs14 j j a → ∃ a', CombinatoricsGraphNs14 j j a' ∧ MatrixLinearNs944 (ρ s) (ρ s) a a') →
  ∃ E', MatrixLinearNs780 j E' (H t).factorial ∧ ∀ s, MatrixLinearNs1224 (ρ s) (χ s) E' E'

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField

def IsDiscrFinrankMatrixLePred (b n : ℕ) (P : ∀ {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {e g},
    SchemesCurvesNs684 A e g → Prop) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) (g : ℕ)
    (F : SchemesCurvesNs684 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p → IsSchemesCurvesPropPred20 A w) → P F

def CombinatoricsGraphNs90 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  ComplexAnalyticNs12 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω,
    k • N *ᵥ z ∈ Λ

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : artinGaloisDef_1604} {A B : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (schemesCurvesDef_874 A) → Γ(A.X.left, U)} {t' : Fin (schemesCurvesDef_874 B) → Γ(B.X.left, U')}
  {u : (Fin (schemesCurvesDef_874 A) → ℂ) →+ AbelianHeightsNs338.schemesCurvesDef_846 A e} {u' : (Fin (schemesCurvesDef_874 B) →
    ℂ) →+ AbelianHeightsNs338.schemesCurvesDef_846 B e}

theorem schemes_curves_prop_lem_74 {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (h : SchemesCurvesNs526 φ)
    (x : SchemesCurvesStruct122 (U := U) t u)
    (x' : SchemesCurvesStruct122 (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, core_arithmetic_eq_lem_19234 h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := AbelianHeightsNs338.matrix_eq_lem_1340 h ⟨U, t, fun σ =>
    schemes_curves_eq_lem_928 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => schemes_curves_eq_lem_928 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem schemes_curves_prop_lem_700 {V} {s : Fin (schemesCurvesDef_874 A) →
    _} {v : _ →+ AbelianHeightsNs338.schemesCurvesDef_846 A e} (x : SchemesCurvesStruct122 (U := U) t u)
    (y : SchemesCurvesStruct122 (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (schemes_curves_prop_lem_74 (schemes_curves_eq_lem_446 A) x y).imp fun T h z =>
    Eq.trans (SchemesCurvesPointsNs2.ext ?_) (h z)
  have : schemesCurvesDef_524 (schemes_curves_eq_lem_446 A) = Limits.pullback.fst _ _ := schemes_curves_eq_lem_1330
    ((schemes_curves_eq_lem_3228 _).trans Limits.pullback.condition.symm) fun P =>
      (schemes_curves_eq_lem_2062 _ P).trans (schemes_curves_eq_lem_300 _ _ _).symm
  change _ = core_arithmetic_eq_lem_20738 e rfl (u z) ≫ schemesCurvesDef_524 (schemes_curves_eq_lem_446 A)
  rw [this, schemes_curves_eq_lem_300]

theorem schemes_curves_eq_of_matrix_lem_20 [NumberField K] (x : SchemesCurvesStruct122 (U := U) t u)
    (x' : SchemesCurvesStruct122 (U := U') t' u')
    {T : Matrix (Fin (schemesCurvesDef_874 B)) (Fin (schemesCurvesDef_874 A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B,
      SchemesCurvesNs526 φ ∧ ∀ P z, SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P = u z →
        SchemesCurvesPointsNs2.schemesCurvesDef_528 B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, _, b⟩ := AbelianHeightsNs338.schemes_curves_exists_lem_258 A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := AbelianHeightsNs338.schemes_curves_exists_lem_258 B hε rfl
  obtain ⟨j, r, -⟩ := b.matrix_linear_eq_lem_6810
  obtain ⟨j', r', -⟩ := b'.matrix_linear_eq_lem_6810
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := schemes_curves_prop_lem_700 y x
  obtain ⟨J', hJ'⟩ := schemes_curves_prop_lem_700 x' y'
  obtain ⟨f, hf⟩ : ∃ f : AbelianHeightsNs338.schemesCurvesDef_846 A e →+ AbelianHeightsNs338.schemesCurvesDef_846 B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    AbelianHeightsNs338.schemes_curves_eq_lem_780 f fun σ s =>
    r.schemes_curves_eq_of_matrix_lem_22 r' Y.finrankDef_12 (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, matrix_eq_zero_lem_168, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem schemes_curves_eq_lem_598 {φ ψ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (h : SchemesCurvesNs526 φ)
    (k : SchemesCurvesNs526 ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (AbelianHeightsNs338.schemes_curves_eq_zero_lem_6 (h.add k.mvpoly_poly_eq_lem_14) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem schemes_curves_eq_of_matrix_lem_14 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_eq_lem_308 (p : MatrixLinearNs2484 P j) (p' : MatrixLinearNs2484 P' j') {a : Matrix κ κ ℤ} :
    CombinatoricsGraphNs14 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [CombinatoricsGraphNs14, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [schemes_curves_eq_of_matrix_lem_14]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← schemes_curves_eq_of_matrix_lem_14, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open Matrix CategoryTheory

variable {K : schemesCurvesDef_174} {A B : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g g' : ℕ}

abbrev IsInjEqPred4 (φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B) : Prop :=
  SchemesCurvesNs526 (A := AbelianHeightsNs338.matrixDef_248 A) (B := AbelianHeightsNs338.matrixDef_248 B) φ

private theorem matrix_linear_eq_lem_104 :
    Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl : SchemesCurvesStruct194 A →+ _) :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl

namespace SchemesCurvesNs684

private theorem matrix_exists_lem_84 (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g')
    {φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B}
    (h : IsInjEqPred4 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp z →
      SchemesCurvesGaloisNs2.schemesCurvesDef_528 B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    schemes_curves_prop_lem_74 (A := AbelianHeightsNs338.matrixDef_248 A) (B := AbelianHeightsNs338.matrixDef_248 B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
    ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  exact ⟨T, fun P z p => (schemes_curves_eq_lem_3122 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem convex_measure_eq_lem_2872 [NumberField K] (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B, IsInjEqPred4 φ ∧
      ∀ P z, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp z →
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact schemes_curves_eq_of_matrix_lem_20 (A := AbelianHeightsNs338.matrixDef_248 A) (B := AbelianHeightsNs338.matrixDef_248 B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩ k

variable (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g) {a a' : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ}
    {φ φ' : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B}

def IsMatrixMatrixEqPred8 (φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B) (a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem core_arithmetic_prop_of_matrix_lem_14 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp z →
      SchemesCurvesGaloisNs2.schemesCurvesDef_528 B e rfl (φ P) = F'.exp (T *ᵥ z)) : IsMatrixMatrixEqPred8 F F' φ a :=
  fun q => matrix_linear_eq_lem_104 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem core_arithmetic_exists_lem_774 [NumberField K] (h : CombinatoricsGraphNs14 F.complex F'.complex a) :
    ∃ φ, IsInjEqPred4 φ ∧ IsMatrixMatrixEqPred8 F F' φ a := by
  obtain ⟨T, hT⟩ := (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).1 h
  obtain ⟨φ, p, k⟩ := convex_measure_eq_lem_2872 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, core_arithmetic_prop_of_matrix_lem_14 F F' hT k⟩

theorem core_arithmetic_exists_lem_346 (h : IsInjEqPred4 φ) :
    ∃ a, CombinatoricsGraphNs14 F.complex F'.complex a ∧ IsMatrixMatrixEqPred8 F F' φ a := by
  obtain ⟨T, k⟩ := matrix_exists_lem_84 F F' h
  choose c hc using fun l : ConvexMeasureNs60 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).2 ⟨T, hT⟩, core_arithmetic_prop_of_matrix_lem_14 F F' hT k⟩

theorem core_arithmetic_exists_lem_590 {P : SchemesCurvesStruct194 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.val_fld_6328.surj (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    matrix_linear_eq_lem_104 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem core_arithmetic_iff_lem_1014 (h : IsMatrixMatrixEqPred8 F F' φ a) (h' : IsMatrixMatrixEqPred8 F F' φ' a') (s : primeDef_36 K) :
    MatrixLinearNs944 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (N : ℚ) (m : ConvexMeasureNs60 g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → MatrixLinearNs726)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) MatrixLinearNs726),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → MatrixLinearNs726)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → MatrixLinearNs726) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.prop_fld_370 s N m n).2 (funext hn).symm, h, h', div, div, F'.prop_fld_370, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem core_arithmetic_eq_of_matrix_lem_6 {b : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} {ψ : SchemesCurvesStruct194 B →+ SchemesCurvesStruct194 A}
    (p : IsInjEqPred4 φ)
    (q : IsInjEqPred4 ψ) (h : IsMatrixMatrixEqPred8 F F' φ a) (k : IsMatrixMatrixEqPred8 F' F ψ b) (one : b * a = 1)
      (P : SchemesCurvesStruct194 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (schemes_curves_eq_lem_598 (q.comp p) (schemes_curves_eq_lem_446 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.core_arithmetic_exists_lem_590 t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end SchemesCurvesNs684

open SchemesCurvesNs684 in
theorem core_arithmetic_eq_lem_21912 : SchemesCurvesNs18 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.core_arithmetic_exists_lem_774 F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.core_arithmetic_exists_lem_346 F' (schemes_curves_prop_lem_1286 p s)
    exact ⟨a', l', (core_arithmetic_iff_lem_1014 h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.core_arithmetic_exists_lem_774 F (a := b) (by
    rw [CombinatoricsGraphNs14, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : primeDef_36 K) P, φ (s • P) = s • φ P := fun s P => by
    have := schemes_curves_eq_lem_598 (schemes_curves_prop_lem_1286 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.core_arithmetic_exists_lem_590 t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (core_arithmetic_iff_lem_1014 h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := core_arithmetic_eq_of_matrix_lem_6 p q h k left
  have two := core_arithmetic_eq_of_matrix_lem_6 q p k h right
  have convex_measure_prop_lem_1232 : ∀ (s : primeDef_36 K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    schemes_curves_eq_lem_2710 (A := AbelianHeightsNs338.matrixDef_248 A) (B := AbelianHeightsNs338.matrixDef_248 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    schemes_curves_eq_lem_2710 (A := AbelianHeightsNs338.matrixDef_248 B) (B := AbelianHeightsNs338.matrixDef_248 A) (φ := ψ) ⟨q, convex_measure_prop_lem_1232⟩
  refine ⟨⟨f, f', schemes_curves_eq_lem_2806 (A := AbelianHeightsNs338.matrixDef_248 A) (B := AbelianHeightsNs338.matrixDef_248 A) fun P =>
    ?_,
    schemes_curves_eq_lem_2806 (A := AbelianHeightsNs338.matrixDef_248 B) (B := AbelianHeightsNs338.matrixDef_248 B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end CoreArithmeticNs2522

end
