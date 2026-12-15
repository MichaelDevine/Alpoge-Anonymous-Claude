import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic2238Part2
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsStruct432

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField MvPolynomial

def CoreArithmeticNs2912 (ζ : ArtinGaloisStruct462) {g N M s : ℕ} (w : CoreArithmeticStruct10 (Fin g) s → CoreArithmeticStruct10 (Fin g) N → ArtinGaloisStruct462) :
    Prop := ∃ (e : ArtinGaloisStruct462 →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = wittSubspaceDef_304 (1 / M ^ 2) ∧ ComplexAnalyticNs12 Ω ∧ κ ≠ 0 ∧ ∀ l b,
    core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) b = κ * e (w l b)

namespace ArtinGaloisNs2698

variable {g k m m' : ℕ} (c : ArtinGaloisNs2698 g k m) (c' : ArtinGaloisNs2698 g k m')

structure ConvexMeasureNs1206 (ζ : ArtinGaloisStruct462) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, coreArithmeticDef_2590 a = q • t) → a ∈ c.classes
  table : CoreArithmeticNs2912 ζ (M := artinGaloisDef_112 g k) c.table

def PolynomialRingsNs640 (q d : ℕ) (S : Set (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) : Prop :=
  (∀ l, (∃ t, coreArithmeticDef_2590 l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → ArtinGaloisStruct462,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def CoreArithmeticNs3616 (s : RingAut ArtinGaloisStruct462) (l l' : PolynomialRingsStruct432 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure PolynomialRingsNs114 (K : schemesCurvesDef_174) (q d : ℕ) (S : Set (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) :
    Prop where
  zero : ∃ p ∈ S, coreArithmeticDef_2590 p.1 = 0 ∧ coreArithmeticDef_2590 p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, coreArithmeticDef_2590 p'.1 = 2 • (coreArithmeticDef_2590 p.1 + (8 * k * artinGaloisDef_112 g k) • t)) ∧
    ∃ t, coreArithmeticDef_2590 p'.2 = 2 • (coreArithmeticDef_2590 p.2 + (8 * k * artinGaloisDef_112 g k) • t)
  schemes_curves_eq_lem_248 : ∀ s : primeDef_36 K, ∀ p ∈ S, ∃ p' ∈ S, c.CoreArithmeticNs3616 s.1 p.1 p'.1 ∧
    c'.CoreArithmeticNs3616 s.1 p.2 p'.2
  forward : c.PolynomialRingsNs640 c' q d S
  backward : c'.PolynomialRingsNs640 c q d (Prod.swap ⁻¹' S)

def CoreArithmeticStruct220 (K : schemesCurvesDef_174) (q d : ℕ) : Prop := ∃ S, c.PolynomialRingsNs114 c' K q d S

end ArtinGaloisNs2698

def IsPolynomialRingsEqPred1208 : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] n n' g k m m' q d ζ (c : ArtinGaloisNs2698 g k m)
  (c' : ArtinGaloisNs2698 g k m') (A B : SchemesCurvesStruct128 K), c.CoreArithmeticModelNs K n → c'.CoreArithmeticModelNs K n' →
    c.ConvexMeasureNs1206 ζ q (polynomialRingsDef_400 g q d) →
    c'.ConvexMeasureNs1206 ζ q (polynomialRingsDef_400 g q d) → c.ArtinGaloisNs138 A → c'.ArtinGaloisNs138 B → c.CoreArithmeticStruct220 c' K q d →
      Isomorphic A B

variable (β : ℕ → ℕ)

def CoreArithmeticNs1606 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, IsDiscrFinrankMatrixLePred (β n) n fun {K A e g} F =>
  ∀ (B : SchemesCurvesStruct128 K) (F' : SchemesCurvesNs684 B e g) χ E E', MatrixLinearNs316 χ →
    MatrixLinearNs780 F.complex E k.factorial →
    MatrixLinearNs780 F'.complex E' k.factorial → (∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) →
    (∀ s, MatrixLinearNs1224 (F'.law s) (χ s) E' E') → Isomorphic A B →
      ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧
      CombinatoricsGraphNs14 F.complex F'.complex a ∧ (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def IsDiscrFinrankLePred2 (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] n r r' g k m m' q R ζ (c : ArtinGaloisNs2698 g k m)
  (c' : ArtinGaloisNs2698 g k m') (A B : SchemesCurvesStruct128 K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    IsArtinGaloisLePred30 (β n) n A → c.CoreArithmeticModelNs K r → c'.CoreArithmeticModelNs K r' → c.ConvexMeasureNs1206 ζ q R → c'.ConvexMeasureNs1206 ζ q R →
      c.ArtinGaloisNs138 A → c'.ArtinGaloisNs138 B →
      Isomorphic A B → c.CoreArithmeticStruct220 c' K q (D n q)

def IsDiscrFinrankExistsPred4 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] n (A : SchemesCurvesStruct128 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → IsArtinGaloisLePred30 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * artinGaloisDef_112 (schemesCurvesDef_674 A) k ^ 2) →
      ∃ m, ∃ c : ArtinGaloisNs2698 (schemesCurvesDef_674 A) k m, c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (H n k) ∧ c.ArtinGaloisNs138 A ∧
        c.ConvexMeasureNs1206 ζ (q n) R

structure PolynomialRingsNs254 (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : CombinatoricsGraphNs30 g q C ⊥
  ψ : Fin m → MatrixStruct42 (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  matrix_linear_eq_of_submodule_lem_32 : cover.SchemesCurvesNs554 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace PolynomialRingsNs254

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : PolynomialRingsNs254 g q m C Γ) (Y' : PolynomialRingsNs254 g q m' C' Γ)

def mvpolyPolyDef_1202 (a : MatrixStruct42 (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def PolynomialRingsNs412 (e : ArtinGaloisStruct462 →+* ℂ) (c : ArtinGaloisNs2698 g k m) : Prop :=
  ∀ i l, Y.ψ i (core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)) = e (c.value i l)

structure PolynomialRingsNs2152 (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    matrixDef_640 Y'.cover.Ω (U a) = T *ᵥ matrixDef_640 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def IsArtinGaloisExistsPred326 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.mvpolyPolyDef_1202 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.mvpolyPolyDef_1202 a) (G i) = c * Y'.mvpolyPolyDef_1202 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.mvpolyPolyDef_1202 a) Q = 0) → ∀ a, eval (Y.mvpolyPolyDef_1202 a) Q = 0

structure MatrixLinearNs506 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  schemes_curves_eq_lem_248 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (polynomialRingsDef_400 g q d) (Prod.fst '' S)
  prop_fld_2166 : ∃ G, Y.IsArtinGaloisExistsPred326 Y' d S G

def matrix_linear_prop_lem_2 (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end PolynomialRingsNs254

variable {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g q m : ℕ}
    (F : SchemesCurvesNs684 A e g)

def SchemesCurvesNs684.SchemesCurvesNs554 (Y : PolynomialRingsNs254 g q m (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462)))
    (schemesCurvesDef_498 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ matrixDef_640 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).schemesCurvesDef = CategoryTheory.CategoryStruct.comp
      (schemesCurvesDef_142 (σ.1 : ℂ →+* ℂ)) P.schemesCurvesDef

structure SchemesCurvesNs684.IsForm (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (ConvexMeasureNs60 g →
    ℝ) ≃ₗ[ℝ] MatrixStruct42 (Fin g))
    (E : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ matrixDef_640 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : ConvexMeasureNs60 g → ℤ, ∃ l, T (fun i => x i) = wittSubspaceDef_170 l
  form : ∀ x y, wittSubspaceDef_82 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g q : ℕ} (F : SchemesCurvesNs684 A e g)

private theorem MatrixLinearNs2484.matrix_linear_eq_of_matrix_lem_298 {P : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ} {j B C : Matrix (ConvexMeasureNs60 g)
    (ConvexMeasureNs60 g) ℝ} (h : MatrixLinearNs2484 P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem matrix_linear_eq_of_matrix_lem_324 (B C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrix_linear_eq_of_matrix_lem_988 (B C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem matrix_linear_eq_of_matrix_lem_348 (C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem mvpoly_poly_eq_lem_366 (C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [matrix_linear_eq_of_matrix_lem_988, matrix_linear_eq_of_matrix_lem_988, transpose_map]

private theorem inj_prop_of_matrix_lem_24 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ConvexMeasureNs60 g)
    (ConvexMeasureNs60 g) ℤ}
    (hP : N * (matrixMatrixDef_136 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.val_fld_1082.2.1 (by
  have cast (x : ConvexMeasureNs60 g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem matrix_linear_exists_of_matrix_lem_6 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ConvexMeasureNs60 g)
    (ConvexMeasureNs60 g) ℤ}
    (hP : N * (matrixMatrixDef_136 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsForm Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (ConvexMeasureNs60 g → ℝ) ≃ₗ[ℝ] MatrixStruct42 (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (inj_prop_of_matrix_lem_24 F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, matrixDef_640]
    congr 3 <;> exact funext fun i => by simp [hT, matrixDef_856, mulVec, dotProduct]
  · ext <;> simp [hT, wittSubspaceDef_170, mulVec, dotProduct]
  · rw [mvpoly_poly_eq_lem_366, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, wittSubspaceDef_82, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem complex_analytic_eq_of_matrix_lem_10 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    matrixDef_640 Ω (wittSubspaceDef_170 l) = matrixMatrixDef_136 Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, matrixDef_640]
  congr 2

theorem SchemesCurvesNs684.matrix_linear_exists_of_matrix_det_lem_14 {Γ} (X : CombinatoricsGraphNs30 g q (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ matrixDef_640 X.Ω a)) :
    ∃ T E, F.IsForm X.Ω N T E ∧ MatrixLinearNs780 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨j, hj, matrix_linear_le_of_mvpoly_poly_lem_30⟩ := matrix_linear_exists_of_matrix_lem_58 X.absDef_314
  have first (u : ConvexMeasureNs60 g) :
    ∃ c : ConvexMeasureNs60 g → ℤ, N *ᵥ (matrixMatrixDef_136 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ matrixDef_640 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, complex_analytic_eq_of_matrix_lem_10 X.Ω l ▸ e⟩
  have second (u : ConvexMeasureNs60 g) : ∃ d : ConvexMeasureNs60 g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * matrixMatrixDef_136 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : ConvexMeasureNs60 g → ℤ) ∘ Sum.inl, (Pi.single u 1 : ConvexMeasureNs60 g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, complex_analytic_eq_of_matrix_lem_10, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * matrixMatrixDef_136 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, N * (matrixMatrixDef_136 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * matrixMatrixDef_136 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ} (h : N * (matrixMatrixDef_136 X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (matrixMatrixDef_136 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.matrix_linear_eq_of_matrix_lem_298 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have MatrixLinearNs1104 : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, matrix_linear_eq_of_matrix_lem_988, matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_348, matrix_linear_eq_of_matrix_lem_348,
      ← Matrix.mul_assoc (matrixMatrixDef_136 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have IsArtinGaloisEqPred1512 : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.val_fld_1082.matrix_linear_eq_of_matrix_lem_298 (by
    dsimp only
    rw [scalar, matrix_linear_eq_of_matrix_lem_988, matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_348, matrix_linear_eq_of_matrix_lem_348, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_348, ← Matrix.mul_assoc (matrixMatrixDef_136 _),
      ← Matrix.mul_assoc, hC,
      F.val_fld_1082.1, ← Matrix.mul_assoc (matrixMatrixDef_136 _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := matrix_linear_exists_of_matrix_lem_6 F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, matrix_linear_le_of_mvpoly_poly_lem_30.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := matrix_linear_le_of_mvpoly_poly_lem_30.positive.conjTranspose_mul_mul_same (inj_prop_of_matrix_lem_24 F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← mvpoly_poly_eq_lem_366] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, MatrixLinearNs1104,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, IsArtinGaloisEqPred1512,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem SchemesCurvesNs684.det_exists_of_matrix_lem_8 {E : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, ComplexAnalyticNs12 Ω ∧ N.det ≠ 0 ∧ F.IsForm Ω N T E := by
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, rfl⟩ := matrix_det_exists_lem_32 F.val_fld_1082 alt pos
  obtain ⟨T, hT⟩ := matrix_linear_exists_of_matrix_lem_6 F hP
  exact ⟨Ω, N, T, h_step_hyp_61992, hN, hT⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.ConvexMeasureNs1662
namespace CoreArithmeticNs2522

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem complex_analytic_eventually_lem_48 {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem ComplexAnalyticNs28.complex_analytic_eq_of_diff_lem (h : ComplexAnalyticNs28 f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.convex_measure_exists_lem_112 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have core_arithmetic_mem_of_det_lem : AnalyticOnNhd ℂ Φ Set.univ :=
    analytic_prop_of_diff_on_diff_lem isOpen_univ hΦ.differentiableOn
  have artinGaloisDef_1592 : AnalyticOnNhd ℂ f Set.univ :=
    analytic_prop_of_diff_on_diff_lem isOpen_univ h.differentiable.differentiableOn
  have absAbsDef_14 : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (core_arithmetic_mem_of_det_lem 0 trivial)
  have sum_ne_zero_of_abs_lem : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have polynomial_rings_iff_lem_474 : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using absAbsDef_14.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (polynomial_rings_iff_lem_474.comp two).sub (two.comp polynomial_rings_iff_lem_474)
  have lin := complex_analytic_eventually_lem_48 absAbsDef_14.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [sum_ne_zero_of_abs_lem, two.eventually sum_ne_zero_of_abs_lem,
      small.eventually (ComplexAnalyticNs28.complex_analytic_eventually_lem h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have sum_mem_lem_1264 : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (artinGaloisDef_1592 _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (sum_mem_lem_1264 z trivial) j).smul (core_arithmetic_mem_of_det_lem z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (core_arithmetic_mem_of_det_lem z trivial) j).smul (sum_mem_lem_1264 z trivial)) (by
      filter_upwards [sum_ne_zero_of_abs_lem, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem complex_analytic_eq_lem_956 {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

theorem computable_iff_lem_24 :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → ArtinGaloisStruct462) (y : ℕ → ArtinGaloisStruct462)
    (ζ : ArtinGaloisStruct462) (e : ArtinGaloisStruct462 →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = wittSubspaceDef_304 (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g j) (coreArithmeticDef_1894 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), ComplexAnalyticNs12 Ω ∧ κ ≠ 0 ∧
      ∀ (l : CoreArithmeticStruct10 (Fin g) (N * M)) (b : CoreArithmeticStruct10 (Fin g) N),
        core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) b = κ * e (W (artinGaloisDef_1424 l)
          (artinGaloisDef_1424 b))) ↔
      ((ArtinGaloisNs1422.IsCombinatoricsGraphExistsPred14 fun b => y (ArtinGaloisNs1422.IsMatrixExistsPred2 g M b) ≠ 0) ∧
        ArtinGaloisNs1422.IsSumProdEqZeroPred ζ (D (g + M)) (T (g + M)) fun b => y (ArtinGaloisNs1422.IsMatrixExistsPred2 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, IsCoreArithmeticEqPred2860 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := ArtinGaloisNs1422.artin_galois_ne_zero_of_computable_lem_2
  obtain ⟨A, hA, -, card_sum_le_lem_160⟩ := ArtinGaloisNs1422.Cone.sum_prod_eq_zero_of_computable_mono_lem
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h_dvd_hyp_98 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : CoreArithmeticStruct10 (Fin g) M) :
    matrixDef_518 Ω (wittSubspaceDef_998 (wittSubspaceDef_624 c)) = matrixMatrixDef_44 M Ω c :=
    congrArg _ (by ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624])
  have rule {κ} (inf_place_fld_8 : κ ≠ 0) (L B) :
      IsCoreArithmeticEqPred2860 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ IsCoreArithmeticEqPred2860 g N M ζ W L B := by
    simp only [IsCoreArithmeticEqPred2860]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' inf_place_fld_8, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, inf_place_fld_8, w⟩ => ?_, fun ⟨⟨core_arithmetic_ne_zero_lem_632, mvpoly_poly_exists_lem_76⟩, w⟩ => ?_⟩
  · have col (r : CoreArithmeticStruct10 (Fin g) M) :
      matrixMatrixDef_44 M Ω r = κ * e (W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g (artinGaloisDef_1424 r))
        (coreArithmeticDef_1894 M g (artinGaloisDef_1424 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [witt_subspace_eq_lem_3402 h, complex_analytic_prop_lem_48,
        show matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) N) = 0 by
          ext <;> simp [matrixDef_680], ← core_arithmetic_eq_lem_1670 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (core_arithmetic_eq_lem_19640 r),
        ← core_arithmetic_eq_lem_1670 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (matrixDef_518 Ω) (core_arithmetic_eq_lem_22874 r)).trans
        (.trans (b := matrixDef_518 Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [wittSubspaceDef_82, coreArithmeticDef_28, wittSubspaceDef_304] using this
    have v (r : CoreArithmeticStruct10 (Fin g) M) :
      matrixDef_518 Ω (wittSubspaceDef_998 (wittSubspaceDef_624 r)) = κ * e (y (ArtinGaloisNs1422.IsMatrixExistsPred2 g M r)) := by
      rw [val, hy _ (ArtinGaloisNs1422.IsMatrixExistsPred2 g M r).2]
      exact col r
    refine ⟨⟨fun b => (ArtinGaloisNs1422.Cone.artin_galois_ne_zero_of_matrix_lem_2 (h_dvd_hyp_98.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := card_sum_le_lem_160 g M l (.trans (by decide) (h_dvd_hyp_98.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, ArtinGaloisNs1422.sumDef_2, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [ArtinGaloisNs1422.Cone.matrixDef_330, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => inf_place_fld_8))
    · obtain ⟨l, hl⟩ := (ArtinGaloisNs1422.IsMatrixExistsPred2 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (ArtinGaloisNs1422.IsMatrixExistsPred2 g N).surjective ⟨B, hB⟩
      obtain rfl : artinGaloisDef_1424 l = L := congrArg Fin.val hl
      obtain rfl : artinGaloisDef_1424 b = B := congrArg Fin.val hb
      exact (rule inf_place_fld_8 _ _).1 (z ▸ (core_arithmetic_iff_of_matrix_lem hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, inf_place_fld_8, h, v⟩ :=
    null g M ArtinGaloisStruct462 e ζ z (h_dvd_hyp_98.trans hM) M₀ _ core_arithmetic_ne_zero_lem_632 fun l le x hx => mvpoly_poly_exists_lem_76 l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, inf_place_fld_8, fun l b => (core_arithmetic_iff_of_matrix_lem (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (ArtinGaloisNs1422.IsMatrixExistsPred2 g M r).2)))) l b).1 (z ▸ (rule inf_place_fld_8 _ _).2
      (w _ (ArtinGaloisNs1422.IsMatrixExistsPred2 g _ l).2 _ (ArtinGaloisNs1422.IsMatrixExistsPred2 g _ b).2))⟩

theorem CoreArithmeticNs2912.matrix_linear_eq_of_submodule_matrix_lem_20 {ζ : ArtinGaloisStruct462} {g N M : ℕ} {w : CoreArithmeticStruct10 (Fin g) (N * M) →
    CoreArithmeticStruct10 (Fin g) N → ArtinGaloisStruct462}
    (h : CoreArithmeticNs2912 ζ (M := M) w) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ N) (hM : N ∣ M) {e : ArtinGaloisStruct462 →+* ℂ}
      (he : e ζ = wittSubspaceDef_304 (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), ComplexAnalyticNs12 Ω ∧ κ ≠ 0 ∧ ∀ l b,
      core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := computable_iff_lem_24
  obtain ⟨e', Ω, κ, matrix_linear_eq_zero_lem_1192, k⟩ := h
  have inj (s : ℕ) : Function.Injective (artinGaloisDef_1424 : CoreArithmeticStruct10 (Fin g) s → ℕ) :=
    Fin.val_injective.comp (ArtinGaloisNs1422.IsMatrixExistsPred2 g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → ArtinGaloisStruct462, ∀ l b, w l b = W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b) :=
    ⟨Function.extend artinGaloisDef_1424 (fun l => Function.extend artinGaloisDef_1424 (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h_dvd_hyp_98 hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ h_dvd_hyp_98 hM matrix_linear_eq_zero_lem_1192 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end CoreArithmeticNs2522

end
