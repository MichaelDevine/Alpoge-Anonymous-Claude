module
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

def CombinatoricsGraphNs782 (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size P ≤ n ∧ (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure SchemesCurvesNs262.MatrixLinearNs2534 {g d c : ℕ} (X : SchemesCurvesNs262 g d) (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K)
    (la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.SchemesCurvesStruct118 k
  small : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) n
    (t / matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k)

variable {s : ArtinGaloisNs502} {d : ℕ} {Ω Ω' : Type}

structure ArtinGaloisNs2982.CoreArithmeticNs3446 (V : ArtinGaloisNs2982 s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (coreArithmeticDef_1356 (V.X o).F (V.J o)).witt_subspace_eq_of_mvpoly_poly_lem.size (V.C o).π ≤ n
  value : ∀ o a, (coreArithmeticDef_1356 (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure ArtinGaloisNs388.CoreArithmeticNs3446 {hT : CoreArithmeticStruct80} (V : ArtinGaloisNs388 hT s d Ω) (n : ℕ) : Prop where
  val_fld_2044 : V.toArtinGaloisNs2982.CoreArithmeticNs3446 n
  basis : ∀ o a, (V.X o).MatrixLinearNs2534 (V.J o) (V.e o) (V.measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) a.1.1 n (V.f o a)
  IsLogPrimeEqPred : V.IsLogPrimeEqPred ≤ n
  MatrixLinearNs2798 : V.MatrixLinearNs2798 ≤ n

variable {m n : ℕ}

theorem CombinatoricsGraphNs782.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : CombinatoricsGraphNs782 F J x y m w) (hm : m ≤ n) : CombinatoricsGraphNs782 F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem SchemesCurvesNs262.MatrixLinearNs2534.mono {g c k : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
    {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {t : X.K} (h : X.MatrixLinearNs2534 J e la k m t) (hm : m ≤ n) :
    X.MatrixLinearNs2534 J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem ArtinGaloisNs2982.CoreArithmeticNs3446.mono {V : ArtinGaloisNs2982 s d Ω} (h : V.CoreArithmeticNs3446 m) (hm : m ≤ n) : V.CoreArithmeticNs3446 n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem ArtinGaloisNs388.CoreArithmeticNs3446.mono {hT : CoreArithmeticStruct80} {V : ArtinGaloisNs388 hT s d Ω} (h : V.CoreArithmeticNs3446 m) (hm : m ≤ n) :
    V.CoreArithmeticNs3446 n :=
  ⟨h.val_fld_2044.mono hm, fun o a => (h.basis o a).mono hm, h.IsLogPrimeEqPred.trans hm, h.MatrixLinearNs2798.trans (Nat.cast_le.2 hm)⟩

def CoreArithmeticNs1590 (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : SchemesCurvesNs262 g d, X.IsIdealLePred8 (wittSubspaceDef_332 g) →
    ∀ (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K), X.CoreArithmeticNs26 J e → Γ b * X.size ≤ J → X.CoreArithmeticNs76 (J / m)

end Arithmetic2.CurveReduction
