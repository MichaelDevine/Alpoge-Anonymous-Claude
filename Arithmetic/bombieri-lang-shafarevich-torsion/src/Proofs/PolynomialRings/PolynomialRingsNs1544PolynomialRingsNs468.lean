import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.PolynomialRings.PolynomialRingsNs2262MvpolyPolyEq
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs1544
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262

section IsCombinatoricsGraphIffPred16
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def PolynomialRingsNs468 (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def ArtinGaloisNs1956 (o : κ) : Prop := ∃ z q, PolynomialRingsNs468 P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def ArtinGaloisNs2232 (o : κ) : Prop := ∀ z q, PolynomialRingsNs468 P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def MatrixLinearNs1050 (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def ArtinGaloisNs1226 : Prop := ∀ z c q, PolynomialRingsNs468 P A z c q → MatrixLinearNs1050 F c q
def MatrixLinearNs862 (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def IsPolynomialRingsExistsPred124 (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, MatrixLinearNs862 F c q w → (∀ j, w (J j) = 0) → w = 0
def ArtinGaloisNs2846 (n : ℕ) : Prop := ∀ c q, MatrixLinearNs1050 F c q → IsPolynomialRingsExistsPred124 F n c q
def SchemesCurvesNs194 (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ ArtinGaloisNs1956 P A Q o ∧ ArtinGaloisNs2232 P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ ArtinGaloisNs1226 P A F ∧ ArtinGaloisNs2846 F n
def MatrixLinearNs1518 (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ SchemesCurvesNs194 P A ν b n o
end IsCombinatoricsGraphIffPred16

theorem matrix_linear_iff_lem_860 (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, MatrixLinearNs1518 P (Fin b) b n (0 : Fin (M + 1))) ↔ PolynomialRingsNs1156 b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, matrix_linear_le_lem_238,
      fun c q h => (matrix_linear_le_lem_1950 c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, matrix_linear_le_lem_238,
      fun c q h => (matrix_linear_le_lem_1950 c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def CombinatoricsGraphNs812 (Γ : CoreArithmeticNs2664) {ι κ : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  CoreArithmeticNs1462 (Γ.primeDef_258 κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : CoreArithmeticNs2664} {ι κ ν : Γ.α → Type} [∀ a, InjTypeclass (ι a)] [∀ a, InjTypeclass (κ a)] [∀ a, InjTypeclass (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206)
include K
theorem polynomial_rings_eq_lem_4486 {Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} (μ : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ A) {j : ∀ x, κ (σ x)} (hj : PolynomialRingsNs280 Δ j) :
    CoreArithmeticNs1462 Δ fun x => A (σ x) (j x) := by
  have m := primeDef_258 K μ hj
  unfold CombinatoricsGraphNs812 at h
  have a := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K m h
  exact a
theorem polynomial_rings_eq_lem_4242 {Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} (μ : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ A) : CombinatoricsGraphNs812 Δ fun x => A (σ x) := by
  have m := computable_eq_lem_48 K μ (polynomial_rings_eq_lem K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := polynomial_rings_eq_lem_7058 K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := polynomial_rings_eq_lem_4486 K m h d
  exact a
theorem mvpoly_poly_tot_deg_exists_lem_6 (h : CombinatoricsGraphNs812 Γ A) (hc : PolynomialRingsNs280 Γ c) : CoreArithmeticNs1462 Γ fun a => A a (c a) := polynomial_rings_eq_lem_4486 K (polynomial_rings_eq_lem_5142 K) h hc
theorem mvpoly_poly_tot_deg_le_lem_156 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (hb : PolynomialRingsNs1072 Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, CombinatoricsGraphNs812 Δ A → PolynomialRingsNs1076 Δ fun x => Φ (σ x) (A x)) :
    PolynomialRingsNs1076 Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := polynomial_rings_iff_lem_472 K (polynomial_rings_eq_lem_3542 K t) hb
  have e := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ ι t).1 b hb).1
  refine polynomial_rings_eq_lem_78 (polynomial_rings_exists_lem_846 K y t' (Φ := fun a x => Φ a fun j => mvpolyPolySumDef_2 (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => mvpolyPolySumDef_2 (x u j)) ?_
    have m := polynomial_rings_eq_lem K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := computable_eq_lem_48 K μ m
    have d := polynomial_rings_eq_lem_7058 K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := polynomial_rings_eq_lem_6344 K m hx
    have r := polynomial_rings_eq_lem_1592 K x₁ d
    have t₁ := polynomial_rings_eq_lem_72 K M t
    have b₁ := mvpoly_poly_eq_lem_1152 K M hb
    have a := polynomial_rings_eq_lem_680 K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem polynomial_rings_eq_lem_5324 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (hP : CoreArithmeticNs1462 Γ P) (hA : CombinatoricsGraphNs812 Γ A) (hz : IsPolynomialRingsEqPred490 Γ z) (hc : PolynomialRingsNs280 Γ c) (hq : IsPolynomialRingsEqPred490 Γ q) :
    PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs468 (P a) (A a) (z a) (c a) (q a) := by
  have a1 := MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K t hP hz)
  have e := mvpolyPolyIdealDef_180 K t (mvpoly_poly_tot_deg_exists_lem_6 K hA hc) hz
  have a2 := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K e)
  have a3 := polynomial_rings_exists_lem_342 K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := polynomial_rings_eq_lem_48 K μ e
    have q₁ := polynomial_rings_eq_lem_126 K μ hq hi
    have p := polynomial_rings_eq_lem_4486 K μ hA hi
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have z₁ := polynomialRingsDef_562 K μ hz
    have a := polynomial_rings_eq_lem_3544 K (polynomial_rings_eq_lem_5404 K e₁ q₁) (mvpolyPolyIdealDef_180 K t₁ p z₁)
    exact a
  have a := matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 a3)
  exact a
theorem polynomial_rings_eq_lem_6054 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (hP : CoreArithmeticNs1462 Γ P) (hA : CombinatoricsGraphNs812 Γ A) (hQ : CombinatoricsGraphNs812 Γ Q) (hc : PolynomialRingsNs280 Γ c) :
    PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs1956 (P a) (A a) (Q a) (c a) := by
  have q0 := mvpoly_poly_tot_deg_exists_lem_6 K hQ (polynomial_rings_eq_lem_7198 K (Γ := Γ) (ι := ι))
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K t (Φ := fun a z => ∃ q, PolynomialRingsNs468 (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := polynomial_rings_eq_lem_72 K μ t'
  refine artin_galois_iff_of_mvpoly_poly_lem_62 K y (Φ := fun u q => PolynomialRingsNs468 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := computable_eq_lem_48 K μ μ'
  have t₁ := polynomial_rings_eq_lem_72 K M t
  have t₂ := polynomial_rings_eq_lem_72 K M t'
  have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M hP
  have A₁ := polynomial_rings_eq_lem_4242 K M hA
  have z₁ := polynomialRingsDef_562 K μ' hz
  have c₁ := polynomial_rings_eq_lem_3682 K M hc
  have q₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M q0
  have a1 := polynomial_rings_eq_lem_5324 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := polynomial_rings_exists_lem_342 K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (polynomial_rings_eq_lem_126 K m hq hi))
    exact a
  have a3 := polynomial_rings_eq_lem_2 K (MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K t₂ q₁ hq))
  have a := matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 a3)
  exact a
theorem polynomial_rings_eq_lem_3594 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (hP : CoreArithmeticNs1462 Γ P) (hA : CombinatoricsGraphNs812 Γ A) (hQ : CombinatoricsGraphNs812 Γ Q) (hc : PolynomialRingsNs280 Γ c) :
    PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs2232 (P a) (A a) (Q a) (c a) := by
  have q0 := mvpoly_poly_tot_deg_exists_lem_6 K hQ (polynomial_rings_eq_lem_7198 K (Γ := Γ) (ι := ι))
  refine sum_eq_lem_680 K t (Φ := fun a z => ∀ q, PolynomialRingsNs468 (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := polynomial_rings_eq_lem_72 K μ t'
  refine sum_eq_lem_680 K y (Φ := fun u q => PolynomialRingsNs468 (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := computable_eq_lem_48 K μ μ'
  have t₁ := polynomial_rings_eq_lem_72 K M t
  have t₂ := polynomial_rings_eq_lem_72 K M t'
  have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M hP
  have A₁ := polynomial_rings_eq_lem_4242 K M hA
  have Q₁ := polynomial_rings_eq_lem_4242 K M hQ
  have z₁ := polynomialRingsDef_562 K μ' hz
  have c₁ := polynomial_rings_eq_lem_3682 K M hc
  have q₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M q0
  have a1 := polynomial_rings_eq_lem_5324 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := mvpolyPolyIdealDef_180 K t₂ q₁ hq
  have a2 := polynomial_rings_exists_lem_342 K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := polynomial_rings_eq_lem_6412 K hi
    have p := polynomial_rings_eq_lem_4486 K m Q₁ s
    have t₃ := polynomial_rings_eq_lem_72 K m t₂
    have q₂ := polynomialRingsDef_562 K m hq
    have e₁ := mvpolyPolyIdealDef_180 K t₃ p q₂
    have e₂ := polynomial_rings_eq_lem_126 K m z₁ hi
    have e₃ := polynomial_rings_eq_lem_48 K m e
    have a := polynomial_rings_eq_lem_3544 K e₁ (polynomial_rings_eq_lem_5404 K e₂ e₃)
    exact a
  have a := IsSubmoduleAbsExistsPred2 K a1 a2
  exact a
theorem polynomial_rings_eq_lem_3404 (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hF : CombinatoricsGraphNs812 Γ F) (hc : PolynomialRingsNs280 Γ c) (hq : IsPolynomialRingsEqPred490 Γ q) : PolynomialRingsNs1076 Γ fun a => MatrixLinearNs1050 (F a) (c a) (q a) :=
  polynomial_rings_exists_lem_342 K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := polynomial_rings_eq_lem_3682 K μ hc
    have d := polynomial_rings_eq_lem_32 K c₁ hl
    have p := polynomial_rings_eq_lem_4486 K μ hF d
    have t₁ := polynomial_rings_eq_lem_72 K μ t'
    have q₁ := polynomialRingsDef_562 K μ hq
    have a := MatrixLinearSizeNs K (mvpolyPolyIdealDef_180 K t₁ p q₁)
    exact a
theorem polynomial_rings_eq_lem_1746 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hP : CoreArithmeticNs1462 Γ P) (hA : CombinatoricsGraphNs812 Γ A) (hF : CombinatoricsGraphNs812 Γ F) :
    PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs1226 (P a) (A a) (F a) := by
  refine sum_eq_lem_680 K t (Φ := fun a z => ∀ c q, PolynomialRingsNs468 (P a) (A a) z c q → MatrixLinearNs1050 (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := polynomial_rings_eq_lem_72 K m₁ t'
  refine polynomial_rings_exists_lem_342 K y₁ (Φ := fun u c => ∀ q, PolynomialRingsNs468 (P (σ₁ u)) (A (σ₁ u)) (z u) c q → MatrixLinearNs1050 (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := polynomial_rings_eq_lem_72 K m₂ y₁
  refine sum_eq_lem_680 K y₂ (Φ := fun u q => PolynomialRingsNs468 (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → MatrixLinearNs1050 (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := computable_eq_lem_48 K m₂ m₃
  have M := computable_eq_lem_48 K m₁ M₂
  have t₁ := polynomial_rings_eq_lem_72 K M t
  have t₂ := polynomial_rings_eq_lem_72 K M t'
  have t₃ := polynomial_rings_eq_lem_72 K M t''
  have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K M hP
  have A₁ := polynomial_rings_eq_lem_4242 K M hA
  have F₁ := polynomial_rings_eq_lem_4242 K M hF
  have z₁ := polynomialRingsDef_562 K M₂ hz
  have c₁ := polynomial_rings_eq_lem_3682 K m₃ hc
  have a1 := polynomial_rings_eq_lem_5324 K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := polynomial_rings_eq_lem_3404 K t₂ t₃ F₁ c₁ hq
  have a := IsSubmoduleAbsExistsPred2 K a1 a2
  exact a
theorem polynomial_rings_eq_lem_2276 (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hF : CombinatoricsGraphNs812 Γ F) (hc : PolynomialRingsNs280 Γ c) (hq : IsPolynomialRingsEqPred490 Γ q) (hw : IsPolynomialRingsEqPred490 Γ w) :
    PolynomialRingsNs1076 Γ fun a => MatrixLinearNs862 (F a) (c a) (q a) (w a) :=
  polynomial_rings_exists_lem_342 K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := polynomial_rings_eq_lem_3682 K μ hc
    have d := polynomial_rings_eq_lem_32 K c₁ hl
    have p := polynomial_rings_eq_lem_4486 K μ hF d
    have t₁ := polynomial_rings_eq_lem_72 K μ t'
    have s := sum_prod_eq_lem_114 K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := computable_eq_lem_48 K μ μ'
      have t₂ := polynomial_rings_eq_lem_72 K M t'
      have p₂ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ' p
      have p₃ := mvpoly_poly_deriv_eq_lem_36 K t₂ p₂ hi
      have q₂ := polynomialRingsDef_562 K M hq
      have e₁ := polynomial_rings_eq_lem_126 K M hw hi
      have a := polynomial_rings_eq_lem_5404 K e₁ (mvpolyPolyIdealDef_180 K t₂ p₃ q₂)
      exact a
    have a := MatrixLinearSizeNs K s
    exact a
theorem artin_galois_exists_lem_380 (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hn : PolynomialRingsNs1072 Γ n) (hF : CombinatoricsGraphNs812 Γ F) (hc : PolynomialRingsNs280 Γ c) (hq : IsPolynomialRingsEqPred490 Γ q) :
    PolynomialRingsNs1076 Γ fun a => IsPolynomialRingsExistsPred124 (F a) (n a) (c a) (q a) := by
  have y := polynomial_rings_iff_lem_472 K t' hn
  refine polynomial_rings_exists_lem_34 K y (Φ := fun a J => ∀ w : κ a → ℂ, MatrixLinearNs862 (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J matrix_eq_zero_lem_168 => ?_
  have y₁ := polynomial_rings_eq_lem_72 K μ t'
  refine sum_eq_lem_680 K y₁ (Φ := fun u w => MatrixLinearNs862 (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := computable_eq_lem_48 K μ μ'
  have t₂ := polynomial_rings_eq_lem_72 K M t'
  have t₃ := polynomial_rings_eq_lem_72 K M t''
  have F₁ := polynomial_rings_eq_lem_4242 K M hF
  have c₁ := polynomial_rings_eq_lem_3682 K M hc
  have q₁ := polynomialRingsDef_562 K M hq
  have J₁ := polynomial_rings_eq_lem_3682 K μ' matrix_eq_zero_lem_168
  have n₁ := polynomial_rings_eq_lem_6518 K (mvpoly_poly_eq_lem_1152 K M hn)
  have a1 := polynomial_rings_eq_lem_2276 K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := polynomial_rings_exists_lem_342 K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := polynomial_rings_eq_lem_3682 K m J₁
    have d := polynomial_rings_eq_lem_4566 K J₂ hj
    have a := MatrixLinearSizeNs K (polynomial_rings_eq_lem_126 K m hw d)
    exact a
  have a3 := polynomial_rings_eq_zero_lem_130 K t₂ hw
  have a := IsSubmoduleAbsExistsPred2 K a1 (IsSubmoduleAbsExistsPred2 K a2 a3)
  exact a
theorem polynomial_rings_eq_lem_6964 (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hn : PolynomialRingsNs1072 Γ n) (hF : CombinatoricsGraphNs812 Γ F) : PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs2846 (F a) (n a) := by
  refine polynomial_rings_exists_lem_342 K t' (Φ := fun a c => ∀ q, MatrixLinearNs1050 (F a) c q → IsPolynomialRingsExistsPred124 (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := polynomial_rings_eq_lem_72 K μ t'
  refine sum_eq_lem_680 K y (Φ := fun u q => MatrixLinearNs1050 (F (σ u)) (c u) q → IsPolynomialRingsExistsPred124 (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := computable_eq_lem_48 K μ μ'
  have t₂ := polynomial_rings_eq_lem_72 K M t'
  have t₃ := polynomial_rings_eq_lem_72 K M t''
  have F₁ := polynomial_rings_eq_lem_4242 K M hF
  have c₁ := polynomial_rings_eq_lem_3682 K μ' hc
  have n₁ := mvpoly_poly_eq_lem_1152 K M hn
  have a1 := polynomial_rings_eq_lem_3404 K t₂ t₃ F₁ c₁ hq
  have a2 := artin_galois_exists_lem_380 K t₂ t₃ n₁ F₁ c₁ hq
  have a := IsSubmoduleAbsExistsPred2 K a1 a2
  exact a
theorem polynomial_rings_eq_lem_512 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hb : PolynomialRingsNs1072 Γ b) (hn : PolynomialRingsNs1072 Γ n) (hP : CoreArithmeticNs1462 Γ P) (hA : CombinatoricsGraphNs812 Γ A) (hc : PolynomialRingsNs280 Γ c) :
    PolynomialRingsNs1076 Γ fun a => SchemesCurvesNs194 (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := polynomial_rings_eq_lem_3542 K t
  have p := polynomial_rings_eq_lem_5946 K t' t''
  have a1 := mvpoly_poly_tot_deg_le_lem_156 K t' o hb (Φ := fun a Q => ArtinGaloisNs1956 (P a) (A a) Q (c a) ∧ ArtinGaloisNs2232 (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have t₂ := polynomial_rings_eq_lem_72 K μ t'
    have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ hP
    have A₁ := polynomial_rings_eq_lem_4242 K μ hA
    have c₁ := polynomial_rings_eq_lem_3682 K μ hc
    have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_6054 K t₁ t₂ P₁ A₁ hQ c₁
    have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_3594 K t₁ t₂ P₁ A₁ hQ c₁
    have a := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact a
  have a2 := mvpoly_poly_tot_deg_le_lem_156 K t' p hb (Φ := fun a F => ArtinGaloisNs1226 (P a) (A a) F ∧ ArtinGaloisNs2846 F (n a)) fun Δ σ μ F hF => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have t₂ := polynomial_rings_eq_lem_72 K μ t'
    have t₃ := polynomial_rings_eq_lem_72 K μ t''
    have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ hP
    have A₁ := polynomial_rings_eq_lem_4242 K μ hA
    have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
    have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_1746 K t₁ t₂ t₃ P₁ A₁ hF
    have polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_6964 K t₂ t₃ n₁ hF
    have a := matrix_linear_eq_lem_6810 K mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact a
  have a := matrix_linear_eq_lem_6810 K a1 a2
  exact a
theorem polynomial_rings_eq_lem_4218 (t : SchemesCurvesNs588 Γ ι) (t' : SchemesCurvesNs588 Γ κ) (t'' : SchemesCurvesNs588 Γ ν) (hb : PolynomialRingsNs1072 Γ b) (hn : PolynomialRingsNs1072 Γ n) (hP : CoreArithmeticNs1462 Γ P) (hc : PolynomialRingsNs280 Γ c) :
    PolynomialRingsNs1076 Γ fun a => MatrixLinearNs1518 (P a) (ν a) (b a) (n a) (c a) :=
  mvpoly_poly_tot_deg_le_lem_156 K t t' hb (Φ := fun a A => SchemesCurvesNs194 (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have t₂ := polynomial_rings_eq_lem_72 K μ t'
    have t₃ := polynomial_rings_eq_lem_72 K μ t''
    have b₁ := mvpoly_poly_eq_lem_1152 K μ hb
    have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
    have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ hP
    have c₁ := polynomial_rings_eq_lem_3682 K μ hc
    have a := polynomial_rings_eq_lem_512 K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end UniformPoints2.PolynomialRingsNs1544

open PolynomialRingsNs1080.MatrixLinearNs1998 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2262 in
theorem UniformPoints2.PolynomialRingsNs1544.polynomial_rings_eq_lem_7320 (K : PolynomialRingsNs1080.MatrixLinearNs1998.ArtinGaloisNs206) : UniformPoints2.IsMvpolyPolyIrredEqPred := by
  intro Γ b n P hb hn hP
  have t := polynomial_rings_eq_lem_74 K hn
  have a1 := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 Γ _ t).2 P hP).2.2
  have a2 := polynomial_rings_exists_lem_118 K hb (Φ := fun a M => UniformPoints2.PolynomialRingsNs1544.MatrixLinearNs1518 (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := polynomial_rings_eq_lem_72 K μ t
    have t₂ := polynomial_rings_eq_lem_74 K hM
    have b₁ := mvpoly_poly_eq_lem_1152 K μ hb
    have t₃ := polynomial_rings_eq_lem_6518 K b₁
    have n₁ := mvpoly_poly_eq_lem_1152 K μ hn
    have P₁ := polynomial_rings_eq_of_mvpoly_poly_lem_1356 K μ hP
    have z : PolynomialRingsNs280 Δ fun u => (0 : Fin (M u + 1)) := (polynomial_rings_iff_lem_508 K).2 (IsAbelianHeightsLePred24 0)
    have a := UniformPoints2.PolynomialRingsNs1544.polynomial_rings_eq_lem_4218 K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := IsSubmoduleAbsExistsPred2 K a1 (polynomial_rings_eq_lem_78 a2 fun a => UniformPoints2.PolynomialRingsNs1544.matrix_linear_iff_lem_860 (b a) (n a) (P a))
  exact a
