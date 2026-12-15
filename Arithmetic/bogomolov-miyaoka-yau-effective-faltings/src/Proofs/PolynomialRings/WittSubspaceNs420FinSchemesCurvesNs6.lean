import Proofs.PolynomialRings.WittSubspaceNs420DirMvpolyPolyEq
import Proofs.PolynomialRings.WittSubspaceNs420SizeMvpolyPolySupp

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open MvPolynomial Arithmetic2.V.EffectiveForm

abbrev SchemesCurvesNs6 (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure Data2 (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace Data2

variable {ι κ μ ν F : Type} [Field F] (D : Data2 ι κ μ ν F)

def abelian_heights_le_lem_14 : SchemesCurvesNs6 ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : SchemesCurvesNs6 ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def deg_ne_lem : SchemesCurvesNs6 ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : SchemesCurvesNs6 ι κ μ ν // aeval D.y (D.abelian_heights_le_lem_14 c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.abelian_heights_le_lem_14 l.1) / aeval D.y (D.den l.1)

theorem polynomial_rings_ne_zero_lem_8 (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem polynomial_rings_eq_lem_2644 (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.abelian_heights_le_lem_14 l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem polynomial_rings_eq_lem_6252 : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem polynomial_rings_ne_zero_lem_360 (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def artin_galois_eq_lem_56 (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [abelian_heights_le_lem_14, den, h, D.hb₀]⟩

theorem mvpoly_poly_eq_lem_2344 (a : ι) (h : D.y a ≠ 0) : D.x (D.artin_galois_eq_lem_56 a h) = D.t a := by
  simp [x, artin_galois_eq_lem_56, abelian_heights_le_lem_14, den, polynomial_rings_ne_zero_lem_360]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.artin_galois_eq_lem_56 a h) else 0

theorem polynomial_rings_exists_lem_478 (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem polynomial_rings_eq_lem_5028 (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, mvpoly_poly_eq_lem_2344]
  · rw [map_zero, polynomial_rings_ne_zero_lem_360, not_not.mp h, zero_div]

def convexMeasureDef_8 [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := derivDef_6 D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.convexMeasureDef_8 V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.abelian_heights_le_lem_14 l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem polynomial_rings_eq_zero_lem_330 (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.convexMeasureDef_8 V a = V (D.artin_galois_eq_lem_56 a h) := by
  unfold convexMeasureDef_8 φ
  rw [dif_pos h, deriv_eq_lem_702]

theorem mvpoly_poly_eq_zero_lem_186 (V : D.T → F) (a : ι) (h : D.y a = 0) : D.convexMeasureDef_8 V a = 0 := by
  unfold convexMeasureDef_8 φ
  rw [dif_neg (not_not.mpr h), ← C_0, deriv_eq_zero_lem_10]

theorem mvpoly_poly_eq_lem_1106 (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.polynomial_rings_eq_lem_5028]

theorem mvpoly_poly_eq_lem_1562 (V : D.T → F) (P : MvPolynomial ι ℤ) : derivDef_6 D.x V (bind₁ D.φ P) = derivDef_6 D.t (D.convexMeasureDef_8 V) P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1396, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.polynomial_rings_eq_lem_5028]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_778 {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := matrix_linear_eq_lem_5798 hP (D.y D.b₀) D.t
  rw [D.polynomial_rings_eq_lem_6252] at h
  exact h

theorem polynomial_rings_eq_of_mvpoly_poly_lem_150 (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    derivDef_6 D.y (D.v V) P = D.y D.b₀ ^ m * derivDef_6 D.t (D.convexMeasureDef_8 V) P := by
  have h := polynomial_rings_eq_of_mvpoly_poly_lem_602 hP (D.y D.b₀) D.t (D.convexMeasureDef_8 V)
  rw [D.polynomial_rings_eq_lem_6252] at h
  exact h

theorem polynomial_rings_prop_lem_20 (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : SchemesCurvesNs6 ι κ μ ν) :
    (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem polynomial_rings_prop_lem_282 {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2) (c : SchemesCurvesNs6 ι κ μ ν) (hc : D.abelian_heights_le_lem_14 c ≠ 0) :
    Bounded2 g (D.abelian_heights_le_lem_14 c) ∧ Bounded2 g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨mvpoly_poly_inj_le_lem_8 a hg, mvpoly_poly_inj_le_lem_8 b hg⟩
  · refine ⟨(hp j k).2, mvpoly_poly_prop_lem_302 b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem polynomial_rings_ne_zero_lem_10 (l : D.T) : D.abelian_heights_le_lem_14 l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem polynomial_rings_prop_lem_1824 {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2) (l : D.T) : Bounded2 (g + 1) (D.rel l) :=
  have h := D.polynomial_rings_prop_lem_282 hg hp hf l.1 (D.polynomial_rings_ne_zero_lem_10 l)
  polynomial_rings_prop_of_mvpoly_poly_lem_1060 (polynomial_rings_prop_of_mvpoly_poly_lem_626 h.1 D.φ D.polynomial_rings_exists_lem_478) (polynomial_rings_prop_of_mvpoly_poly_lem_626 h.2 D.φ D.polynomial_rings_exists_lem_478) l

theorem matrix_linear_eq_zero_lem_372 (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.mvpoly_poly_eq_lem_1106, D.mvpoly_poly_eq_lem_1106]
  have h : D.y D.b₀ ^ D.deg_ne_lem l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.abelian_heights_le_lem_14 l.1)) = 0 := by
    have hx := D.polynomial_rings_eq_lem_2644 l
    rw [D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hD, D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem tangent_2 (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c)) {g : ℕ}
    (V : D.T → F) (hV : IsMatrixDerivSumEqZeroPred g D.x V) (hrel : ∀ l, Bounded2 g (D.rel l)) (l : D.T) :
    V l = (derivDef_6 D.y (D.v V) (D.abelian_heights_le_lem_14 l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.abelian_heights_le_lem_14 l.1) * derivDef_6 D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.matrix_linear_eq_zero_lem_372 hom l)
  unfold rel at h0
  rw [mvpoly_poly_eq_lem_2612, polynomial_rings_eq_of_mvpoly_poly_lem_406, deriv_eq_lem_702, aeval_X, D.mvpoly_poly_eq_lem_1106, D.mvpoly_poly_eq_lem_1562, D.mvpoly_poly_eq_lem_1562] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * derivDef_6 D.y (D.v V) (D.den l.1) -
      derivDef_6 D.y (D.v V) (D.abelian_heights_le_lem_14 l.1) = 0 := by
    rw [D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hD, D.polynomial_rings_eq_of_mvpoly_poly_lem_150 V hD, D.polynomial_rings_eq_of_mvpoly_poly_lem_150 V hN]
    linear_combination D.y D.b₀ ^ D.deg_ne_lem l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - derivDef_6 D.y (D.v V) (D.den l.1) * D.polynomial_rings_eq_lem_2644 l

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_56 {g : ℕ} (V : D.T → F) (hV : IsMatrixDerivSumEqZeroPred g D.x V) {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : Bounded2 g r) (h0 : aeval D.y r = 0) : derivDef_6 D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.mvpoly_poly_eq_lem_1106]
    have h := D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (polynomial_rings_prop_of_mvpoly_poly_lem_626 hb D.φ D.polynomial_rings_exists_lem_478) h1
  rw [D.mvpoly_poly_eq_lem_1562] at h2
  rw [D.polynomial_rings_eq_of_mvpoly_poly_lem_150 V hr, h2, mul_zero]

end Fin

end Data2

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
