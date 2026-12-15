import Mathlib

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs144
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def IsNormLePred22 (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev ArtinGaloisNs1088 (a : R) (φ : R →+* F) : Type := ((IsNormLePred22 a).map φ).Point
def ConvexMeasureNs1122 (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : ArtinGaloisNs1088 a φ} {P' Q' : ArtinGaloisNs1088 a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem polynomial_rings_ne_zero_lem_164 {u v : Fin 3 → F} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) : (⟦u⟧ : PointClass F) = ⟦v⟧ ↔ ConvexMeasureNs1122 u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem polynomial_rings_ne_zero_lem_326 {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((IsNormLePred22 a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem convex_measure_eq_zero_lem_962 (hΔ : IsUnit (IsNormLePred22 a).Δ) (e : (IsNormLePred22 a).Equation z) (ne : ρ ∘ z ≠ 0) : ∃ P : ArtinGaloisNs1088 a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((IsNormLePred22 a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def combinatoricsGraphDef_256 (a : R) (φ : R →+* F) : ArtinGaloisNs1088 a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, IsNormLePred22])⟩
theorem abelian_heights_ne_zero_lem_244 : combinatoricsGraphDef_256 a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem abelian_heights_eq_lem_2352 : combinatoricsGraphDef_256 a φ + combinatoricsGraphDef_256 a φ = -combinatoricsGraphDef_256 a φ := Point.ext (by
  change (⟦((IsNormLePred22 a).map φ).add _ _⟧ : PointClass F) = ⟦((IsNormLePred22 a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, IsNormLePred22])

def PolynomialRingsNs6 (P : ArtinGaloisNs1088 a φ) (P' : ArtinGaloisNs1088 a ρ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem PolynomialRingsNs6.mvpoly_poly_eq_lem_14 : PolynomialRingsNs6 P P' → PolynomialRingsNs6 (-P) (-P') := fun ⟨z, h, h'⟩ => ⟨(IsNormLePred22 a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem matrix_linear_prop_lem_1048 (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : ConvexMeasureNs1122 y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (polynomial_rings_ne_zero_lem_164 (polynomial_rings_ne_zero_lem_326 h).1 (polynomial_rings_ne_zero_lem_326 h').1).1 (h.symm.trans h') i j)
theorem PolynomialRingsNs6.abelian_heights_ne_lem_42 : PolynomialRingsNs6 P P' → PolynomialRingsNs6 Q Q' → P' ≠ Q' → PolynomialRingsNs6 (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(IsNormLePred22 a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((polynomial_rings_ne_zero_lem_164 (polynomial_rings_ne_zero_lem_326 h').1 (polynomial_rings_ne_zero_lem_326 e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (matrix_linear_prop_lem_1048 hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem PolynomialRingsNs6.shift (h : PolynomialRingsNs6 P P') : PolynomialRingsNs6 (P + combinatoricsGraphDef_256 a φ) (P' + combinatoricsGraphDef_256 a ρ) := by
  have o : PolynomialRingsNs6 (combinatoricsGraphDef_256 a φ) (combinatoricsGraphDef_256 a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (combinatoricsGraphDef_256 a ρ) with e | rfl
  · exact h.abelian_heights_ne_lem_42 hφ o e
  have := (h.abelian_heights_ne_lem_42 hφ o.mvpoly_poly_eq_lem_14 fun q => abelian_heights_ne_zero_lem_244 (add_eq_left.1 (abelian_heights_eq_lem_2352.trans q.symm))).abelian_heights_ne_lem_42 hφ o.mvpoly_poly_eq_lem_14 (by
      simpa using abelian_heights_ne_zero_lem_244)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, abelian_heights_eq_lem_2352, abelian_heights_eq_lem_2352, neg_neg, neg_neg] at this
theorem PolynomialRingsNs6.add (h : PolynomialRingsNs6 P P') (h' : PolynomialRingsNs6 Q Q') : PolynomialRingsNs6 (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.abelian_heights_ne_lem_42 hφ h' e
  have := ((h.abelian_heights_ne_lem_42 hφ (h'.shift hφ) (by simpa using abelian_heights_ne_zero_lem_244)).shift hφ).shift hφ
  simpa only [add_assoc, abelian_heights_eq_lem_2352, neg_add_cancel, add_zero] using this

def ArtinGaloisNs1958 (r : Ideal R) (P : ArtinGaloisNs1088 a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (IsNormLePred22 a).Δ) [r.IsPrime]
include hΔ
theorem zmodZmodDef (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : ArtinGaloisNs1088 a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  convex_measure_eq_zero_lem_962 hΔ ((map_equation _ hφ z).1 (polynomial_rings_ne_zero_lem_326 h).2) fun q => m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem ArtinGaloisNs1958.core_arithmetic_prop_lem_12 : ArtinGaloisNs1958 r P → ArtinGaloisNs1958 r Q → ArtinGaloisNs1958 r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := zmodZmodDef hφ hΔ h m
  obtain ⟨_, e'⟩ := zmodZmodDef hφ hΔ e n
  obtain ⟨v, p, q⟩ := PolynomialRingsNs6.add hφ ⟨y, h, h'⟩ (PolynomialRingsNs6.mvpoly_poly_eq_lem_14 ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (polynomial_rings_ne_zero_lem_326 q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem sum_ne_zero_of_abs_lem (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := zmodZmodDef hφ hΔ h m
  obtain ⟨v, p, q⟩ := PolynomialRingsNs6.add hφ ⟨y, h, h'⟩ (PolynomialRingsNs6.mvpoly_poly_eq_lem_14 ⟨z, e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs144
