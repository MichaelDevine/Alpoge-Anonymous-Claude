import Proofs.PolynomialRings.NPolynomialRingsExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
import Proofs.CoreArithmetic.NIdealEq218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.N
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.A
open PolynomialRingsNs280 hiding mk
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : SchemesCurvesNs794 p W m} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {g g' G G' : CoreArithmeticNs1920 n A}
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : CoreArithmeticNs3552 e L} {b b' : CoreArithmeticNs3552 e L'} {c : CoreArithmeticNs3552 e L''}
  {α α' β β' : CoreArithmeticNs1920 D.n ℚ} {U : mvpolyPolySuppDef_14 e} {A : Type} [CommRing A] {y y' y'' : IsPolynomialRingsEqPred490 D.n ℝ} {k k' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {E E' : ArtinGaloisNs1316 e}
  {ξ : a.R →+* e.w.V} {val_fld_48 : a'.R →+* e.w.V} {Γ : CoreArithmeticNs1920 e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.WittSubspaceNs754 e) (core_arithmetic_le_lem_1308 : 3 ∣ L)
include κ core_arithmetic_le_lem_1308
omit core_arithmetic_le_lem_1308
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : CoreArithmeticNs1920 e.s.N U.S}
include ha' hb' matrix_linear_eq_lem_9940 core_arithmetic_le_lem_1308
omit κ ha hb ha' hb' matrix_linear_eq_lem_9940 core_arithmetic_le_lem_1308
theorem polynomial_rings_eq_lem_5494 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (abs_lt_lem_142 : IsPolynomialRingsExistsPred92) : IsPolynomialRingsExistsPred116 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  (((ideal_eq_lem_218 coeff_nat_deg_sum_iff_lem).core_arithmetic_eq_lem_264 (Q := fun {D _ _ _} _ => PureShimura.E.ArtinGaloisNs452 D) (core_arithmetic_eq_of_prime_lem_110 fun D _ _ _ e s _ => (artin_galois_exists_lem_806 D _ s e.matrix_linear_mem_of_mvpoly_poly_lem_134).1)).core_arithmetic_eq_lem_264 abs_lt_lem_142).mono
    fun {D _ p _} e ⟨⟨κ, core_arithmetic_le_lem_4224⟩, abs_lt_lem_142⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_step_hyp_36872, h'⟩ r r'
      M matrixDef_390 a ha a' ha' ξ val_fld_48 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d β ∧ ArtinGaloisNs3002 D D d β' :=
    ⟨_, cd.mul_left h_step_hyp_36872, X.matrix_linear_eq_lem_7518 h h'.1, mul_comm d' d ▸ X.matrix_linear_eq_lem_7518 h' h.1⟩
  obtain ⟨L, artinGaloisDef_1328, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (matrixDef_390.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← core_arithmetic_eq_lem_9512, r, core_arithmetic_eq_lem_9512] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, core_arithmetic_eq_lem_13728 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := polynomial_rings_iff_lem_290 κ (ξ := z.comp x) hb ha matrixDef_390 cd h artinGaloisDef_1328 l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := polynomial_rings_iff_lem_290 κ (ξ := z.comp x') hb' ha' matrixDef_390 cd h' artinGaloisDef_1328 l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, matrixLinearDef_510, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : mvpolyPolySuppDef_14 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      MatrixLinearNs2814 U T π ∧ T.AbelianHeightsNs490 ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, linear_recurrence_eq_lem_486, rfl, rfl⟩ := ext κ m hb o complexAnalyticDef_134 e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, matrixLinearDef_510, linear_recurrence_eq_lem_500, rfl, rfl⟩ := ext κ m' hb' o' complexAnalyticDef_134 e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, matrixLinearDef_510, congrArg π.comp linear_recurrence_eq_lem_486.symm, linear_recurrence_eq_lem_500.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.CoreArithmeticStepNs2 := (hm.combinatoricsGraphDef_306 w).symm.trans s
  have fa := (abs_lt_lem_142 M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change CoreArithmeticNs1322 e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have core_arithmetic_le_lem_1308 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.artin_galois_eq_lem_4242 artinGaloisDef_1328))
  obtain ⟨_, measurableDef_2, k, fa⟩ := polynomial_rings_exists_lem_572 κ core_arithmetic_le_lem_1308 m hb m' hb' matrix_linear_eq_lem_9940 (dvd_mul_right _ _) o o' matrixLinearDef_510 fa fun z j =>
    ⟨polynomial_rings_exists_lem_778 κ m e1 e2 matrix_linear_eq_lem_9940 matrixLinearDef_510 s v z j, polynomial_rings_exists_lem_778 κ m' e1 e2 matrix_linear_eq_lem_9940 matrixLinearDef_510 s v' z j⟩
  have t := core_arithmetic_prop_lem_2022 κ core_arithmetic_le_lem_1308 o o' (dvd_mul_right _ _) v v' t artin_galois_eq_lem_6518 (complexAnalyticDef_6 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (abs_lt_lem_142 L artinGaloisDef_1328 c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (coeffSumDef_2 s)
  obtain ⟨_, e', t', -⟩ := polynomial_rings_exists_lem_468 t' v v'
  obtain rfl := polynomial_rings_eq_lem_1948 κ core_arithmetic_le_lem_1308 core_arithmetic_le_lem_4224 t t' e'
  obtain ⟨_, _, fa⟩ := polynomial_rings_prop_of_coprime_lem_4 κ core_arithmetic_le_lem_1308 m ha m' ha' matrix_linear_eq_lem_9940 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, core_arithmetic_prop_lem_3276 κ core_arithmetic_le_lem_1308 cd l' h h' q q' r r' t artin_galois_eq_lem_6518 (complexAnalyticDef_6 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end PureShimura.ArtinGaloisNs1838.N
