import Proofs.CoreArithmetic.CoreArithmeticNs2466DetEq66
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 MvPowerSeries
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : ArtinGaloisNs1828 n l} {μ ν : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {g u x : CoreArithmeticNs1920 n A}
end
def IsCoreArithmeticExistsPred304 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e _ => (∀ g ∈ MatrixLinearNs1452.G e.H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) (⊤ : Subring e.W), MatrixLinearNs34 e.H.L g) ∧
  (∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, ∃ g' ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, g * g' = 1) ∧ ∀ N, ∀ x ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, CoreArithmeticNs3786 p e.H ⊤ (2 * N) x ∧ CoreArithmeticNs3732 e.H e.μ x
theorem core_arithmetic_eq_lem_3580 (w : IsNcardAbsExistsPred22) (rel : MatrixLinearNs1452.IsAbsExistsPred212) : IsCoreArithmeticExistsPred304 := fun s => (rel _ _ s.H s.hH.1).core_arithmetic_eq_lem_240 fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (schemes_curves_eq_lem_1380 (core_arithmetic_eq_lem_20546 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨schemes_curves_eq_lem_1120 (core_arithmetic_le_of_abs_lem_2 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) q) (core_arithmetic_eq_lem_7518 (polynomial_rings_exists_lem_10 (r g m.1).1)), matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (core_arithmetic_eq_lem_15012 m.1)⟩⟩
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {α β : CoreArithmeticNs1920 D.n ℚ} {d k M N : ℕ}
def IsAbsExistsPred142 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 22)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {L _ U _} I => U.AbelianHeightsNs490 → ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, U.CoreArithmeticNs3878 {z | ∃ x' g, MatrixLinearNs34 e.H.L g ∧ IsCoreArithmeticExistsPred412 N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem abs_lt_lem_386 (w : IsNcardAbsExistsPred22) (witt_subspace_eq_lem_2366 : IsCoreArithmeticExistsPred304) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (polynomial_rings_eq_lem_4404 : IsPolynomialRingsMemPred10) (matrixLinearDef_1292 : IsPrimeCoprimeAbsExistsPred2) : IsAbsExistsPred142 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 witt_subspace_eq_lem_2366) <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <| core_arithmetic_eq_lem_10648 polynomial_rings_eq_lem_4404 <| core_arithmetic_eq_lem_10648 matrixLinearDef_1292 <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ matrixLinearDef_1292 _ polynomial_rings_eq_lem_4404 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ witt_subspace_eq_lem_2366 N M c a m U φ I l nb matrixLinearDef_510 _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := witt_subspace_eq_lem_2366.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, linear_recurrence_eq_lem_228⟩ := e.val_fld_2590.fin M c
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsSubmoduleIffPred (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (sum_le_of_card_lem_18 matrixLinearDef_510 (polynomial_rings_eq_lem_4404 _ E₀ IsMvpolyPolyCoeffNeZeroPred M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × CoreArithmeticNs1920 D.n (ZMod (3 * M)) => {z | ∃ x' g, MatrixLinearNs34 e.H.L g ∧
    IsCoreArithmeticExistsPred412 N i.1.1 (κ i.2) (z.comp I.x) x' (g * (cont_eq_lem_108 p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, linear_recurrence_eq_lem_486 i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, matrix_linear_eq_lem_662, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨τ, s, hs, ⟨h, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩, v⟩ := f.ty2 N ν hν
  have k := complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 polynomial_rings_le_lem_1078 (abs_eq_lem_482 f.del.1 f.del.2 N).1) (core_arithmetic_eq_lem_25606 hb)
  obtain ⟨d', β', h_step_hyp_36872, hb', matrixLinearDef_800⟩ := (matrixLinearDef_1292.2.2.1 _ (prime_mem_lem_40 k)).2
  rw [norm_lt_lem_98 hb', ← matrix_eq_lem_1392] at matrixLinearDef_800
  replace hb' := core_arithmetic_eq_lem_25606 hb'
  generalize β'⁻¹ = β' at hb' matrixLinearDef_800
  have core_arithmetic_le_lem_1704 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, core_arithmetic_eq_lem_21856 hb, mul_one]
  have ha : ArtinGaloisNs3002 D D (p ^ (2 * N)) _ := core_arithmetic_eq_of_coprime_lem (h_step_hyp_36872.mul_left cd) (by convert complex_analytic_prop_lem_10 hb' k using 1; ring) matrixLinearDef_800
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at core_arithmetic_le_lem_1704 ha matrixLinearDef_800
  obtain ⟨a', m', val_fld_48, E', u'⟩ := linear_recurrence_eq_lem_228 _ (e.IsMvpolyPolyCardExistsPred10 _ _ _ ha (matrix_linear_eq_lem_3546 u))
  obtain ⟨i, hi⟩ := linear_recurrence_eq_lem_500 α ha matrixLinearDef_800
  obtain ⟨x, ε₀, -, e2, -, matrix_linear_eq_lem_9940, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (inj_eq_lem_368 e.toLoc)) (matrix_linear_mem_lem_1272 u (show mvpolyPolyDef_574 e ε₀ * E = mvpolyPolyDef_574 e ε * E by
    simpa only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one] using congrArg (fun x : ArtinGaloisNs1316 e => x * coeff_deg_sum_mem_lem β⁻¹) (matrix_linear_eq_lem_9940.trans matrix_linear_eq_lem_662.symm)))
  obtain ⟨x', ε', rfl, f2, -, linear_recurrence_eq_lem_836, -⟩ := r M c a' (f1 m') β' val_fld_48 E' ⟨d', h_step_hyp_36872, hb'⟩ (schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ u')
  have b := linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (witt_subspace_eq_lem_2366.1 _ m₀.1)) (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 I.fr.1.1) z)
  obtain ⟨g, g2, coreArithmeticDef_2204⟩ := conj (core_arithmetic_eq_lem_20546 w _).2.1 (core_arithmetic_le_of_abs_lem_2 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) hν) (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 e2) (linear_recurrence_eq_lem_872 b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (det_eq_of_matrix_lem_126 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact MatrixLinearNs1352.card_norm_le_of_matrix_lem_2 (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 f2)) (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (witt_subspace_eq_lem_2366.1 s (Submonoid.mem_sup_left hs.1))) (polynomial_rings_exists_lem_10 g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_step_hyp_36872, mul_one β ▸ complex_analytic_prop_lem_10 hb (matrix_iff_lem_14 hb'.1), one_mul β' ▸ complex_analytic_prop_lem_10 (matrix_iff_lem_14 hb.1) hb', rfl, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (cont_eq_lem_108 p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * cont_eq_lem_108 p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (det_eq_of_matrix_lem_126 b), mul_assoc s, ← mul_assoc (cont_eq_lem_108 _ _ _ _ _ _), ← coreArithmeticDef_2204]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := abs_exists_lem_176 ht
  obtain ⟨s, rfl⟩ := abs_exists_lem_176 hs.1
  have cm : diagonal t * mvpolyPolyDef_574 e (diagonal s * cont_eq_lem_108 p e.H e.μ N ν e.W) = mvpolyPolyDef_574 e (diagonal s * cont_eq_lem_108 p e.H e.μ N ν e.W) * diagonal t := by
    rw [cont_eq_lem_108, diagonal_mul_diagonal, show mvpolyPolyDef_574 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : mvpolyPolyDef_574 e ε'⁻¹ * mvpolyPolyDef_574 e ε' = 1 := by
    rw [← matrix_eq_lem_114, nonsing_inv_mul _ (core_arithmetic_le_lem_1128 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = mvpolyPolyDef_574 e _ * E
  rw [← mul_one α, ← core_arithmetic_eq_lem_13728 hb, ← mul_assoc, core_arithmetic_le_lem_1704, ← Matrix.one_mul E', ← i, matrix_eq_lem_2252, matrix_eq_lem_2252, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), linear_recurrence_eq_lem_836, Matrix.mul_assoc _ (mvpolyPolyDef_574 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, matrix_eq_lem_114 _ F, ← Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), cm, Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), ← matrix_linear_eq_lem_662, matrix_eq_lem_114 ε'⁻¹, matrix_eq_lem_114 _ ε₀]
  simp only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one])
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
