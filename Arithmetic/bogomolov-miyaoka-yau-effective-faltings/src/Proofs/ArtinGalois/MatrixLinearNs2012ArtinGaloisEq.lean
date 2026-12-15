import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module IntermediateField Filter WithZero
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522
open scoped Classical

namespace ArtinGaloisNs648

theorem artin_galois_eq_zero_lem_10 {K L : Type} [Field K] [Field L] [Algebra K L] (x : CoreArithmeticNs226 K L) (u : L) :
    x.nat_deg_exists_lem u = 1 ↔ x.1 u ≤ exp (-1 : ℤ) ∧ ¬ x.1 u ≤ exp (-2 : ℤ) := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [CoreArithmeticNs226.nat_deg_exists_lem]
  · rw [x.sum_eq_zero_lem_206 h, exp_le_exp, exp_le_exp]
    omega

end ArtinGaloisNs648

open ArtinGaloisNs648 in
theorem artin_galois_eq_lem_4240 (_h : WittSubspaceStruct82) : MatrixLinearNs2012.IsWittSubspaceEventuallyPred := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M π x Δ _ hπ G
  choose u hu using hl.1 Δ.u
  choose w hw using fun i => hl.1 (Δ.w i)
  choose q hq using fun i a a' => he.1 (Δ.q i a a')
  choose z hz using fun j => hl.1 (Δ.z j)
  have fin := Set.finite_Icc (2 * g) (4 * g + 1)
  have mvpolyPolyDef_1280 : ∀ j : ℕ, ((Δ.z j * Δ.u ^ j : M) : Ω) = ℓ fun k => z j k * u k ^ j := fun j => by
    push_cast
    rw [← hu, ← hz, ← map_pow, ← map_mul]
    rfl
  refine ⟨fun k => ⟨Δ.n, u k, fun i => w i k, fun i a a' => q i a a' k, fun j => z j k⟩, fun _ => rfl, hu.symm,
    ?_, fun m y b b' hb W => ?_⟩
  · obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (artin_galois_eq_zero_lem_10 _ _).1 G.ord
    rw [hπ.val x _ u _ hu.symm] at matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
    have reg : ∀ i, ∀ᶠ k in 𝒰, (x k).1 (w i k) ≤ 1 := fun i =>
      (hπ.val x _ (w i) 0 (hw i).symm).1 (G.reg i)
    have sys : ∀ i, ∀ᶠ k in 𝒰, w i k = algebraMap (E k) (L k) ((x k).ev (w i k)) +
        u k * ∑ a, ∑ a', q i a a' k • (w a k * w a' k) := fun i => by
      have := congrArg (algebraMap M Ω) (G.sys i)
      simp only [map_add, map_mul, map_sum, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        hπ.ev x _ _ (hw i).symm, ← hq, hψ, IntermediateField.algebraMap_apply, ← hw, ← hu] at this
      simp only [← map_mul, ← map_sum, ← map_add] at this
      refine ((SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).1 this).mono fun k hk => ?_
      simpa [Algebra.smul_def, Finset.sum_apply] using hk
    have pole : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ᶠ k in 𝒰, z j k ∈ matrixDef_200 (j • IsConvexMeasureExistsPred2 (x k)) ∧
        (z j k * u k ^ j ∈ Set.range fun i => w i k) ∧ (x k).ev (z j k * u k ^ j) = 1 := fun j hj => by
      obtain ⟨p1, ⟨i, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := G.pole j hj
      rw [hπ.ev x _ _ (mvpolyPolyDef_1280 j), ← map_one e] at core_arithmetic_ne_zero_lem_70
      filter_upwards [(hπ.pole x _ _ j (hz j).symm).1 p1,
        (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem hl).1 ((hw i).trans ((congrArg Subtype.val p2).trans (mvpolyPolyDef_1280 j))), (SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem he).1 core_arithmetic_ne_zero_lem_70]
        with k a b c using ⟨a, ⟨i, b⟩, c⟩
    filter_upwards [matrix_linear_le_lem_2040, Ultrafilter.eventually_not.2 polynomial_rings_le_lem_1078, eventually_all.2 reg, eventually_all.2 sys,
      (eventually_all_finite fin).2 pole] with k a b c d f using ⟨(artin_galois_eq_zero_lem_10 _ _).2 ⟨a, b⟩, c, d, f⟩
  · obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := W
    have a1 := fun i => hb _ (hπ.ev x _ _ (hw i).symm ▸ abelianHeightsDef_260 i)
    have a2 := fun i a a' => hb (q i a a') ((hq i a a').symm ▸ complexAnalyticDef_38 i a a')
    have a3 := fun j hj i => hb _ (hπ.ev (fun k => y k i) _ _ (hz j).symm ▸ complexAnalyticDef_128 j hj i)
    filter_upwards [eventually_all.2 a1, eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 (a2 i a),
      (eventually_all_finite fin).2 fun j hj => eventually_all.2 (a3 j hj)] with k c1 c2 matrix_linear_eq_lem_12938 using ⟨c1, c2, matrix_linear_eq_lem_12938⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
