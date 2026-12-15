import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.ArtinGalois.ArtinGaloisNs1708MvpolyPoly6

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V NumberField Module Height SmoothCurve SmoothCurve.AbelianHeightsStateNs SchemesCurvesNs522 ArtinGaloisNs1708 WithZero MilnorWood
namespace AbelianHeightsNs246
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

theorem const (x : CoreArithmeticNs226 K L) {w : L} (h : ∀ P : CoreArithmeticNs226 K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ matrixDef_200 (-IsConvexMeasureExistsPred2 x) := artin_galois_iff_lem_392.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using matrix_linear_le_lem_50 (n := 0) (P.schemes_curves_le_lem_178 (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (abs_le_lem_1042 P _)
  rwa [matrix_linear_eq_of_deg_lem_10 (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem IsTensorLiouvilleLtPred {x P : CoreArithmeticNs226 K L} {t : L} (h : t ∈ matrixDef_200 (IsConvexMeasureExistsPred2 x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using artin_galois_iff_lem_392.1 h P

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem artin_galois_eventually_lem_20 (P : CoreArithmeticNs226 K L) (a : K) : P.ev (algebraMap K L a) = a := P.mvpoly_poly_eq_lem_994 (by simp)

theorem mvpoly_poly_finrank_eq_zero_lem {x : CoreArithmeticNs226 K L} {t z u : L} (ht : t ∈ matrixDef_200 (IsConvexMeasureExistsPred2 x)) (core_arithmetic_prop_lem_698 : x.nat_deg_exists_lem t = -1) (hz : z ∈ matrixDef_200 (IsConvexMeasureExistsPred2 x))
    (ou : x.nat_deg_exists_lem u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, CoreArithmeticNs226.nat_deg_exists_lem] at core_arithmetic_prop_lem_698
  have u0 : u ≠ 0 := fun h => by simp [h, CoreArithmeticNs226.nat_deg_exists_lem] at ou
  have witt_subspace_prop_lem_328 := x.sum_eq_zero_lem_206 t0
  have val_iff_lem_340 := x.sum_eq_zero_lem_206 u0
  rw [core_arithmetic_prop_lem_698, neg_neg] at witt_subspace_prop_lem_328
  rw [ou] at val_iff_lem_340
  have coeffDef_70 : x.1 z ≤ exp 1 := by simpa using artin_galois_iff_lem_392.1 hz x
  have core_arithmetic_eq_lem_19620 : x.1 (t * u) = 1 := by rw [map_mul, witt_subspace_prop_lem_328, val_iff_lem_340, ← exp_add]; simp
  have mvpolyPolyDef_1280 : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, witt_subspace_prop_lem_328]; gcongr) core_arithmetic_eq_lem_19620
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.matrix_linear_prop_lem_644 (by rw [inv, map_inv₀, core_arithmetic_eq_lem_19620, inv_one]) core_arithmetic_eq_lem_19620.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), artin_galois_eventually_lem_20]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : CoreArithmeticNs226 K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (abs_le_lem_1042 P a) h)
  have all : ∀ P : CoreArithmeticNs226 K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.artin_galois_iff_lem_356 (P.1.map_add_le mvpolyPolyDef_1280 (reg _ _ _ core_arithmetic_eq_lem_19620.le)), P.matrix_linear_eq_lem_3936 mvpolyPolyDef_1280 (reg _ _ _ core_arithmetic_eq_lem_19620.le),
          P.matrix_linear_prop_lem_644 (abs_le_lem_1042 _ _) core_arithmetic_eq_lem_19620.le, artin_galois_eventually_lem_20, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, val_iff_lem_340, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using matrix_linear_le_lem_50 this
    · exact P.1.map_add_le (IsTensorLiouvilleLtPred hz p) (reg _ _ _ (IsTensorLiouvilleLtPred ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [artin_galois_eventually_lem_20, P.matrix_linear_eq_lem_3936 (IsTensorLiouvilleLtPred hz p) (reg _ _ _ (IsTensorLiouvilleLtPred ht p)), P.matrix_linear_prop_lem_644 (abs_le_lem_1042 _ _) (IsTensorLiouvilleLtPred ht p), artin_galois_eventually_lem_20] at this
  rw [← this]
  ring

theorem convex_measure_eq_lem_10 {m : ℕ} {x : CoreArithmeticNs226 K L} {y : Fin m → CoreArithmeticNs226 K L} {t : L} {Δ : ArtinGaloisNs88 K L} {b : Set K} (ht : t ∈ matrixDef_200 (IsConvexMeasureExistsPred2 x))
    (core_arithmetic_prop_lem_698 : x.nat_deg_exists_lem t = -1) (ap : CoreArithmeticNs1634 x y) (G : Δ.CoreArithmeticNs3170 0 x) (w : Δ.ConvexMeasureNs78 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := mvpoly_poly_finrank_eq_zero_lem ht core_arithmetic_prop_lem_698 hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end AbelianHeightsNs246

theorem log_eq_lem_120 (_h : WittSubspaceStruct256) : MatrixLinearNs2012.IsPrimeZmodLtPred8 := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht core_arithmetic_prop_lem_698 ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.ConvexMeasureNs78 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ matrix_linear_ne_zero_lem_350 e w => by
    obtain ⟨n0, d⟩ := AbelianHeightsNs246.convex_measure_eq_lem_10 ht core_arithmetic_prop_lem_698 ap (hT Δ matrix_linear_ne_zero_lem_350) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := core_arithmetic_eq_lem_13762.val_fld_5156 E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (WittSubspaceNs964.witt_subspace_ne_zero_lem_230 _ ha) one_ne_zero one_ne_zero (convex_measure_eq_lem_52 (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [WittSubspaceNs964.mvpoly_poly_abs_eq_lem, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold diffHeight
    linarith
  · obtain ⟨Δ, matrix_linear_ne_zero_lem_350, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ matrix_linear_ne_zero_lem_350 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, matrix_linear_ne_zero_lem_350, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ matrix_linear_ne_zero_lem_350 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
