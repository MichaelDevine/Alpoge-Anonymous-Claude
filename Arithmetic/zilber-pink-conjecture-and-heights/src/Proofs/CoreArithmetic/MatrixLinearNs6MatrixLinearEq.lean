import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.MatrixLinear.SPolynomialRingsNs8

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix PureShimura PureShimura.L MixedShimura.S
open MatrixLinearNs2372 (AbelianHeightsNs14 PolynomialRingsNs660)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 low IsMatrixLinearIffPred110 MatrixLinearNs2262 MatrixLinearNs1734)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : AbelianHeightsNs14 g K} {v v' : MatrixLinearNs2262 g r K} {S S' : MatrixLinearNs1734 r K} {x y : IsPolynomialRingsEqPred490 n K}

theorem matrix_linear_eq_lem_7934 (x : IsPolynomialRingsEqPred490 n K) : artinGaloisDef_56 ρ K x = ∑ i, x i • mvpolyPolyMvpolyDef_106 K (ρ (Pi.single i 1)) := rfl
theorem core_arithmetic_eq_lem_1620 (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_56 ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (matrix_linear_eq_lem_7934 x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem matrix_eq_lem_596 (φ : K →ₗ[ℚ] ℚ) (x : IsPolynomialRingsEqPred490 n K) : (artinGaloisDef_56 ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← core_arithmetic_eq_lem_1620, matrix_linear_eq_lem_7934, matrix_linear_eq_lem_7934]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => matrix_linear_eq_of_matrix_lem_24 φ _ _)
theorem artin_galois_eq_lem_5810 (f : K →+* K') (x : IsPolynomialRingsEqPred490 n K) : (artinGaloisDef_56 ρ K x).map f = artinGaloisDef_56 ρ K' (f ∘ x) := by ext; simp [matrix_linear_eq_lem_7934, mvpolyPolyMvpolyDef_106, Matrix.sum_apply]
theorem sum_eq_lem_798 (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_56 ρ K (matrix_det_eq_lem_2 K x) = mvpolyPolyMvpolyDef_106 K (ρ x) := (artin_galois_eq_lem_5810 (Rat.castHom K) x).symm.trans (by rw [core_arithmetic_eq_lem_1620]; rfl)
theorem core_arithmetic_eq_lem_5386 {G : ℕ} {A : AbelianHeightsNs14 G K} : PolynomialRingsNs660 A ↔ ∀ φ : K →ₗ[ℚ] ℚ, PolynomialRingsNs660 (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = mvpolyPolyMvpolyDef_106 K (J (Fin G) ℚ) from (abs_lt_lem_276 (Rat.castHom K)).symm, matrix_eq_lem_744, matrix_eq_lem_1770]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => matrix_eq_zero_lem_182 fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem abs_prod_exists_lem_2 {G : ℕ} : PolynomialRingsNs660 (0 : AbelianHeightsNs14 G K) := by simp [PolynomialRingsNs660]
theorem core_arithmetic_iff_lem_266 (i j) : linearRecurrenceDef c a v S (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = S i j := by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
variable (M : IsMatrixLinearIffPred110)
include M
theorem core_arithmetic_eq_lem_3184 : linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem core_arithmetic_eq_lem_19842 : OptimalSubvarieties.artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem matrix_linear_eq_lem_9472 : linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem matrix_linear_eq_zero_lem_534 : linearRecurrenceDef (0 : K) (0 : AbelianHeightsNs14 g K) (0 : MatrixLinearNs2262 g r K) 0 = 0 := by simpa using matrix_linear_eq_lem_9472 (c := (0 : K)) (c' := 0) (a := (0 : AbelianHeightsNs14 g K)) (a' := 0) (v := (0 : MatrixLinearNs2262 g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem matrix_linear_eq_lem_9388 (t : K) : t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := by
  simpa [matrix_linear_eq_zero_lem_534 M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem inj_eq_lem_498 : -linearRecurrenceDef c a v S = linearRecurrenceDef (-c) (-a) (-v) (-S) := by simpa using matrix_linear_eq_lem_9388 (c := c) (a := a) (v := v) (S := S) M (-1)
namespace PolynomialRingsNs1260
variable (P : PolynomialRingsNs1260 𝔲 D ρ)
include P
omit M in
theorem matrix_inj_exists_lem_4 : Function.Injective (artinGaloisDef_56 ρ K) := (injective_iff_map_eq_zero _).2 fun x h => matrix_eq_zero_lem_294 fun φ =>
  P.inj (by rw [← matrix_eq_lem_596, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : IsPolynomialRingsEqPred490 n K) : ∃ c a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ artinGaloisDef_56 ρ K x = linearRecurrenceDef c a v S := by
  choose t ht using fun i => ((P.IsMatrixLinearLePred72 _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨core_arithmetic_eq_lem_5386.2 fun φ => matrix_eq_lem_596 φ x ▸ ((P.IsMatrixLinearLePred72 _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, mvpolyPolyMvpolyDef_106 K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, mvpolyPolyMvpolyDef_106, e, -Rat.cast_inj] using this
  rw [matrix_linear_eq_lem_7934, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem combinatorics_graph_eq_lem_462 (c : K) (h : PolynomialRingsNs660 a) (v : MatrixLinearNs2262 g r K) (h' : S.IsSymm) : ∃ x, artinGaloisDef_56 ρ K x = linearRecurrenceDef c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize linearRecurrenceDef c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • matrix_det_eq_lem_2 K (Λ (single i j 1)), matrix_eq_zero_lem_182 fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.IsMatrixLinearLePred72 (A.map φ)).1 ⟨core_arithmetic_eq_lem_5386.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [matrix_eq_lem_596, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, matrix_det_eq_lem_2, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem core_arithmetic_eq_lem_19390 (x y : IsPolynomialRingsEqPred490 n K) : artinGaloisDef_56 ρ K (ad D.L K x *ᵥ y) = artinGaloisDef_56 ρ K x * artinGaloisDef_56 ρ K y - artinGaloisDef_56 ρ K y * artinGaloisDef_56 ρ K x := by
  have : ∀ u, artinGaloisDef_56 ρ K (ad D.L K (matrix_det_eq_lem_2 K u) *ᵥ y) = artinGaloisDef_56 ρ K (matrix_det_eq_lem_2 K u) * artinGaloisDef_56 ρ K y - artinGaloisDef_56 ρ K y * artinGaloisDef_56 ρ K (matrix_det_eq_lem_2 K u) := fun u =>
    matrix_eq_zero_lem_182 fun φ => by
      rw [matrix_eq_lem_596, Matrix.map_sub _ φ.map_sub, sum_eq_lem_798, matrix_eq_lem_744, matrix_eq_lem_1770, matrix_eq_lem_596, ← P.matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_zero_lem_1356]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (matrix_sum_eq_lem_132 (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • matrix_det_eq_lem_2 K (Pi.single i 1) from funext fun j => by simp [matrix_det_eq_lem_2, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem coreArithmeticDef_62 (e : artinGaloisDef_56 ρ K x = linearRecurrenceDef c a v S) : PolynomialRingsNs660 a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (core_arithmetic_eq_lem_3184 M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem core_arithmetic_eq_lem_6946 (e : artinGaloisDef_56 ρ K x = linearRecurrenceDef c a v S) (e' : artinGaloisDef_56 ρ K y = linearRecurrenceDef c' a' v' S') : artinGaloisDef_56 ρ K (ad D.L K x *ᵥ y) =
    linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.core_arithmetic_eq_lem_19390, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.coreArithmeticDef_62 M e).1 (P.coreArithmeticDef_62 M e').1]
theorem core_arithmetic_iff_lem_702 : artinGaloisDef_56 ρ K (matrix_det_eq_lem_2 K D.w) = linearRecurrenceDef (-1) 0 0 0 := by
  rw [sum_eq_lem_798, P.w, OptimalSubvarieties.IsConvexMeasureLtPred, inj_eq_lem_498 M]
  exact (matrix_linear_eq_lem_10452 (Rat.castHom K) _ _ _ _).trans (by simp)
theorem convex_measure_mem_lem_12 {k : ℕ} (e : artinGaloisDef_56 ρ K x = linearRecurrenceDef c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [submodule_iff_lem_66, ← P.matrix_inj_exists_lem_4.eq_iff, W, P.core_arithmetic_eq_lem_6946 M (P.core_arithmetic_iff_lem_702 M) e, map_smul, e, matrix_linear_eq_lem_9388 M, core_arithmetic_eq_lem_3184 M]; simp [matrixLinearDef_962]
theorem matrixLinearDef_936 : x ∈ G D K 0 ↔ ∃ c a, artinGaloisDef_56 ρ K x = linearRecurrenceDef c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.convex_measure_mem_lem_12 M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.convex_measure_mem_lem_12 M e).2 (by simp)⟩
theorem sum_eq_lem_26 : x ∈ G D K 1 ↔ ∃ v, artinGaloisDef_56 ρ K x = linearRecurrenceDef 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((core_arithmetic_eq_lem_3184 M).2 (by simpa [two_smul, eq_comm] using (P.convex_measure_mem_lem_12 M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.convex_measure_mem_lem_12 M e).2 (by simp)⟩
theorem coreArithmeticDef_14 : x ∈ G D K 2 ↔ ∃ S, artinGaloisDef_56 ρ K x = linearRecurrenceDef 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.convex_measure_mem_lem_12 M e).1 h
    exact ⟨S, e.trans ((core_arithmetic_eq_lem_3184 M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.convex_measure_mem_lem_12 M e).2 (by simp)⟩
end PolynomialRingsNs1260
theorem complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4 := fun _ _ _ _ _ _ P _ _ _ => ⟨P.matrix_inj_exists_lem_4, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.combinatorics_graph_eq_lem_462 M c p v q⟩,
  P.core_arithmetic_eq_lem_19390, fun _ => P.matrixLinearDef_936 M, fun _ => P.sum_eq_lem_26 M, fun _ => P.coreArithmeticDef_14 M⟩
end MixedShimura.MatrixLinearNs6
