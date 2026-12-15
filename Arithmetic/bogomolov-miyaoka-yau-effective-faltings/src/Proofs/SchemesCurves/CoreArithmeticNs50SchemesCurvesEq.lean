import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open Polynomial CategoryTheory AlgebraicGeometry SmoothCurve
open scoped Classical Polynomial.Bivariate

namespace SchemesCurvesNs330

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem schemes_curves_eq_lem_16 (h : IsMatrixLinearNeZeroPred60 C x) (h' : IsMatrixLinearNeZeroPred60 C x') : IsMatrixLinearNeZeroPred60 C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem val_ne_zero_lem_50 (h : IsMatrixLinearNeZeroPred60 C x) : IsMatrixLinearNeZeroPred60 C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem tensor_liouville_prop_lem (h : IsMatrixLinearNeZeroPred60 C x) (n : ℕ) : IsMatrixLinearNeZeroPred60 C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem schemes_curves_mem_lem_240 (h : IsMatrixLinearNeZeroPred60 C x) (le : C ≤ C') : IsMatrixLinearNeZeroPred60 C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem convex_measure_iff_lem_48 (h : IsMatrixLinearNeZeroPred60 C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : IsMatrixLinearNeZeroPred60 C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : SchemesCurvesPointsNs F) {y : M.X} {f : M.X.functionField}

theorem mvpoly_poly_weighted_homog_iff_lem : f ∈ localRing y ↔ M.ι f ∈ M.CoreArithmeticNs16 y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem mvpoly_poly_tot_deg_iff_lem_10 : IsUnitAt y f ↔ IsMatrixLinearNeZeroPred60 (M.CoreArithmeticNs16 y) (M.ι f) := by
  rw [IsUnitAt, IsMatrixLinearNeZeroPred60, mvpoly_poly_weighted_homog_iff_lem M, mvpoly_poly_weighted_homog_iff_lem M, map_inv₀, _root_.map_ne_zero]

theorem artin_galois_ne_zero_lem {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.CoreArithmeticNs16 y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, IsMatrixLinearNeZeroPred60 (M.CoreArithmeticNs16 y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := AbelianHeightsStateNs.SchemesCurvesNs606.inj_exists_lem y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (mvpoly_poly_tot_deg_iff_lem_10 M).1 ((AbelianHeightsStateNs.SchemesCurvesNs606.schemes_curves_iff_lem_58 _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → ArtinGaloisNs1868.V.CoreArithmeticNs226 K L} {d : Derivation K L L}
  {k : ℕ} {A : MatrixLinearNs52 Q d k}

theorem artin_galois_mem_lem_720 (c : ComplexAnalyticNs64 K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [ComplexAnalyticNs64.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem core_arithmetic_mem_lem_34 (Δ : SchemesCurvesNs262 K L m) {R : Subring K} {x : L} (h : ArtinGaloisNs544 R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (core_arithmetic_iff_lem_466 (ha i)) (witt_subspace_mem_lem_370 ⟨i, rfl⟩)

theorem clear (Δ : SchemesCurvesNs262 K L m) {R : Subring K} {b : Bool} (h : ArtinGaloisNs544 R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := core_arithmetic_mem_lem_34 Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact core_arithmetic_iff_lem_466 ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact witt_subspace_mem_lem_370 ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : Space2 A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.WittSubspaceNs l g fun c => c.log_eq_lem_2 Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem matrix_linear_eq_lem_6202 {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b ≤ S.X.CoreArithmeticNs16 y :=
  ((S.artin_galois_eq_lem_7100 j hj).2.1 b).2.2.2 y

include hj in
theorem witt_subspace_mem_lem_654 {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.artin_galois_eq_lem_7100 j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem schemes_curves_ne_zero_lem_170 {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    IsMatrixLinearNeZeroPred60 (S.X.CoreArithmeticNs16 y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (matrix_linear_eq_lem_6202 S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have core_arithmetic_eq_lem_15176 : ∀ c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b, c.φ ∈ S.X.CoreArithmeticNs16 y ∧ c.z ∈ S.X.CoreArithmeticNs16 y ∧ c.val c.h ∈ S.X.CoreArithmeticNs16 y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.artin_galois_eq_lem_7100 b c hc
    have hφ : c.φ ∈ S.X.CoreArithmeticNs16 y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, artin_galois_mem_lem_720 c _ (fun i i' => le (core_arithmetic_iff_lem_466 (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := artin_galois_ne_zero_lem S.X _ _ (fun c hc => mul_mem (le (hβ c)) (core_arithmetic_eq_lem_15176 c hc).2.2) e
  have u' := convex_measure_iff_lem_48 u (le (hβ c)) (core_arithmetic_eq_lem_15176 c hc).2.2
  have lc : c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) ≤ S.X.CoreArithmeticNs16 y := ideal_eventually_lem.2 ⟨fun a ha => le (core_arithmetic_iff_lem_466 ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(core_arithmetic_eq_lem_15176 c hc).1, (core_arithmetic_eq_lem_15176 c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have core_arithmetic_eq_lem_20322 := schemes_curves_mem_lem_240 (G.artin_galois_eq_lem_7100 b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have polynomial_rings_not_lem_24 := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, polynomial_rings_not_lem_24.1, polynomial_rings_not_lem_24.2, (div_ne_zero_iff.1 core_arithmetic_eq_lem_20322.1).1⟩
  convert schemes_curves_eq_lem_16 core_arithmetic_eq_lem_20322 (val_ne_zero_lem_50 (tensor_liouville_prop_lem u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem schemes_curves_exists_lem_156 (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := schemes_curves_ne_zero_lem_170 S hg hj ((S.artin_galois_eq_lem_7100 j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem core_arithmetic_eq_lem_17060 (hk : 0 < k) : IsAmple S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := witt_subspace_mem_lem_654 S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.artin_galois_eq_lem_7100 j hj).2.1 b
  obtain ⟨a, coreArithmeticDef_1982, wittSubspaceDef_750⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := schemes_curves_exists_lem_156 S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' submoduleDef_2 (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, IsMatrixLinearNeZeroPred60 (S.X.CoreArithmeticNs16 z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← mvpoly_poly_tot_deg_iff_lem_10, Scheme.mem_basicOpen _ a z hz, ← AbelianHeightsStateNs.SchemesCurvesNs606.schemes_curves_iff_lem_58,
      AbelianHeightsStateNs.SchemesCurvesNs606.schemes_curves_eq_lem_2740 hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (schemes_curves_ne_zero_lem_170 S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [mvpoly_poly_tot_deg_iff_lem_10, e]
    exact schemes_curves_eq_lem_16 (tensor_liouville_prop_lem (schemes_curves_ne_zero_lem_170 S hg hj hy).1 _) ((key y hy).2 wittSubspaceDef_750)
  obtain ⟨b', hz⟩ := witt_subspace_mem_lem_654 S hj hz
  obtain ⟨u, -, -, n⟩ := schemes_curves_ne_zero_lem_170 S hg hj hz
  have le := (matrix_linear_eq_lem_6202 S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have log_sum_prod_exists_lem := le (core_arithmetic_mem_lem_34 _ hu b')
  rw [mvpoly_poly_weighted_homog_iff_lem, mvpoly_poly_tot_deg_iff_lem_10, e]
  refine ⟨e' ▸ mul_mem m1 log_sum_prod_exists_lem, fun hs => ?_⟩
  have complexAnalyticDef_140 := convex_measure_iff_lem_48 (e' ▸ hs) m1 log_sum_prod_exists_lem
  have surjDef_24 : z ∈ S.U j b := (matrix_linear_eq_lem_6202 S hj).2 (ideal_eventually_lem.2 ⟨fun a ha => le (core_arithmetic_iff_lem_466 ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (witt_subspace_mem_lem_370 ⟨i, rfl⟩)) complexAnalyticDef_140.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact coreArithmeticDef_1982 ((key z surjDef_24).1 (convex_measure_iff_lem_48 hs (pow_mem (schemes_curves_ne_zero_lem_170 S hg hj surjDef_24).1.2.1 _) ((matrix_linear_eq_lem_6202 S hj).1 surjDef_24 hβ)))

theorem mvpolyPolyIdealDef_4 : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), IsPresentation g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => schemes_curves_exists_lem_156 S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (matrix_linear_eq_lem_6202 S h₀).1 ((S.artin_galois_eq_lem_7100 j₀ h₀).2.1 false).2.1 (core_arithmetic_iff_lem_466 (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := witt_subspace_mem_lem_654 S hj hV
  obtain ⟨u, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := schemes_curves_ne_zero_lem_170 S hg hj hy
  have le := (matrix_linear_eq_lem_6202 S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [mvpoly_poly_weighted_homog_iff_lem, e1]
    exact le (core_arithmetic_mem_lem_34 _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [mvpoly_poly_tot_deg_iff_lem_10, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self convexMeasureDef_106]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [mvpoly_poly_weighted_homog_iff_lem, e2]
    exact mul_mem u.2.2 (le (core_arithmetic_iff_lem_466 (A.glue j hj _ (τ i).1.2).1))
  · rw [mvpoly_poly_tot_deg_iff_lem_10, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact val_ne_zero_lem_50 u

end SchemesCurvesNs330

theorem schemes_curves_eq_lem_1942 (_h : CoreArithmeticStruct230) : IsSchemesCurvesExistsPred70 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨SchemesCurvesNs330.core_arithmetic_eq_lem_17060 S hg hk, SchemesCurvesNs330.mvpolyPolyIdealDef_4 S hg⟩

end Arithmetic2.CoreArithmeticNs50
