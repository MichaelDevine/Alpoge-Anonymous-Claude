import Mathlib

set_option autoImplicit false

namespace PureShimura.TensorLiouvilleNs16.T
open MvPolynomial

variable {k σ : Type*} [Field k] (V : ValuationSubring k)
def MatrixLinearNs356 (a : MvPolynomial σ k) : Prop := ∀ d, a.coeff d ∈ V
def MatrixLinearNs120 (a : MvPolynomial σ k) : Prop := MatrixLinearNs356 V a ∧ ∃ d, V.valuation (a.coeff d) = 1
variable {V}

theorem mvpoly_poly_coeff_iff_lem_6 {a : MvPolynomial σ k} : MatrixLinearNs356 V a ↔ a ∈ (map V.subtype : MvPolynomial σ V →+* _).range := by
  refine ⟨fun h => ?_, by rintro ⟨b, rfl⟩ d; rw [coeff_map]; exact (b.coeff d).2⟩
  rw [a.as_sum]
  exact sum_mem fun d _ => ⟨monomial d ⟨_, h d⟩, map_monomial ..⟩

theorem mvpoly_poly_coeff_iff_lem_12 {b : MvPolynomial σ V} : MatrixLinearNs120 V (map V.subtype b) ↔ map (IsLocalRing.residue V) b ≠ 0 := by
  rw [MatrixLinearNs120, and_iff_right (mvpoly_poly_coeff_iff_lem_6.mpr ⟨b, rfl⟩), ne_zero_iff]
  refine exists_congr fun d => ?_
  rw [coeff_map, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, V.valuation_eq_one_iff]; rfl

theorem MatrixLinearNs120.mul {a b : MvPolynomial σ k} (ha : MatrixLinearNs120 V a) (hb : MatrixLinearNs120 V b) : MatrixLinearNs120 V (a * b) := by
  obtain ⟨a, rfl⟩ := mvpoly_poly_coeff_iff_lem_6.mp ha.1
  obtain ⟨b, rfl⟩ := mvpoly_poly_coeff_iff_lem_6.mp hb.1
  rw [← map_mul, mvpoly_poly_coeff_iff_lem_12, map_mul]
  exact mul_ne_zero (mvpoly_poly_coeff_iff_lem_12.mp ha) (mvpoly_poly_coeff_iff_lem_12.mp hb)

theorem MatrixLinearNs120.matrix_linear_ne_zero_of_matrix_lem_2 {a : MvPolynomial σ k} (ha : MatrixLinearNs120 V a) : a ≠ 0 := by
  rintro rfl; simpa using ha.2

theorem mvpoly_poly_mem_lem_18 (d : σ →₀ ℕ) : MatrixLinearNs120 V (monomial d (1 : k)) := by
  rw [← map_one V.subtype, ← map_monomial, mvpoly_poly_coeff_iff_lem_12]; simp

theorem MatrixLinearNs356.smul {a : MvPolynomial σ k} (ha : MatrixLinearNs356 V a) {c : k} (hc : c ∈ V) : MatrixLinearNs356 V (c • a) :=
  fun d => mul_mem hc (ha d)

theorem cont_eq_lem (V : ValuationSubring k) {a : MvPolynomial σ k} (h : a ≠ 0) : ∃ c : k, c ≠ 0 ∧ MatrixLinearNs120 V (c • a) := by
  obtain ⟨d, hd, m⟩ := a.support.exists_max_image (fun d => V.valuation (a.coeff d)) (support_nonempty.mpr h)
  have n := mem_support_iff.mp hd
  refine ⟨_, inv_ne_zero n, fun e => (V.valuation_le_one_iff _).mp ?_, d, by simp [n]⟩
  rw [coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  refine inv_mul_le_one_of_le₀ ?_ zero_le'
  by_cases he : e ∈ a.support
  · exact m e he
  · simp [notMem_support_iff.mp he]

theorem MatrixLinearNs356.polynomial_rings_eq_lem_18 {a b : MvPolynomial σ k} (hb : MatrixLinearNs120 V b) (h : MatrixLinearNs356 V (a * b)) : MatrixLinearNs356 V a := by
  by_cases a0 : a = 0
  · intro d; simp [a0]
  obtain ⟨c, c0, hc⟩ := cont_eq_lem V a0
  obtain ⟨d, hd⟩ := (hc.mul hb).2
  rw [smul_mul_assoc, coeff_smul, smul_eq_mul, map_mul] at hd
  rw [← inv_smul_smul₀ c0 a]
  refine hc.1.smul ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hd]
  exact (V.valuation_le_one_iff _).mpr (h d)

variable (V σ) (F : Type*) [Field F] [Algebra (MvPolynomial σ k) F] [IsFractionRing (MvPolynomial σ k) F] [Algebra k F]
  [IsScalarTower k (MvPolynomial σ k) F]
local notation "ι" => algebraMap (MvPolynomial σ k) F

omit [IsFractionRing (MvPolynomial σ k) F] in
variable {σ F} in
theorem mvpoly_poly_exists_lem_78 (c : k) (a : MvPolynomial σ k) : ι (c • a) = c • ι a :=
  map_smul (IsScalarTower.toAlgHom k (MvPolynomial σ k) F) c a

theorem mvpoly_poly_exists_lem_226 {f : F} (h : f ≠ 0) : ∃ (c : k) (a b : MvPolynomial σ k), c ≠ 0 ∧ MatrixLinearNs120 V a ∧ MatrixLinearNs120 V b ∧ (c • f) * ι b = ι a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) f
  obtain ⟨c, c0, hc⟩ := cont_eq_lem V (a := a) fun e => h (by simp [e])
  obtain ⟨c', h_ne_zero_hyp_170, hc'⟩ := cont_eq_lem V (nonZeroDivisors.ne_zero hb)
  refine ⟨c / c', _, _, div_ne_zero c0 h_ne_zero_hyp_170, hc, hc', ?_⟩
  rw [mvpoly_poly_exists_lem_78, mvpoly_poly_exists_lem_78, smul_mul_smul_comm, div_mul_cancel₀ _ h_ne_zero_hyp_170, div_mul_cancel₀ _ (div_ne_zero_iff.mp h).2]

def matrix_linear_dvd_of_ideal_prime_lem : ValuationSubring F where
  carrier := {f | ∃ a b : MvPolynomial σ k, MatrixLinearNs356 V a ∧ MatrixLinearNs120 V b ∧ f * ι b = ι a}
  mul_mem' := fun ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨a * a', b * b',
    mvpoly_poly_coeff_iff_lem_6.mpr (mul_mem (mvpoly_poly_coeff_iff_lem_6.mp ha) (mvpoly_poly_coeff_iff_lem_6.mp ha')), hb.mul hb', by rw [map_mul, map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨a * b' + a' * b, b * b', mvpoly_poly_coeff_iff_lem_6.mpr (add_mem
    (mul_mem (mvpoly_poly_coeff_iff_lem_6.mp ha) (mvpoly_poly_coeff_iff_lem_6.mp hb'.1)) (mul_mem (mvpoly_poly_coeff_iff_lem_6.mp ha') (mvpoly_poly_coeff_iff_lem_6.mp hb.1))), hb.mul hb', by
      rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
  one_mem' := ⟨1, 1, (mvpoly_poly_mem_lem_18 0).1, mvpoly_poly_mem_lem_18 0, one_mul _⟩
  zero_mem' := ⟨0, 1, fun _ => zero_mem _, mvpoly_poly_mem_lem_18 0, by simp⟩
  neg_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨-a, b, mvpoly_poly_coeff_iff_lem_6.mpr (neg_mem (mvpoly_poly_coeff_iff_lem_6.mp ha)), hb, by rw [map_neg, ← e, neg_mul]⟩
  mem_or_inv_mem' f := by
    by_cases h : f = 0
    · exact .inl ⟨0, 1, fun _ => zero_mem _, mvpoly_poly_mem_lem_18 0, by simp [h]⟩
    obtain ⟨c, a, b, c0, ha, hb, e⟩ := mvpoly_poly_exists_lem_226 σ V F h
    refine (V.mem_or_inv_mem c).symm.imp (fun m => ⟨_, b, ha.1.smul m, hb, ?_⟩) fun m => ⟨_, a, hb.1.smul m, ha, ?_⟩
    · rw [mvpoly_poly_exists_lem_78, ← e, smul_mul_assoc, inv_smul_smul₀ c0]
    · rw [mvpoly_poly_exists_lem_78, ← e, smul_mul_assoc, mul_smul_comm, inv_mul_cancel_left₀ h]
variable {V σ F}

theorem mvpoly_poly_iff_lem_36 {a : MvPolynomial σ k} : ι a ∈ matrix_linear_dvd_of_ideal_prime_lem σ V F ↔ MatrixLinearNs356 V a :=
  ⟨fun ⟨_, _, ha, hb, e⟩ => .polynomial_rings_eq_lem_18 hb (IsFractionRing.injective _ F ((map_mul ..).trans e) ▸ ha),
    fun h => ⟨a, 1, h, mvpoly_poly_mem_lem_18 0, by simp⟩⟩

theorem matrix_linear_exists_of_mvpoly_poly_lem_56 {a b : MvPolynomial σ k} (ha : MatrixLinearNs356 V a) (hb : MatrixLinearNs120 V b) : ι a / ι b ∈ matrix_linear_dvd_of_ideal_prime_lem σ V F :=
  ⟨a, b, ha, hb, div_mul_cancel₀ _ (by simpa using hb.matrix_linear_ne_zero_of_matrix_lem_2)⟩

theorem matrix_linear_ne_zero_lem_470 (f : F) : ∃ c : k, c ≠ 0 ∧ c • f ∈ matrix_linear_dvd_of_ideal_prime_lem σ V F := by
  by_cases h : f = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  obtain ⟨c, a, b, c0, ha, hb, e⟩ := mvpoly_poly_exists_lem_226 σ V F h
  exact ⟨c, c0, a, b, ha.1, hb, e⟩

theorem val_exists_of_submodule_lem_2 (W : Submodule k F) (fg : W.FG) (f : F →ₗ[k] k) :
    ∃ c, ∀ y ∈ W, y ∈ matrix_linear_dvd_of_ideal_prime_lem σ V F → V.valuation (f y) ≤ V.valuation c := by
  classical
  obtain ⟨s, rfl⟩ := fg
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial σ k)) s
  obtain ⟨c, c0, hc⟩ := cont_eq_lem V (nonZeroDivisors.ne_zero q.2)
  choose! a ha using hq
  have key : ∀ y ∈ Submodule.span k (s : Set F), ∃ r ∈ restrictSupport k (s.biUnion fun y => (a y).support : Set (σ →₀ ℕ)),
      ι r = y * ι (c • q.1) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨c • a y, Submodule.smul_mem _ _ fun d hd => Finset.mem_biUnion.mpr ⟨y, hy, hd⟩, by
        rw [mvpoly_poly_exists_lem_78, mvpoly_poly_exists_lem_78, ha y hy, mul_smul_comm, mul_comm, Algebra.smul_def q.1]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨r, m, e⟩ := hy
      obtain ⟨r', m', e'⟩ := hz
      exact ⟨r + r', add_mem m m', by rw [map_add, e, e', add_mul]⟩
    | smul t y _ hy =>
      obtain ⟨r, m, e⟩ := hy
      exact ⟨t • r, Submodule.smul_mem _ _ m, by rw [mvpoly_poly_exists_lem_78 t, e, smul_mul_assoc]⟩
  obtain ⟨d, -, hd⟩ := (insert 0 (s.biUnion fun y => (a y).support)).exists_max_image
    (fun d => V.valuation (f (ι (monomial d 1) / ι (c • q.1)))) (Finset.insert_nonempty ..)
  refine ⟨f (ι (monomial d 1) / ι (c • q.1)), fun y hy m => ?_⟩
  obtain ⟨r, hr, e⟩ := key y hy
  have ci : MatrixLinearNs356 V r := mvpoly_poly_iff_lem_36.mp (e ▸ mul_mem m (mvpoly_poly_iff_lem_36.mpr hc.1))
  rw [eq_div_of_mul_eq (by simpa using hc.matrix_linear_ne_zero_of_matrix_lem_2) e.symm, r.as_sum, map_sum, Finset.sum_div, map_sum]
  refine V.valuation.map_sum_le fun x hx => ?_
  rw [← mul_one (r.coeff x), ← smul_eq_mul, ← smul_monomial, mvpoly_poly_exists_lem_78 (r.coeff x), smul_div_assoc, map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (ci x))).trans (hd x (Finset.mem_insert_of_mem (hr hx)))

end PureShimura.TensorLiouvilleNs16.T
