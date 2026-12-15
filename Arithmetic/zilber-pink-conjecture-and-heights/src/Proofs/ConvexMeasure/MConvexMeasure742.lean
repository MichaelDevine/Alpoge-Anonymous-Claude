import Proofs.CoreArithmetic.MArtinGaloisNs2632
import Proofs.MatrixLinear.MSumLe8
import Proofs.ConvexMeasure.MRep
import Proofs.ConvexMeasure.CoreArithmeticNs3740DetAbsMem
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720 MeasureTheory
open W (CoreArithmeticNs4008 artin_galois_iff_lem_86 ConvexMeasureGenNs)
variable {D : PolynomialRingsNs280} {r : ℕ} [hr : Fact r.Prime] [gp : Fact IsPolynomialRingsIffPred] {y : IsPolynomialRingsEqPred490 D.n ℝ}

variable (D) in
def convexMeasureDef_742 (M : ℕ) : Subgroup (ClosedStruct6 D) where
  carrier := {g | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, g.1 = artinGaloisDef_1108 ℝ γ}
  one_mem' := ⟨1, one_mem _, matrix_eq_lem_1670.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (matrix_eq_lem_940 γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (matrix_linear_eq_lem_8980 γ).1)⟩
variable (D r) in
def convexMeasureDef_728 : Subgroup (ClosedStruct6 D) where
  carrier := {g | ∃ α ∈ CoreArithmeticNs1252 D r 3, g.1 = submoduleMatrixMatrixDef_2 α}
  one_mem' := ⟨_, matrix_linear_mem_lem_1630 hr.1.pos (one_mem _), ((MatrixLinearNs1604.matrix_eventually_lem_2 1).trans matrix_eq_lem_1670).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, matrix_linear_eq_lem_7206 a b, (congrArg₂ (· * ·) e f).trans (matrix_eq_lem_2850 α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (core_arithmetic_ne_zero_lem_188 a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← matrix_eq_lem_2850, h.2, matrix_eq_lem_870])⟩
theorem polynomial_rings_eq_lem_90 (g : ClosedStruct6 D) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem core_arithmetic_eq_lem_16088 (g : ClosedStruct6 D) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D (g.1 *ᵥ y) (g.1 *ᵥ v) = euclid_norm_eq_lem_8 D y v := by
  rw [euclid_norm_eq_lem_8, MatrixLinearNs1216.PolynomialRingsNs1260.submodule_eq_of_matrix_lem_4 (polynomial_rings_eq_lem_90 g).1, (MatrixLinearNs1216.PolynomialRingsNs1260.convex_measure_mem_lem_4 (polynomial_rings_eq_lem_90 g).1 v).1, euclid_norm_eq_lem_8]
theorem core_arithmetic_mem_lem_396 (g : ClosedStruct6 D) (y x : IsPolynomialRingsEqPred490 D.n ℝ) : derivDef_10 D (g.1 *ᵥ y) (g.1 *ᵥ x) = derivDef_10 D y x := by rw [derivDef_10, ← mulVec_sub, core_arithmetic_eq_lem_16088, derivDef_10]
theorem convex_measure_iff_lem_84 (hu : ∀ α ∈ CoreArithmeticNs1252 D r 3, artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D) : ∃ a : convexMeasureDef_728 D r →* CoreArithmeticNs1920 D.n ℚ, (∀ δ, submoduleMatrixMatrixDef_2 (a δ) = δ.1.1) ∧
    (∀ α, α ∈ CoreArithmeticNs1252 D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ convexMeasureDef_742 D M ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ = a δ := by
  have i : Function.Injective (submoduleMatrixMatrixDef_2 : CoreArithmeticNs1920 D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : convexMeasureDef_728 D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans matrix_eq_lem_870.symm)⟩, fun δ δ' => i (by rw [matrix_eq_lem_2850, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((MatrixLinearNs1604.matrix_eventually_lem_2 γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg submoduleMatrixMatrixDef_2 e).symm.trans (MatrixLinearNs1604.matrix_eventually_lem_2 γ))⟩⟩
theorem matrix_le_lem_144 {M : ℕ} (h : 3 ∣ M) : convexMeasureDef_742 D M ≤ convexMeasureDef_728 D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, matrix_linear_mem_lem_1630 hr.1.pos (core_arithmetic_le_lem_6248 h a), e.trans (MatrixLinearNs1604.matrix_eventually_lem_2 γ).symm⟩
theorem convex_measure_mem_lem_198 (hu : ∀ α ∈ CoreArithmeticNs1252 D r 3, artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D) {γ} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : artinGaloisDef_1108 ℝ γ ∈ CoreArithmeticNs4008 D :=
  MatrixLinearNs1604.matrix_eventually_lem_2 (K := ℝ) γ ▸ hu _ (matrix_linear_mem_lem_1630 hr.1.pos m)
theorem convex_measure_exists_lem_496 (matrix_linear_le_lem_238 : 3 < r) (hu : ∀ α ∈ CoreArithmeticNs1252 D r 3, artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D) (j : ℕ) : (convexMeasureDef_742 D (3 * r ^ j)).relIndex (convexMeasureDef_742 D 3) ≠ 0 ∧
    ∀ α ∈ convexMeasureDef_728 D r, ∃ i, ∀ γ ∈ convexMeasureDef_742 D (3 * r ^ i), α⁻¹ * γ * α ∈ convexMeasureDef_742 D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.core_arithmetic_eq_of_matrix_lem_476 3 →* ClosedStruct6 D := ⟨⟨fun γ => ⟨_, convex_measure_mem_lem_198 hu γ.2⟩, Subtype.ext matrix_eq_lem_1670⟩, fun _ _ => Subtype.ext (matrix_eq_lem_940 _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show convexMeasureDef_742 D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (IsAbsPropPred2 (ZMod (3 * r ^ j))).toMonoidHom).comp (D.core_arithmetic_eq_of_matrix_lem_476 3).subtype).ker)
      (K := (convexMeasureDef_742 D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((card_abs_eq_lem_4 D _).1 _).2 ⟨(((card_abs_eq_lem_4 D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (IsAbsPropPred2 (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := convex_measure_iff_lem_84 hu
  obtain ⟨δ, rfl⟩ : ∃ δ : convexMeasureDef_728 D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (matrixLinearDef_60 (l := r) (‖coeff_deg_sum_mem_lem ℚ_[r] (a δ⁻¹)‖ * ‖coeff_deg_sum_mem_lem ℚ_[r] (a δ)‖) (pow_pos (abelianHeightsDef_526 (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : convexMeasureDef_728 D r, ε.1 = γ := ⟨⟨γ, matrix_le_lem_144 (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (core_arithmetic_exists_of_norm_lem matrix_linear_le_lem_238 ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖coeff_deg_sum_mem_lem ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : coeff_deg_sum_mem_lem ℚ_[r] (a δ⁻¹) * coeff_deg_sum_mem_lem ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖coeff_deg_sum_mem_lem ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ norm_le_lem_978 b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize coeff_deg_sum_mem_lem ℚ_[r] (a δ⁻¹) = X, coeff_deg_sum_mem_lem ℚ_[r] (a ε) = Y, coeff_deg_sum_mem_lem ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (ClosedStruct6 D) :=
  have : SecondCountableTopology (CoreArithmeticNs1920 D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (ClosedStruct6 D)] [BorelSpace (ClosedStruct6 D)] (ν : Measure (ClosedStruct6 D)) [ν.IsHaarMeasure]
omit hr in
theorem card_le_lem_4 {N} (h : MatrixLinearNs1586 (D.exp_norm_exists_lem_6 y) N) {B U : Set (ClosedStruct6 D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, CoreArithmeticNs112 (D.exp_norm_exists_lem_6 y) R g.1 ∧ CoreArithmeticNs112 (D.exp_norm_exists_lem_6 y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem abs_exists_of_ncard_lem (hu : ∀ α ∈ CoreArithmeticNs1252 D r 3, artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D) (hy : y ∈ D.X) [DiscreteTopology (convexMeasureDef_742 D 3)] {c V : ℕ} {p : ℕ → IsPolynomialRingsEqPred490 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ i, 0 < m i ∧ ConvexMeasureGenNs D 1 (arithmeticAction γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, ConvexMeasureGenNs D 1 y (p i) → m i ≤ {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ConvexMeasureGenNs D c (arithmeticAction γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (convexMeasureDef_742 D 3) F ν ∧ ν F ≤ ν {g | derivDef_10 D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : ClosedStruct6 D => derivDef_10 D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ CoreArithmeticNs4008 D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (convex_measure_eq_lem_2128 _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | ConvexMeasureGenNs D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ derivDef_10 D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((polynomial_rings_eq_lem_90 g).2 y hy)
    exact ⟨⟨_, convex_measure_mem_lem_198 hu a⟩, ⟨γ, a, rfl⟩, i, b, show ConvexMeasureGenNs D 1 ((artinGaloisDef_1108 ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, convex_measure_mem_lem_198 hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show derivDef_10 D (p i) ((artinGaloisDef_1108 ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | derivDef_10 D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : ClosedStruct6 D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : derivDef_10 D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, core_arithmetic_mem_lem_396] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end PureShimura.CoreArithmeticNs3740.M
