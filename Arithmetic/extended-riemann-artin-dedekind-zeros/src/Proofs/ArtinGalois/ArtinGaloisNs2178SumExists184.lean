module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs446CardSumNe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2178
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_exists_lem_184 {κ : Type} [Fintype κ] (A : κ → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem artin_galois_eq_lem_6138 {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : convexMeasureDef_696 D n) (j : D) : b.repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 b x) j = ((x j).val : ℤ) := by
  unfold AnalyticZeroFree.Field.core_arithmetic_iff_lem_206
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem zmod_eq_lem_760 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370]
  rw [artin_galois_eq_lem_6138]

private theorem core_arithmetic_le_lem_4212 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 1) {m r a b : ℕ} (ha : E.SchemesCurvesNs40 m r a) (hb : E.SchemesCurvesNs40 m r b)
    (ha0 : 0 < a) (polynomial_rings_eq_lem_496 : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, hlo, -⟩, -⟩ := E.exp_eventually_lem_18
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have h_le_hyp_2972 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_mem_hyp_3552 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have h_le_hyp_3136 : 0 < E.sc.lo := by nlinarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := h_mem_hyp_2884
  have h_step_hyp_29356 := E.core_arithmetic_le_lem_6742
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold SchemesCurvesNs564.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have h_le_hyp_10282 : E.Z ≤ E.sc.T := by simpa using hZT
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    unfold SchemesCurvesNs564.Υ
    push_cast
    exact this
  have h_lt_hyp_598 : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) h_le_hyp_814
  have hq : ∀ c : ℕ, E.SchemesCurvesNs40 m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have h_le_hyp_10988 : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ h_le_hyp_10988 (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast polynomial_rings_eq_lem_496
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb polynomial_rings_eq_lem_496]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h_lt_hyp_74 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) h_mem_hyp_3552 4
    have h_step_hyp_38728 : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ h_ne_zero_hyp_1696.le
      rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at this
    have h_le_hyp_118 : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have val_fld_1524 : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right h_le_hyp_118 (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have h_le_hyp_13660 : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have h_le_hyp_8702 : 0 < E.sc.τ := by
      have := E.sc.core_arithmetic_lt_lem_244; exact this
    have linear_recurrence_eq_lem_486 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left h_lt_hyp_74 h_le_hyp_8702.le
    have linear_recurrence_eq_lem_500 : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have linear_recurrence_eq_lem_320 : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) h_le_hyp_13660
      have core_arithmetic_eq_lem_23628 := mul_le_mul h_step_hyp_38728 h5 (by positivity) (by positivity)
      simpa using core_arithmetic_eq_lem_23628
    linarith [hd, h_le_hyp_10282, val_fld_1524]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem artin_galois_ne_lem_118 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)), (∀ z, E.SchemesCurvesNs40 m r (q z)) →
      (∀ z, E.SchemesCurvesNs40 m r (q' z)) → E.IsArtinGaloisPropPred54 X →
      ∃ X' : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q' z), E.IsArtinGaloisPropPred54 X' ∧
        ∀ z, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X z) o ≠ E.tensor_liouville_le_lem_2 r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => CombinatoricsGraphNs446.convex_measure_eq_lem_4896 (q z) (q' z) (E.P ^ r)
  obtain ⟨W, h_le_hyp_8298, h_integrable_hyp_114⟩ := sum_eq_zero_of_submodule_card_lem ((z : ι) → convexMeasureDef_696 E.w.D (q' z)) hX.1
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W fun o z => X z o) := convex_measure_iff_lem_102.2 ⟨h_le_hyp_8298, hX, h_integrable_hyp_114⟩
  let G : ((z : ι) → convexMeasureDef_696 E.w.D (q' z)) × ((z : ι) → convexMeasureDef_696 E.w.D (q z)) ≃
      ((z : ι) → convexMeasureDef_696 E.w.D (q' z)) × ((z : ι) → convexMeasureDef_696 E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 G
  let X' : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → convexMeasureDef_696 E.w.D (q' z)) × ((z : ι) → convexMeasureDef_696 E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 H
  have h2 := ((convex_measure_iff_lem_316 (E := fun z o => H (mvpoly_poly_eq_lem_28 W (fun o z => X z o) o) z)).1 h1).1 z
  have h_step_hyp_46074 : ∀ j, MatrixLinearNs1134 (fun o => (X z o j, W o z j)) := fun j =>
    ((convex_measure_iff_lem_316 (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.tensor_liouville_le_lem_2 r (X z) o ≠ E.tensor_liouville_le_lem_2 r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [zmod_eq_lem_760, zmod_eq_lem_760, hc j]
  have hj : ∀ j, card_abs_prod_le_lem (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : card_abs_prod_le_lem (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        ComplexAnalyticNs196.card_abs_prod_le_lem (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_1192 (h_step_hyp_46074 j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right polynomial_rings_eq_lem_1442]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := core_arithmetic_le_lem_4212 E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X z) o ≠ E.tensor_liouville_le_lem_2 r (X' z) o)
      ≤ card_abs_prod_le_lem (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, card_abs_prod_le_lem (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        sum_exists_lem_184 _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2178

end
