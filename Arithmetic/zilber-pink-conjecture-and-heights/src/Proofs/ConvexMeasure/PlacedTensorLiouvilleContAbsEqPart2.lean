module
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs964Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville
open CoreArithmeticNs3666

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem cont_abs_eq_zero_lem : Continuous v.nu_2 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.abs_eq_zero_lem_218 y y').1.trans (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y')).continuous

theorem abs_le_lem_1416 (y y' : FilteredRingGrading 𝔏) {n} (hn : v.convex_measure_eq_lem_7024 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n Chain2.o := by
  have key := (v.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn v.convex_measure_eq_zero_lem_570
  simp only [v.convex_measure_eq_zero_lem_268, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y') dist_nonneg)

theorem cont_eq_lem_162 {n} (hn : v.convex_measure_eq_lem_7024 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n Chain2.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.abs_le_lem_1416 y y' hn).continuous
end Place

namespace Heights.ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {u : ℕ → ℕ} (P : S.d.ConvexMeasureNs446 R.U u S.lam)

abbrev PrimeAbsPrimeStruct : Type := {n ∈ P.v.B | P.v.convex_measure_eq_lem_7024 n = 0}

theorem abs_eq_zero_lem_238 (g : ProjectiveVarieties) (n : PrimeAbsPrimeStruct P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.convex_measure_eq_lem_7024 n = 0} :=
  ⟨P.core_arithmetic_mem_lem_602 g _ n.2.1, (P.prop_fld_38 g _).trans n.2.2⟩

instance : MulAction ProjectiveVarieties (PrimeAbsPrimeStruct P) where
  smul g n := ⟨P.mv g n.1, abs_eq_zero_lem_238 P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarieties (PrimeAbsPrimeStruct P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def convexMeasureDef_376 (ι : S.X → FilteredRingGrading P.𝔏) : S.ConvexMeasureNs1254 :=
  haveI := P.v.abs_eq_zero_lem_220.convex_measure_mem_lem_2
  { B := PrimeAbsPrimeStruct P
    ν := fun x => ⟨P.v.nu_2 (ι x), P.v.convex_measure_eq_zero_lem_1016 _, (P.v.abs_eq_zero_lem_218 (ι x) (ι x)).2.1⟩
    convexMeasureDef_398 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → FilteredRingGrading P.𝔏} (h : ConvexMeasureNs964 ι) (matrix_linear_eq_lem_3254 : ∀ x, (ι x).matrix_linear_eq_lem_3254 = ι x)
  (val : ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → ι x = P.cls y)

include h matrix_linear_eq_lem_3254 val in
theorem cont_eq_lem_194 : (convexMeasureDef_376 P ι).CoreArithmeticNs134 := by
  have h_step_hyp_19102 : Continuous ι := (Isometry.of_dist_eq h.convex_measure_eq_zero_lem_24).continuous
  have card_eq_lem_318 {x : S.X} {c y} (g : ProjectiveVarieties) (hy : S.CoreArithmeticNs42 y x.1) (sl : S.A.TensorLiouvilleNs118 S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g i) (y i) :=
    val (g • x) c _ (CoreArithmeticNs42.matrix_linear_eq_lem_120 hy g).1 (ConvexMeasureNs536.convex_measure_eq_lem_3458 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine convex_measure_eq_of_cont_lem_18 (f := fun x => P.v.nu_2 (ι (g • x))) (g := fun x => P.mv g (P.v.nu_2 (ι x)))
      (P.v.cont_abs_eq_zero_lem.comp (h_step_hyp_19102.comp (convex_measure_eq_lem_2386 g).continuous))
      ((P.mv g).continuous.comp (P.v.cont_abs_eq_zero_lem.comp h_step_hyp_19102)) (fun x c y hy sl => ?_) x
    simp only [card_eq_lem_318 g hy sl, val x c y hy sl, P.artin_galois_eq_lem_2948 c y g sl]
  · show dist (P.v.nu_2 (ι x)) (P.v.nu_2 (ι y)) ≤ dist x y
    exact (P.v.abs_eq_zero_lem_218 _ _).1.trans_eq (by rw [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, h.convex_measure_eq_zero_lem_24])
  · show dist (P.v.nu_2 (ι x)) (P.v.nu_2 (ι 0)) = norm_integral_eq_of_measurable_lem x
    rw [h.mvpoly_poly_eq_lem_20, P.v.convex_measure_mem_lem_26, P.v.abs_eq_zero_lem_38, matrix_linear_eq_lem_3254, h.norm_integral_eq_of_measurable_lem]
  · have key := P.v.abs_le_lem_368 (ι x) p.1 q.1 t ht
    rwa [← P.v.abs_eq_zero_lem_220.convex_measure_prop_lem_474 p q ht] at key
  · show P.v.b (ι x) (P.v.nu_2 (ι 0)) = 0
    rw [h.mvpoly_poly_eq_lem_20, P.v.convex_measure_mem_lem_26, P.v.convex_measure_eq_zero_lem_268]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.convex_measure_eq_lem_1024 t 0, FilteredRingGrading.convex_measure_eq_lem_2798]
  · refine convex_measure_eq_of_cont_lem_18 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.cont_eq_lem_162 ((P.prop_fld_38 g _).trans p.2.2)).comp (h_step_hyp_19102.comp (convex_measure_eq_lem_2386 g).continuous))
      ((P.v.cont_eq_lem_162 p.2.2).comp h_step_hyp_19102) (fun x c y hy sl => ?_) x
    simp only [card_eq_lem_318 g hy sl, val x c y hy sl, P.core_arithmetic_eq_lem_3396 c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.abs_eq_zero_lem_218 (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, h.convex_measure_eq_zero_lem_24] at key
  · have key := (P.v.convex_measure_eq_zero_lem_526 (ι x) (ι z)).1
    rwa [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, h.tensorLiouvilleDef_126] at key
  · have key := (P.v.convex_measure_eq_zero_lem_526 (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.nu_2 (ι x)) ^ 2 ≤ dist p.1 (P.v.nu_2 (ι 0)) ^ 2 + norm_integral_eq_of_measurable_lem x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [matrix_linear_eq_lem_3254] at key
    rwa [h.mvpoly_poly_eq_lem_20, P.v.convex_measure_mem_lem_26, ← h.norm_integral_eq_of_measurable_lem]

private theorem CoreArithmeticNs42.convex_measure_eventually_lem_172 {x : S.convexMeasureDef_686} {y : ℕ → S.A.M.F} (hy : S.CoreArithmeticNs42 y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.CoreArithmeticNs42 w x ∧ (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.TensorLiouvilleNs118 S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, matrix_linear_eq_lem_2540, primeSpectrumIdealPrimeSpectrumDef_10⟩ := hy.convex_measure_eventually_lem (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, matrix_linear_eq_lem_2540, primeSpectrumIdealPrimeSpectrumDef_10.and eq⟩

include h val in
theorem convex_measure_eq_lem_3420 : TendstoLogAbsStruct u (convexMeasureDef_376 P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, matrix_linear_eq_lem_2540, primeSpectrumIdealPrimeSpectrumDef_10⟩ := hy.convex_measure_eventually_lem_172 (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', h_le_hyp_3968, h_step_hyp_1056⟩ := hy'.convex_measure_eventually_lem_172 (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have measurableDef_2 : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.prop_fld_834 ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(matrix_linear_eq_lem_2540 J).1, (h_le_hyp_3968 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (measurableDef_2.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw matrix_linear_eq_lem_2540, ← val z _ w' hw' h_le_hyp_3968, ← h.smul] at lim
    refine lim.congr' ((primeSpectrumIdealPrimeSpectrumDef_10.and (h_step_hyp_1056.and measurableDef_2)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, matrix_linear_eq_lem_2540, primeSpectrumIdealPrimeSpectrumDef_10⟩ := hy.convex_measure_eventually_lem (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, h_le_hyp_3968, h_step_hyp_1056⟩ := hy'.convex_measure_eventually_lem (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.prop_fld_1602 c w w' e matrix_linear_eq_lem_2540 h_le_hyp_3968
      ((ev.and (primeSpectrumIdealPrimeSpectrumDef_10.and h_step_hyp_1056)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw matrix_linear_eq_lem_2540, ← val z c w' hw' h_le_hyp_3968, ← h.box] at key
end Heights.ConvexMeasureNs30

end PlacedTensorLiouville
