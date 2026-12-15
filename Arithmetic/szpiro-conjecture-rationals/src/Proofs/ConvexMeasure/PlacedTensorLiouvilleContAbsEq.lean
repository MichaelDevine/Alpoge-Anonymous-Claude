module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs964

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville
open CoreArithmeticNs3666

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem cont_abs_eq_zero_lem : Continuous v.nu_2 :=
  (LipschitzWith.mk_one fun y y' => (v.abs_eq_zero_lem_218 y y').1.trans (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y')).continuous

theorem abs_le_lem_1416 (y y' : FilteredRingGrading 𝔏) {n} (hn : v.convex_measure_eq_lem_7024 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n Chain2.o := by
  have h := (v.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn v.convex_measure_eq_zero_lem_570
  rw [v.convex_measure_eq_zero_lem_268, v.convex_measure_eq_zero_lem_268, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y') dist_nonneg)

theorem cont_eq_lem_162 {n} (hn : v.convex_measure_eq_lem_7024 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n Chain2.o) fun y y' =>
    (v.abs_le_lem_1416 y y' hn).trans_eq (mul_comm _ _)).continuous
end Place

namespace Heights.ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {u : ℕ → ℕ} (P : S.d.ConvexMeasureNs446 R.U u S.lam)

abbrev PrimeAbsPrimeStruct : Type := {n ∈ P.v.B | P.v.convex_measure_eq_lem_7024 n = 0}

theorem abs_eq_zero_lem_238 (g : ProjectiveVarieties) (n : PrimeAbsPrimeStruct P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.convex_measure_eq_lem_7024 n = 0} :=
  ⟨P.core_arithmetic_mem_lem_602 g _ n.2.1, (P.prop_fld_38 g _).trans n.2.2⟩

instance : MulAction ProjectiveVarieties (PrimeAbsPrimeStruct P) where
  smul g n := ⟨P.mv g n.1, abs_eq_zero_lem_238 P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarieties (PrimeAbsPrimeStruct P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def convexMeasureDef_376 (ι : S.X → FilteredRingGrading P.𝔏) : S.ConvexMeasureNs1254 :=
  haveI := P.v.abs_eq_zero_lem_220.convex_measure_mem_lem_2
  { B := PrimeAbsPrimeStruct P
    ν := fun x => ⟨P.v.nu_2 (ι x), P.v.convex_measure_eq_zero_lem_1016 _, (P.v.abs_eq_zero_lem_218 (ι x) (ι x)).2.1⟩
    convexMeasureDef_398 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → FilteredRingGrading P.𝔏} (h : ConvexMeasureNs964 ι) (matrix_linear_eq_lem_3254 : ∀ x, (ι x).matrix_linear_eq_lem_3254 = ι x)
  (val : ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → ι x = P.cls y)

include h matrix_linear_eq_lem_3254 val in
theorem cont_eq_lem_194 : (convexMeasureDef_376 P ι).CoreArithmeticNs134 := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.convex_measure_eq_zero_lem_24).continuous
  have base : ((convexMeasureDef_376 P ι).ν 0).1 = Chain2.o := by
    change P.v.nu_2 (ι 0) = Chain2.o
    rw [h.mvpoly_poly_eq_lem_20, P.v.convex_measure_mem_lem_26]
  have h_step_hyp_12370 : ∀ (g : ProjectiveVarieties) (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.matrix_linear_eq_lem_120 g).1 (ConvexMeasureNs536.convex_measure_eq_lem_3458 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine convex_measure_eq_of_cont_lem_18 (f := fun x => P.v.nu_2 (ι (g • x))) (g := fun x => P.mv g (P.v.nu_2 (ι x)))
      (P.v.cont_abs_eq_zero_lem.comp (cont.comp (convex_measure_eq_lem_2386 g).continuous))
      ((P.mv g).continuous.comp (P.v.cont_abs_eq_zero_lem.comp cont)) (fun x c y hy sl => ?_) x
    rw [h_step_hyp_12370 g x c y hy sl, val x c y hy sl, P.artin_galois_eq_lem_2948 c y g sl]
  · exact (P.v.abs_eq_zero_lem_218 (ι x) (ι y)).1.trans_eq (by rw [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, h.convex_measure_eq_zero_lem_24])
  · change dist (P.v.nu_2 (ι x)) ((convexMeasureDef_376 P ι).ν 0).1 = _
    rw [base, P.v.abs_eq_zero_lem_38, matrix_linear_eq_lem_3254, h.norm_integral_eq_of_measurable_lem]
  · have := P.v.abs_le_lem_368 (ι x) p.1 q.1 t ht
    rwa [← P.v.abs_eq_zero_lem_220.convex_measure_prop_lem_474 p q ht] at this
  · change P.v.b (ι x) ((convexMeasureDef_376 P ι).ν 0).1 = 0
    rw [base, P.v.convex_measure_eq_zero_lem_268]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.convex_measure_eq_lem_1024 t 0, FilteredRingGrading.convex_measure_eq_lem_2798]
  · refine convex_measure_eq_of_cont_lem_18 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.cont_eq_lem_162 (g • p).2.2).comp (cont.comp (convex_measure_eq_lem_2386 g).continuous))
      ((P.v.cont_eq_lem_162 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [h_step_hyp_12370 g x c y hy sl, val x c y hy sl, P.core_arithmetic_eq_lem_3396 c y g _ sl]
  · have := (P.v.abs_eq_zero_lem_218 (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, h.convex_measure_eq_zero_lem_24] at this
    exact (le_abs_self _).trans this
  · have := (P.v.convex_measure_eq_zero_lem_526 (ι x) (ι z)).1
    rwa [matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, h.tensorLiouvilleDef_126] at this
  · have := (P.v.convex_measure_eq_zero_lem_526 (ι x) (ι x)).2 p.1 p.2.2
    rwa [matrix_linear_eq_lem_3254, h.norm_integral_eq_of_measurable_lem, ← base] at this

include h val in
theorem convex_measure_eq_lem_3420 : TendstoLogAbsStruct u (convexMeasureDef_376 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, convexMeasureDef_462, sl, e⟩ := hy.convex_measure_eventually_lem (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', IsCombinatoricsGraphLtPred34, sl', e'⟩ := hy'.convex_measure_eventually_lem (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.prop_fld_834 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, convexMeasureDef_462 i, IsCombinatoricsGraphLtPred34 i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.nu_2 (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.convex_measure_eventually_lem (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.convex_measure_eventually_lem (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.prop_fld_1602 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Heights.ConvexMeasureNs30

end PlacedTensorLiouville
