module

public import Proofs.ConvexMeasure.MatrixLinearNs370CentralConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_of_inj_lem_24 (j : N.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose s hs using h
  refine ⟨{ app := fun ι _ =>
              { toFun := s ι, map_sup' := fun A B => hj ι ?_, map_inf' := fun A B => hj ι ?_
                map_top' := hj ι ?_, map_bot' := hj ι ?_ }
            core_arithmetic_eq_lem_4674 := fun t A => hj _ ?_, matrix_fld_26 := fun t B => hj _ ?_ }, hs⟩
  iterate 4 simp only [hs, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]
  · exact (hs _ _).trans (by rw [φ.core_arithmetic_eq_lem_4674, j.core_arithmetic_eq_lem_4674]; exact congrArg _ (hs _ A).symm)
  · exact (hs _ _).trans (by rw [φ.matrix_fld_26, j.matrix_fld_26]; exact congrArg _ (hs _ B).symm)

theorem convex_measure_exists_lem_530 (a : ConvexMeasureNs1594 G M) (𝒰 : Set (M.Sub Unit))
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : ConvexMeasureNs1594 G (M.gen 𝒰)) (j : ConvexMeasureNs142 a₀ a), j.hom = M.convexMeasureDef_748 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.convexMeasureDef_748 𝒰).app ι) :=
    fun ι _ => ConvexMeasureNs826.inj_eq_lem_120 _ (ConvexMeasureNs826.convex_measure_iff_lem_228 M 𝒰)
  choose ψ e using fun g => convex_measure_eq_of_inj_lem_24 (M.convexMeasureDef_748 𝒰) inj ((a.hom g).comp (M.convexMeasureDef_748 𝒰))
    fun ι _ A => (ConvexMeasureNs826.convex_measure_iff_lem_78 M 𝒰).2
      (ConvexMeasureNs826.matrix_linear_mem_lem_574 (a.matrixLinearDef_900 g ι) (h g) ((ConvexMeasureNs826.convex_measure_iff_lem_78 M 𝒰).1 ⟨A, rfl⟩))
  simp only [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36] at e
  refine ⟨{ hom := ψ, one := fun ι _ A => inj ι ((e 1 ι A).trans (a.one ι _))
            mul := fun g g' ι _ A => inj ι (by rw [e, a.mul, ← e g', ← e g])
            matrixLinearDef_900 := fun g ι _ S => by have := a.matrixLinearDef_900 g ι ((M.convexMeasureDef_748 𝒰).app ι S); rwa [← e] at this },
    ⟨M.convexMeasureDef_748 𝒰, fun ι _ S => ConvexMeasureNs826.convex_measure_iff_lem_228 M 𝒰 S, fun g ι _ S => e g ι S⟩, rfl⟩

end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
  {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34

theorem ConvexMeasureNs34.convex_measure_prop_lem_20 (j : ConvexMeasureNs142 b a) (X : ConvexMeasureNs34 a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.convexMeasureDef_370)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → X.H φ ∈ Set.range j.convexMeasureDef_370) : ∃ Y : ConvexMeasureNs34 b, Eqv (Y.convexMeasureDef_358 j) X := by
  have inj : Function.Injective j.convexMeasureDef_370 := (convex_measure_eq_lem_5174 j.hom (j.matrixLinearDef_900 Unit)).injective
  have box : ∀ x y, j.convexMeasureDef_370 (x ⊞₂ y) = j.convexMeasureDef_370 x ⊞₂ j.convexMeasureDef_370 y := convex_measure_eq_lem_1150 j.hom (j.matrixLinearDef_900 Unit)
  have h_step_hyp_24412 : ∀ x y, tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) (j.convexMeasureDef_370 y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 j.hom (j.matrixLinearDef_900 Unit)
  have matrix_linear_eq_lem_3368 : ∀ {x y}, FilteredRingGrading.ConvexMeasureShiftNs (j.convexMeasureDef_370 x) (j.convexMeasureDef_370 y) ↔ FilteredRingGrading.ConvexMeasureShiftNs x y := convex_measure_eq_lem_2072 j.hom (j.matrixLinearDef_900 Unit)
  have : Nonempty N.F := ⟨0⟩
  let F v := Function.invFun j.convexMeasureDef_370 (X.F v)
  let H φ := Function.invFun j.convexMeasureDef_370 (X.H φ)
  have h_lt_hyp_1158 : ∀ v ≠ 0, j.convexMeasureDef_370 (F v) = X.F v := fun v core_arithmetic_eq_lem_15176 => Function.invFun_eq (hF v core_arithmetic_eq_lem_15176)
  have polynomialRingsDef_150 : ∀ φ, MatrixLinearNs2146 p φ → j.convexMeasureDef_370 (H φ) = X.H φ := fun φ hφ => Function.invFun_eq (hH φ hφ)
  have linear_recurrence_eq_lem_96 := h_lt_hyp_1158 _ (matrix_linear_ne_zero_lem 0)
  have f1 := h_lt_hyp_1158 _ (matrix_linear_ne_zero_lem 1)
  have h0 := polynomialRingsDef_150 _ (convex_measure_eq_lem_5268 0)
  have h1 := polynomialRingsDef_150 _ (convex_measure_eq_lem_5268 1)
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
  have fin : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := ⟨fun h => by simpa using congrArg (· (e p 0)) h,
    (eventually_ge_atTop 2).mono fun n hn => by simp [show 0 ≠ n by omega, show 1 ≠ n by omega]⟩
  refine ⟨{ F := F, H := H, prop_fld_178 := fun g d hd => inj ?_, prop_fld_2368 := fun g φ hφ => inj ?_
            convex_measure_eq_lem_2454 := fun c d hc => congrArg (Function.invFun j.convexMeasureDef_370) (X.convex_measure_eq_lem_2454 c d hc)
            convex_measure_ne_zero_lem_106 := fun c φ hc => congrArg (Function.invFun j.convexMeasureDef_370) (X.convex_measure_ne_zero_lem_106 c φ hc)
            mean := ?_, matrix_linear_eq_lem_3368 := matrix_linear_eq_lem_3368.1 (by rw [linear_recurrence_eq_lem_96, h0]; exact X.matrix_linear_eq_lem_3368)
            prop_fld_870 := ?_, prop_fld_1788 := ?_, prop_fld_784 := ?_, convex_measure_eq_of_lin_indep_zmod_lem_2 := inj ?_, prop_fld_2308 := inj ?_ }, linear_recurrence_eq_lem_96, h0⟩
  · rw [j.convex_measure_eq_lem_6662, h_lt_hyp_1158 d hd, X.prop_fld_178 g d hd, h_lt_hyp_1158 _ ((LinearEquiv.map_ne_zero_iff _).2 hd)]
  · rw [j.convex_measure_eq_lem_6662, polynomialRingsDef_150 φ hφ, X.prop_fld_2368 g φ hφ]
    exact (polynomialRingsDef_150 _ (hφ.IsAbsZmodEqPred2 g)).symm
  · have := X.mean
    rw [← linear_recurrence_eq_lem_96] at this
    exact (convex_measure_iff_lem_26 j.hom (j.matrixLinearDef_900 Unit) _).symm.trans this
  · rw [← h_step_hyp_24412, linear_recurrence_eq_lem_96, f1]; exact X.prop_fld_870
  · rw [← h_step_hyp_24412, linear_recurrence_eq_lem_96, h1]; exact X.prop_fld_1788
  · rw [← h_step_hyp_24412, h0, h1]; exact X.prop_fld_784
  · rw [box, box, h_lt_hyp_1158 _ ne, linear_recurrence_eq_lem_96, f1]; exact X.convex_measure_eq_of_lin_indep_zmod_lem_2
  · rw [box, box, polynomialRingsDef_150 _ fin, h0, h1]; exact X.prop_fld_2308

variable {ι : Type}
def IsAbsExistsPred4 (𝒢 : ι → ConvexMeasureNs34 a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, MatrixLinearNs2146 p φ ∧ S = ((𝒢 i).H φ).step t}

theorem abs_exists_lem_300 (𝒢 : ι → ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) :
    ∀ U ∈ IsAbsExistsPred4 𝒢, (a.hom g).app Unit U ∈ IsAbsExistsPred4 𝒢 := by
  rintro _ ⟨i, t, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, (LinearEquiv.map_ne_zero_iff _).2 core_arithmetic_eq_lem_15176,
      congrArg (fun x : M.F => x.step t) ((𝒢 i).prop_fld_178 g v core_arithmetic_eq_lem_15176)⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.IsAbsZmodEqPred2 g, congrArg (fun x : M.F => x.step t) ((𝒢 i).prop_fld_2368 g φ hφ)⟩⟩

theorem abs_exists_lem_152 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (𝒢 : ι → ConvexMeasureNs34 O.a) :
    ∃ (h_step_hyp_54108 : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (j : ConvexMeasureNs142 h_step_hyp_54108.a O.a) (h_step_hyp_54960 : ι → ConvexMeasureNs34 h_step_hyp_54108.a),
      (∀ i, Eqv ((h_step_hyp_54960 i).convexMeasureDef_358 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.ConvexMeasureGenNs (IsAbsExistsPred4 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_step_hyp_54108.M.ConvexMeasureGenNs {S | j.hom.app Unit S ∈ IsAbsExistsPred4 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := convex_measure_exists_lem_530 O.a (IsAbsExistsPred4 𝒢) (abs_exists_lem_300 𝒢)
  have range : Set.range (j.hom.app Unit) = O.M.ConvexMeasureGenNs (IsAbsExistsPred4 𝒢) Unit := by
    rw [hj]; exact ConvexMeasureNs826.convex_measure_exists_lem_136
  have lift : ∀ x : O.M.F, (∀ t, x.step t ∈ IsAbsExistsPred4 𝒢) → x ∈ Set.range j.convexMeasureDef_370 := fun x hx =>
    ConvexMeasureNs826.convex_measure_eq_lem_1350 j.hom (j.matrixLinearDef_900 Unit) fun t => range ▸ ConvexMeasureNs826.matrix_linear_exists_lem_1358 (.gen (hx t))
  choose h_step_hyp_54960 h_step_hyp_1746 using fun i => ConvexMeasureNs34.convex_measure_prop_lem_20 j (𝒢 i)
    (fun v core_arithmetic_eq_lem_15176 => lift _ fun t => ⟨i, t, .inl ⟨v, core_arithmetic_eq_lem_15176, rfl⟩⟩)
    fun φ hφ => lift _ fun t => ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨O.M.gen (IsAbsExistsPred4 𝒢), a₀, (convex_measure_eq_lem_6134 j.core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184).symm.trans O.one⟩, j, h_step_hyp_54960, h_step_hyp_1746,
    fun S => range ▸ ⟨S, rfl⟩, fun κ _ => ?_⟩
  rw [hj]
  exact ConvexMeasureNs826.convex_measure_eq_lem_7020

theorem convex_measure_eventually_lem_72 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ B) :
    ∀ᶠ n in l, CoreArithmeticNs170.ConvexMeasureNs104 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun n hn => .gen hn
  | bot => exact Eventually.of_forall fun n => .bot _
  | inf _ _ a b => exact (a.and b).mono fun n hn => hn.1.inf hn.2
  | sup _ _ a b => exact (a.and b).mono fun n hn => hn.1.sup hn.2
  | map t _ a => exact a.mono fun n hn => hn.map t
  | comap t _ a => exact a.mono fun n hn => hn.comap t

variable {𝒢 : ι → ConvexMeasureNs34 a} {Y : ConvexMeasureNs34 a} (h : ∀ i, ConvexMeasureNs92 (𝒢 i) Y)
include h

theorem convex_measure_eventually_lem_114 : ∀ U ∈ IsAbsExistsPred4 𝒢, ∀ᶠ n in atTop, FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f n) (Y.h n) U := by
  rintro _ ⟨i, t, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
    refine (h i).matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 n) (by simp) core_arithmetic_eq_lem_15176 (.inl ?_) t
    by_contra hm
    exact hn.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hm))
  · filter_upwards [hφ.2] with n hn
    exact (h i).matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 n) (by simp) hφ (.inl hn) t

theorem convex_measure_prop_lem_1316 {S : M.Sub Unit} (hS : S ∈ M.ConvexMeasureGenNs (IsAbsExistsPred4 𝒢) Unit)
    (fix : ∀ g, (a.hom g).app Unit S = S) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f 0) (Y.h 0) S := by
  refine (closed_abs_eq_zero_lem_2 (Y.f 0) (Y.h 0)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := (convex_measure_eventually_lem_72 (𝒱 := fun n => {U | FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f n) (Y.h n) U})
    (convex_measure_eventually_lem_114 h) hB).exists
  have polynomial_rings_eq_lem_418 := ConvexMeasureNs826.matrix_linear_prop_lem_266 (Y.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 n) (by simp)) (Y.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_lem n))
    (fun U hU => hU) (ConvexMeasureNs826.matrix_linear_exists_lem_1358 hn)
  set g := primeDef_232 p 0 n
  have f : a.convexMeasureDef_370 g (Y.f n) = Y.f 0 := by rw [Y.prop_fld_178 g _ (matrix_linear_ne_zero_lem n)]; simp [g, primeDef_232]
  have f' : a.convexMeasureDef_370 g (Y.h n) = Y.h 0 := by
    rw [Y.prop_fld_2368 g _ (convex_measure_eq_lem_5268 n)]; exact congrArg Y.H (by simp [g, primeDef_232])
  have d := ConvexMeasureNs826.convex_measure_prop_lem_620 (a.hom g) (a.matrixLinearDef_900 g Unit) S B
  rw [fix g] at d
  refine ⟨FilteredRingGrading.propIndicator ((a.hom g).app Unit B), ?_, ?_⟩
  · show tensorLiouvilleDef_126 _ (Y.f 0) + tensorLiouvilleDef_126 _ (Y.h 0) = 0
    rw [← f, ← f', ← convex_measure_eq_lem_5996 (a.hom g) (a.matrixLinearDef_900 g Unit), ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_2520, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_2520]
    exact polynomial_rings_eq_lem_418
  · rw [← d, ← FilteredRingGrading.tendsto_lt_lem_4] at hd
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

end PlacedTensorLiouville.MatrixLinearNs370
