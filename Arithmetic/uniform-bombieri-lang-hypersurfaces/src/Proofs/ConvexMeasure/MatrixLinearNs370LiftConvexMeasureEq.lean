module

public import Proofs.ConvexMeasure.MatrixLinearNs370CentralConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe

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
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.matrix_linear_eq_lem_1716, hf, hf, hf, φ.matrix_linear_eq_lem_1716]
  · exact (hf ι _).trans (by rw [j.matrix_linear_eq_lem_1646, φ.matrix_linear_eq_lem_1646]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.matrix_linear_eq_lem_13016, φ.matrix_linear_eq_lem_13016])
  · exact (hf ι _).trans (by rw [j.matrix_linear_eq_lem_9968, φ.matrix_linear_eq_lem_9968])
  · exact (hf _ _).trans (by rw [j.core_arithmetic_eq_lem_4674, φ.core_arithmetic_eq_lem_4674]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.matrix_fld_26, φ.matrix_fld_26]; exact congrArg _ (hf _ A).symm)

theorem convex_measure_exists_lem_530 (a : ConvexMeasureNs1594 G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : ConvexMeasureNs1594 G (M.gen 𝒰)) (j : ConvexMeasureNs142 a₀ a), j.hom = M.convexMeasureDef_748 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.convexMeasureDef_748 𝒰).app ι) :=
    fun ι _ => ConvexMeasureNs826.inj_eq_lem_120 _ (M.convex_measure_iff_lem_228 𝒰)
  choose ψ hψ using fun g => convex_measure_eq_of_inj_lem_24 (M.convexMeasureDef_748 𝒰) inj ((a.hom g).comp (M.convexMeasureDef_748 𝒰)) fun ι _ A =>
    (M.convex_measure_iff_lem_78 𝒰).2 (ConvexMeasureNs826.matrix_linear_mem_lem_574 (a.matrixLinearDef_900 g ι) (h g) ((M.convex_measure_iff_lem_78 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.convexMeasureDef_748 𝒰, fun ι _ => M.convex_measure_iff_lem_228 𝒰, hψ⟩, rfl⟩
  · rw [hψ, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, a.one]
  · rw [hψ, hψ, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, hψ, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, a.mul]
  · rw [← M.convex_measure_iff_lem_228 𝒰, hψ, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, a.matrixLinearDef_900, M.convex_measure_iff_lem_228]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34

theorem ConvexMeasureNs34.convex_measure_prop_lem_20 (j : ConvexMeasureNs142 b a) (X : ConvexMeasureNs34 a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.convexMeasureDef_370)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → X.H φ ∈ Set.range j.convexMeasureDef_370) : ∃ Y : ConvexMeasureNs34 b, Eqv (Y.convexMeasureDef_358 j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.convexMeasureDef_370 := (convex_measure_eq_lem_5174 _ _).injective
  have IsArtinGaloisLtPred82 : ∀ {v}, v ≠ 0 → j.convexMeasureDef_370 (Function.invFun j.convexMeasureDef_370 (X.F v)) = X.F v :=
    fun core_arithmetic_eq_lem_15176 => Function.invFun_eq (hF _ core_arithmetic_eq_lem_15176)
  have coreArithmeticDef_776 : ∀ {φ}, MatrixLinearNs2146 p φ → j.convexMeasureDef_370 (Function.invFun j.convexMeasureDef_370 (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.convexMeasureDef_370 (x ⊞₂ y) = j.convexMeasureDef_370 x ⊞₂ j.convexMeasureDef_370 y := convex_measure_eq_lem_1150 _ _
  have h_step_hyp_24412 : ∀ x y, tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 (j.convexMeasureDef_370 x) (j.convexMeasureDef_370 y) := fun x y => (convex_measure_eq_lem_2520 _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
  have h_step_hyp_36828 : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := by
    rw [← zmod_eq_lem_1004, ← zmod_eq_lem_1004, ← zmod_eq_lem_382]
    exact matrix_linear_ne_zero_lem_766 e₀₁
  refine ⟨{ F v := Function.invFun j.convexMeasureDef_370 (X.F v)
            H φ := Function.invFun j.convexMeasureDef_370 (X.H φ)
            prop_fld_178 g d hd := inj ?_
            prop_fld_2368 g φ hφ := inj ?_
            convex_measure_eq_lem_2454 c d hc := by rw [X.convex_measure_eq_lem_2454 c d hc]
            convex_measure_ne_zero_lem_106 c φ hc := by rw [X.convex_measure_ne_zero_lem_106 c φ hc]
            mean := ?_
            matrix_linear_eq_lem_3368 := (convex_measure_eq_lem_2072 j.hom (j.matrixLinearDef_900 Unit)).1 ?_
            prop_fld_870 := ?_
            prop_fld_1788 := ?_
            prop_fld_784 := ?_
            convex_measure_eq_of_lin_indep_zmod_lem_2 := inj ?_
            prop_fld_2308 := inj ?_ }, IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 0), coreArithmeticDef_776 (convex_measure_eq_lem_5268 0)⟩
  · rw [j.convex_measure_eq_lem_6662, IsArtinGaloisLtPred82 hd, IsArtinGaloisLtPred82 (g.1.map_ne_zero_iff.2 hd), X.prop_fld_178 g d hd]
  · rw [j.convex_measure_eq_lem_6662, coreArithmeticDef_776 hφ, coreArithmeticDef_776 (hφ.IsAbsZmodEqPred2 g), X.prop_fld_2368 g φ hφ]
  · exact (convex_measure_iff_lem_26 j.hom (j.matrixLinearDef_900 Unit) _).symm.trans ((congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 0))).trans X.mean)
  · exact (congrArg₂ FilteredRingGrading.ConvexMeasureShiftNs (IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 0)) (coreArithmeticDef_776 (convex_measure_eq_lem_5268 0))).mpr X.matrix_linear_eq_lem_3368
  · rw [h_step_hyp_24412, IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 0), IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 1), X.prop_fld_870]
  · rw [h_step_hyp_24412, IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 0), coreArithmeticDef_776 (convex_measure_eq_lem_5268 1), X.prop_fld_1788]
  · rw [h_step_hyp_24412, coreArithmeticDef_776 (convex_measure_eq_lem_5268 0), coreArithmeticDef_776 (convex_measure_eq_lem_5268 1), X.prop_fld_784]
  · rw [box, box, IsArtinGaloisLtPred82 e₀₁, IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 0), IsArtinGaloisLtPred82 (matrix_linear_ne_zero_lem 1), X.convex_measure_eq_of_lin_indep_zmod_lem_2]
  · rw [box, box, coreArithmeticDef_776 h_step_hyp_36828, coreArithmeticDef_776 (convex_measure_eq_lem_5268 0), coreArithmeticDef_776 (convex_measure_eq_lem_5268 1), X.prop_fld_2308]

variable {ι : Type}
def IsAbsExistsPred4 (𝒢 : ι → ConvexMeasureNs34 a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, MatrixLinearNs2146 p φ ∧ S = ((𝒢 i).H φ).step t}

theorem abs_exists_lem_300 (𝒢 : ι → ConvexMeasureNs34 a) (g : MatrixLinearNs2728 p) : ∀ U ∈ IsAbsExistsPred4 𝒢, (a.hom g).app Unit U ∈ IsAbsExistsPred4 𝒢 := by
  rintro _ ⟨i, t, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 core_arithmetic_eq_lem_15176, by rw [← (𝒢 i).prop_fld_178 g v core_arithmetic_eq_lem_15176]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.IsAbsZmodEqPred2 g, by rw [← (𝒢 i).prop_fld_2368 g φ hφ]; rfl⟩⟩

theorem abs_exists_lem_152 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (𝒢 : ι → ConvexMeasureNs34 O.a) :
    ∃ (h_step_hyp_54108 : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (j : ConvexMeasureNs142 h_step_hyp_54108.a O.a) (h_step_hyp_54960 : ι → ConvexMeasureNs34 h_step_hyp_54108.a), (∀ i, Eqv ((h_step_hyp_54960 i).convexMeasureDef_358 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.ConvexMeasureGenNs (IsAbsExistsPred4 𝒢) Unit) ∧
      ∀ κ [Fintype κ], h_step_hyp_54108.M.ConvexMeasureGenNs {S | j.hom.app Unit S ∈ IsAbsExistsPred4 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := convex_measure_exists_lem_530 O.a (IsAbsExistsPred4 𝒢) (abs_exists_lem_300 𝒢)
  have mem : ∀ U ∈ IsAbsExistsPred4 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (ConvexMeasureNs826.convex_measure_iff_lem_78 _ _).2 (ConvexMeasureNs826.matrix_linear_exists_lem_1358 (.gen hU))
  choose h_step_hyp_54960 h_step_hyp_1746 using fun i => (𝒢 i).convex_measure_prop_lem_20 j
    (fun v core_arithmetic_eq_lem_15176 => ConvexMeasureNs826.convex_measure_eq_lem_1350 _ _ fun t => mem _ ⟨i, t, .inl ⟨v, core_arithmetic_eq_lem_15176, rfl⟩⟩)
    fun φ hφ => ConvexMeasureNs826.convex_measure_eq_lem_1350 _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, h_step_hyp_54960, h_step_hyp_1746, fun S => ?_, fun κ _ => ConvexMeasureNs826.convex_measure_eq_lem_3176 fun U hU => ?_⟩
  · rw [hj]
    exact (ConvexMeasureNs826.convex_measure_iff_lem_78 _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem convex_measure_eventually_lem_72 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 κ B) :
    ∀ᶠ n in l, CoreArithmeticNs170.ConvexMeasureNs104 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → ConvexMeasureNs34 a} {Y : ConvexMeasureNs34 a} (h : ∀ i, ConvexMeasureNs92 (𝒢 i) Y)
include h

theorem convex_measure_eventually_lem_114 : ∀ U ∈ IsAbsExistsPred4 𝒢, ∀ᶠ n in atTop, FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f n) (Y.h n) U := by
  have one : ∀ n, IsZmodEventuallyPred p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have log_eventually_lem_8 : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact log_eventually_lem_8.mono fun n hn => (h i).matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 n) (one n) core_arithmetic_eq_lem_15176 (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 n) (one n) hφ (.inl hn) t

theorem convex_measure_prop_lem_1316 {S : M.Sub Unit} (hS : S ∈ M.ConvexMeasureGenNs (IsAbsExistsPred4 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.convexMeasureDef_370 g (FilteredRingGrading.propIndicator S) = FilteredRingGrading.propIndicator S := fun g => (convex_measure_eq_lem_5996 _ _ S).trans (by rw [fix])
  refine (closed_abs_eq_zero_lem_2 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (convex_measure_eventually_lem_72 (𝒱 := fun n => {U | FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f n) (Y.h n) U}) (convex_measure_eventually_lem_114 h) hB).exists
  have abs_le_lem_984 : FilteredRingGrading.ConvexMeasureShiftNs2 (Y.f n) (Y.h n) B := ConvexMeasureNs826.matrix_linear_prop_lem_266 (Y.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 n) (by simp))
    (Y.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_lem n)) (fun _ hU => hU) (ConvexMeasureNs826.matrix_linear_exists_lem_1358 hn)
  refine ⟨a.convexMeasureDef_370 (primeDef_232 p 0 n)⁻¹ (FilteredRingGrading.propIndicator B), ?_, ?_⟩
  · have back : a.convexMeasureDef_370 (primeDef_232 p 0 n) (a.convexMeasureDef_370 (primeDef_232 p 0 n)⁻¹ (FilteredRingGrading.propIndicator B)) = FilteredRingGrading.propIndicator B := by
      rw [← ConvexMeasureNs1594.convex_measure_eq_lem_3448, mul_inv_cancel, ConvexMeasureNs1594.convex_measure_eq_lem_2502]
    rwa [Set.mem_ofPred_eq, ConvexMeasureNs1122, ← a.convex_measure_eq_lem_706 (primeDef_232 p 0 n), ← a.convex_measure_eq_lem_706 (primeDef_232 p 0 n) _ (Y.h 0), back, Y.convex_measure_eq_lem_3572,
      Y.zmod_ne_zero_lem_76]
  · rw [← FilteredRingGrading.tendsto_lt_lem_4] at hd
    rw [← fix' (primeDef_232 p 0 n)⁻¹]
    exact ((convex_measure_eq_lem_5174 _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end PlacedTensorLiouville.MatrixLinearNs370
