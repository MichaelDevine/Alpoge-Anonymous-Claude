module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {h_step_hyp_44734 : Type} [Fintype h_step_hyp_44734]

def IsInjMemPred4 (cls : h_step_hyp_44734 → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → h_step_hyp_44734) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def IsConvexMeasureExistsPred76 (cls : h_step_hyp_44734 → OnePoint K) (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) {k : ℕ} (x : Fin k → h_step_hyp_44734) : CurveReduction p M :=
  submoduleDef p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then convexMeasureDef_462 (x h.choose) else 0

variable {p}

open Classical in
theorem convex_measure_prop_lem_182 [Nonempty h_step_hyp_44734] (cls : h_step_hyp_44734 → OnePoint K) (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → CurveReduction p M → ℝ) {ℓ val_fld_2370 ε : ℝ} (val_fld_5684 : ∀ θ, norm_integral_eq_of_measurable_lem (convexMeasureDef_462 θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ val_fld_2370 * dist w w') (h_le_hyp_8414 : 0 ≤ val_fld_2370) (hε : 0 ≤ ε)
    (hyp : ∀ w : CurveReduction p M, norm_integral_eq_of_measurable_lem w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then ConvexMeasureNs1422.convex_measure_le_lem_46 (cls θ) (convexMeasureDef_462 θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → h_step_hyp_44734, if IsInjMemPred4 cls A x then norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → h_step_hyp_44734, if IsInjMemPred4 cls A x then
          (∑ j, Ψ (cls (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x)) - (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x).matrix_linear_le_lem_12 else 0) +
        k * (ε + ℓ ^ 2 + ℓ * val_fld_2370) := by
  classical
  have hℓ : 0 ≤ ℓ := (convex_measure_eq_zero_lem_728 _).trans (val_fld_5684 (Classical.arbitrary h_step_hyp_44734))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * val_fld_2370 := by positivity
  set T : Fin k → (Fin k → h_step_hyp_44734) → ℝ := fun j x =>
    ConvexMeasureNs1422.convex_measure_le_lem_46 (cls (x j)) (convexMeasureDef_462 (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) - Ψ (cls (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) with hT
  have matrix_linear_exists_lem_288 : ∀ x : Fin k → h_step_hyp_44734, (if IsInjMemPred4 cls A x then norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) ^ 2 else 0) =
      (if IsInjMemPred4 cls A x then (∑ j, Ψ (cls (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x)) - (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x).matrix_linear_le_lem_12
        else 0) + ∑ j, (if IsInjMemPred4 cls A x then T j x else 0) := by
    intro x
    by_cases hg : IsInjMemPred4 cls A x
    · simp only [if_pos hg]
      have artin_galois_eq_lem_6832 : IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x = injDef_78 p cls convexMeasureDef_462 x := by
        unfold IsConvexMeasureExistsPred76 injDef_78
        congr
        funext v
        unfold IsConvexMeasureExistsPred34
        congr
      have H : ConvexMeasureNs1422.ConvexMeasureNs996 (Finset.univ.image (cls ∘ x)) (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 x) (injDef_78 p cls convexMeasureDef_462 x) :=
        convex_measure_eq_lem_3984 p (Finset.univ.image (cls ∘ x)) (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 x)
      rw [← artin_galois_eq_lem_6832] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), ConvexMeasureNs1422.convex_measure_le_lem_46 v (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 x v) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) =
          ∑ i, ConvexMeasureNs1422.convex_measure_le_lem_46 (cls (x i)) (convexMeasureDef_462 (x i)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) :=
        sum_mem_of_inj_lem convexMeasureDef_462 hg.1 (fun v z => ConvexMeasureNs1422.convex_measure_le_lem_46 v z (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x))
      have e1 : norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) ^ 2 =
          (∑ i, ConvexMeasureNs1422.convex_measure_le_lem_46 (cls (x i)) (convexMeasureDef_462 (x i)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x)) - (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x).matrix_linear_le_lem_12 := by
        rw [← H.eq]
        unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → h_step_hyp_44734, if IsInjMemPred4 cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * val_fld_2370) := by
    intro j
    rw [← convex_measure_prop_lem_1246 j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → h_step_hyp_44734 := fun i => x i with hy
    set w := injDef_78 p cls convexMeasureDef_462 y with hw
    set CoreArithmeticNs1694 : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with h_finrank_le_hyp_18
    set A' : Set (OnePoint K) := if CoreArithmeticNs1694 then A \ Set.range (cls ∘ y) else ∅ with hA'
    have h_le_hyp_4516 : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have h_prod_mem_hyp_4 : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have h_step_hyp_58940 : ∀ θ, IsInjMemPred4 cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, core_arithmetic_prop_lem_2620⟩
        have hG : CoreArithmeticNs1694 := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using core_arithmetic_prop_lem_2620 i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using core_arithmetic_prop_lem_2620 j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : CoreArithmeticNs1694
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨h_step_hyp_13372, h_exp_hyp_94⟩ := hθ
          obtain ⟨hinj, core_arithmetic_prop_lem_2620⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply h_exp_hyp_94
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply h_exp_hyp_94
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using h_step_hyp_13372
            · simpa [hy, Function.update_of_ne hi] using core_arithmetic_prop_lem_2620 ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : norm_integral_eq_of_measurable_lem w ≤ k * ℓ := by
      refine (card_le_lem_26 cls y hℓ val_fld_5684).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have h_step_hyp_9746 : ∀ θ, (if IsInjMemPred4 cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then ConvexMeasureNs1422.convex_measure_le_lem_46 (cls θ) (convexMeasureDef_462 θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * val_fld_2370 else 0) := by
      intro θ
      by_cases hg : IsInjMemPred4 cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (h_step_hyp_58940 θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ)) w ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_462 θ) := by
          have h1 := convex_measure_ne_of_inj_lem_2 (p := p) convexMeasureDef_462 hg.1 j
          rw [h_prod_mem_hyp_4 θ, hxj] at h1
          have artin_galois_eq_lem_6832 : IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ) = injDef_78 p cls convexMeasureDef_462 (Function.update x j θ) := by
            unfold IsConvexMeasureExistsPred76 injDef_78
            congr
            funext v
            unfold IsConvexMeasureExistsPred34
            congr
          rw [artin_galois_eq_lem_6832]
          exact h1
        have hd' : dist (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ)) w ≤ ℓ := hd.trans (val_fld_5684 θ)
        simp only [hT, hxj]
        have c1 := ConvexMeasureNs1422.convex_measure_le_lem_782 (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ)) w (cls θ) (convexMeasureDef_462 θ)
        have c2 := hΨ (cls θ) w (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : norm_integral_eq_of_measurable_lem (convexMeasureDef_462 θ) * dist (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (val_fld_5684 θ) hd' dist_nonneg hℓ
        have log_sum_prod_exists_lem : val_fld_2370 * dist (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 (Function.update x j θ)) w ≤ val_fld_2370 * ℓ :=
          mul_le_mul_of_nonneg_left hd' h_le_hyp_8414
        have matrix_linear_eq_lem_9940 : ℓ ^ 2 + ℓ * val_fld_2370 = ℓ * ℓ + val_fld_2370 * ℓ := by ring
        rw [matrix_linear_eq_lem_9940]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((h_step_hyp_58940 θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if IsInjMemPred4 cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then ConvexMeasureNs1422.convex_measure_le_lem_46 (cls θ) (convexMeasureDef_462 θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * val_fld_2370 else 0)) := Finset.expect_le_expect fun θ _ => h_step_hyp_9746 θ
      _ = (𝔼 θ, if cls θ ∈ A' then ConvexMeasureNs1422.convex_measure_le_lem_46 (cls θ) (convexMeasureDef_462 θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * val_fld_2370 else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * val_fld_2370) := by
          gcongr
          · exact hyp w hwn A' h_le_hyp_4516
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → h_step_hyp_44734, if IsInjMemPred4 cls A x then norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x) ^ 2 else 0)
      = 𝔼 x : Fin k → h_step_hyp_44734, ((if IsInjMemPred4 cls A x then (∑ j, Ψ (cls (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x)) -
          (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x).matrix_linear_le_lem_12 else 0) + ∑ j, (if IsInjMemPred4 cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => matrix_linear_exists_lem_288 x
    _ = (𝔼 x : Fin k → h_step_hyp_44734, if IsInjMemPred4 cls A x then (∑ j, Ψ (cls (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x)) -
          (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x).matrix_linear_le_lem_12 else 0) + ∑ j, 𝔼 x : Fin k → h_step_hyp_44734, (if IsInjMemPred4 cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → h_step_hyp_44734, if IsInjMemPred4 cls A x then (∑ j, Ψ (cls (x j)) (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x)) -
          (IsConvexMeasureExistsPred76 p cls convexMeasureDef_462 x).matrix_linear_le_lem_12 else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * val_fld_2370)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end AnalyticZeroFree
