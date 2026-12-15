module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsZmod32
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Defect

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_eq_zero_lem_466 {A : MatrixLinearNs110} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem = 0) :
    (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).integrable_integral_eq_of_tendsto_lem = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).integrable_integral_eq_of_tendsto_lem = 0
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : A.M.F), FilteredRingGrading.integral_le_lem_12]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

theorem convex_measure_eq_of_zmod_lem_88 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} (t : TowerConstants g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, towerBound → ZMod (L.CoreArithmeticNs3984 k)) (IsConvexMeasureExistsPred82 : ∀ k < L.n, MatrixLinearNs1134 (Z k)) (V : Fin L.n → towerBound → ℤ)
    (hV : ∀ k : Fin L.n, V k = core_arithmetic_iff_lem_206 (Z k)) :
    w.ArtinGaloisNs2986 sc (fun α : Fin L.n => (t.trunc (L.n - α)).convex_measure_eq_lem_2594) V
      (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((MatrixLinearNs1768 (L.n - 0) 0).names (Z 0) (IsConvexMeasureExistsPred82 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).convex_measure_eq_lem_2594
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => MatrixLinearNs1768 (L.n - (e k : ℕ)) k
  have matrix_linear_exists_lem_288 : (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (J k).Y (Z k)) =
      core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (Z k) := by
    refine convex_measure_eq_lem_5068 _ fun k hk => ?_
    show (MatrixLinearNs1768 (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, ConvexMeasureNs1910 sc.n (a α) := fun α => t.convex_measure_eq_zero_lem_378 ((Nat.sub_le _ _).trans hF.inj_le_lem_42)
  have hZ' : ∀ k ∈ Finset.range L.n, MatrixLinearNs1134 (Z k) := fun k hk => IsConvexMeasureExistsPred82 k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = core_arithmetic_iff_lem_206 (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.card_le_fld_24]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.card_le_fld_4]
  have key := w.artin_galois_prop_of_card_lem_80 (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.val_fld_4774 h1 h2 hF.prop_fld_4 hF.log_le_fld_8 h3 h4
  rw [matrix_linear_exists_lem_288] at key
  exact key

theorem convex_measure_prop_lem_1230 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} (t : TowerConstants g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : convexMeasureDef_312)
    (hγ : ∀ k < L.n, convex_measure_eq_lem_1760 γ (L.X k) = mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω)
    (h_step_hyp_46566 : ∀ k < L.n, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 γ₀ (mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω)) ω ≠
      L.small (core_arithmetic_iff_lem_206 L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (L.X k))))
      (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 1) k))) ≤ 20 * sc.e := by
  classical
  have h_step_hyp_21644 : L.coreArithmeticDef_1846 1 = core_arithmetic_iff_lem_206 L.R := by
    funext ω
    simp [coreArithmeticDef_1846]
  have poly_eq_of_mvpoly_lem_166 := L.convex_measure_eq_of_zmod_lem_88 w t hF hnpos MatrixLinearNs1768 (fun k => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (L.X k)))
    (fun k hk => ((L.artin_galois_eq_lem_5580 hk).convex_measure_eq_lem_1760 γ).convex_measure_eq_lem_1760 γ₀) (fun α => core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (L.X α)))) (fun α => rfl)
  have mvpoly_poly_eq_lem_1896 := L.convex_measure_eq_of_zmod_lem_88 w t hF hnpos MatrixLinearNs1768 (fun k => matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 1) k))
    (fun k hk => L.core_arithmetic_eq_lem_3608 (Or.inr rfl) hk) (fun α => L.small (L.coreArithmeticDef_1846 1) α)
    (fun α => (L.core_arithmetic_eq_lem_14672 (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have h_step_hyp_4998 : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.card_le_fld_20
  refine CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem w poly_eq_of_mvpoly_lem_166 mvpoly_poly_eq_lem_1896 (fun α => ?_) (fun P hP => ?_)
  · have h := h_step_hyp_46566 α α.2
    rw [← hγ α α.2, ← h_step_hyp_21644] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, h_step_hyp_6476, h_step_hyp_27840⟩ := L.card_exists_lem_28 (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : MatrixLinearNs1134 (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := h_step_hyp_6476.comp (convex_measure_prop_of_surj_lem_8 res hres)
    refine ⟨fun α => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ fun ω => E₀ ω (Fin.castSucc α)), (hU.convex_measure_eq_lem_1760 γ).convex_measure_eq_lem_1760 γ₀, fun α => ?_⟩
    let A : towerBound → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp h_step_hyp_6476.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 (L.X α))) :=
        Loc.comp (L.artin_galois_eq_lem_5580 α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.mvpoly_poly_eq_lem_28 h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (L.X α)))) ω) = card_abs_prod_le_lem A := by
      show card_abs_prod_le_lem (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ A)) = card_abs_prod_le_lem A
      rw [convex_measure_eq_lem_3330 γ₀ (hA.convex_measure_eq_lem_1760 γ), convex_measure_eq_lem_3330 γ hA]
    rw [hpr]
    have hmono : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (L.IsCoreArithmeticLtPred26 L.n j) ω) := by
      unfold card_abs_prod_le_lem
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.IsCoreArithmeticLtPred26 L.n (Fin.castSucc α) = core_arithmetic_iff_lem_206 (L.X α) := by
        simp only [IsCoreArithmeticLtPred26, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (h_step_hyp_27840.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [CoreArithmeticNs884.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.prop_fld_2184; omega)
    have h_mem_hyp_2086 : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) h_mem_hyp_2086 hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have matrix_linear_le_lem_2088 : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.artin_galois_ne_lem_14 P hP
    have := sc.core_arithmetic_lt_lem_244
    linarith

end CoreArithmeticNs884
end AnalyticZeroFree
