module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticExists

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs976
open ConvexMeasureNs2062
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_2798 (S : M.Sub Unit) : IsConvexMeasureExistsPred124 Λ fun _ => S := by
  have e : (MatrixLinearNs1896.const S).at Λ 0 = fun _ => S := funext fun s => MatrixLinearNs1896.convex_measure_eq_lem_1444 S _
  exact e ▸ ConvexMeasureNs1758.convex_measure_eq_lem_5444 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 0

theorem core_arithmetic_le_lem_5270 : StrictMono (ConvexMeasureNs1758.artinGaloisDef_56 : ConvexMeasureNs1758 Λ M → ℝ) := fun x y h => by
  have hle : x.artinGaloisDef_56 ≤ y.artinGaloisDef_56 := convex_measure_le_lem_2072 (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (ConvexMeasureNs1758.ext fun s => convex_measure_le_lem_460 (h.le s) ?_)
  rw [core_arithmetic_eq_lem_11058, core_arithmetic_eq_lem_11058, e]

theorem core_arithmetic_prop_of_tendsto_abs_lem {g : OnePoint K → M.Sub Unit} {a : ℕ → ConvexMeasureNs1758 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 (val (g s))))
    (h : ∀ n s, convexMeasureDef_34 (g s) ((a n).1 s) = |val (g s) - (a n).artinGaloisDef_56|) : IsConvexMeasureExistsPred124 Λ g := core_arithmetic_prop_lem_3410 fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).artinGaloisDef_56|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem tendsto_exists_of_mono_lem_8 (a : ℕ → ConvexMeasureNs1758 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 b.artinGaloisDef_56) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [core_arithmetic_eq_lem_11058] using CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, core_arithmetic_prop_of_tendsto_abs_lem lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 (le n s), ← core_arithmetic_eq_lem_11058 (a n) s, abs_of_nonneg (sub_nonneg.2 (convex_measure_le_lem_2072 (le n s)))]

theorem tendsto_exists_lem_46 (a : ℕ → ConvexMeasureNs1758 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 b.artinGaloisDef_56) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [core_arithmetic_eq_lem_11058] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, core_arithmetic_prop_of_tendsto_abs_lem lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [convex_measure_eq_lem_1834 (le n s), ← core_arithmetic_eq_lem_11058 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (convex_measure_le_lem_2072 (le n s)))]

theorem tendsto_eq_lem_286 {c : ConvexMeasureNs1758 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => convexMeasureDef_34 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.artinGaloisDef_56) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← core_arithmetic_eq_lem_11058 c s]
    exact abs_le_lem_772 _ _) h)

private theorem tendsto_le_lem_20 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b : L) : rel a b ≤ convexMeasureDef_34 a b := by
  linarith [convex_measure_le_lem_906 a b, convex_measure_le_lem_3808 b a]

variable [Infinite K]

section IsLinIndepSubmoduleExistsPred6
variable {𝔞 𝔟 : MatrixLinearNs1896 M} (ha : 𝔞.ConvexMeasureNs128) (hb : 𝔟.ConvexMeasureNs128) (f : ℕ)
include ha hb

theorem tendsto_eq_lem_22 :
    Tendsto (fun s => convexMeasureDef_34 ((𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (MatrixLinearNs1896.mono_le_lem_2 (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_left) _) (MatrixLinearNs1896.mono_le_lem_2 (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_right) _)
  simpa only [convex_measure_eq_lem_1834 (le _), core_arithmetic_eq_lem_20372, sub_self] using
    (tendsto_eq_lem_178 (Λ := Λ) ha hb f).sub_const (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56

theorem tendsto_eq_lem_140 :
    Tendsto (fun s => convexMeasureDef_34 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s := fun s =>
    sup_le (MatrixLinearNs1896.mono_le_lem_2 MatrixLinearNs1896.convex_measure_le_lem_1144 _) (MatrixLinearNs1896.mono_le_lem_2 MatrixLinearNs1896.sum_le_lem_1336 _)
  have e : ∀ s, convexMeasureDef_34 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 := fun s => by
    have := matrix_linear_exists_of_matrix_lem_30 (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [core_arithmetic_eq_lem_20372, core_arithmetic_eq_lem_20372] at this
    rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 (le s), core_arithmetic_eq_lem_20372]
    linarith [MatrixLinearNs1896.convex_measure_le_lem_1330 ha hb]
  simpa only [e, sub_self] using (tendsto_eq_lem_178 (Λ := Λ) ha hb f).sub_const (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56
end IsLinIndepSubmoduleExistsPred6

theorem tendsto_eq_lem_550 (x y : ConvexMeasureNs1758 Λ M) : ∃ m : ConvexMeasureNs1758 Λ M, Tendsto (fun s => convexMeasureDef_34 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  mvpoly_poly_eq_zero_lem_108 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := core_arithmetic_exists_lem_706 x y (ε := ε / 3) (by positivity)
    refine ⟨ConvexMeasureNs1758.gen Λ f _ (ha.1.convex_measure_prop_lem_8 hb.1), ?_⟩
    filter_upwards [(tendsto_eq_lem_22 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := convex_measure_eq_zero_lem_780 ((𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := core_arithmetic_le_lem_4044 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [convex_measure_le_lem_2826] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem tendsto_eq_lem_630 (x y : ConvexMeasureNs1758 Λ M) : ∃ j : ConvexMeasureNs1758 Λ M, Tendsto (fun s => convexMeasureDef_34 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  mvpoly_poly_eq_zero_lem_108 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := core_arithmetic_exists_lem_706 x y (ε := ε / 3) (by positivity)
    refine ⟨ConvexMeasureNs1758.gen Λ f _ (ha.1.core_arithmetic_eq_lem_224 hb.1), ?_⟩
    filter_upwards [(tendsto_eq_lem_140 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := convex_measure_eq_zero_lem_780 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := core_arithmetic_le_lem_4666 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [convex_measure_le_lem_2826] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem core_arithmetic_prop_of_tendsto_lem_22 {x y m : ConvexMeasureNs1758 Λ M} (h : Tendsto (fun s => convexMeasureDef_34 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => core_arithmetic_le_of_tendsto_lem_10 h fun s => (convex_measure_le_lem_3936 _ ?_).trans (tendsto_le_lem_20 _ _),
    fun w hw => core_arithmetic_le_of_tendsto_lem_10 h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [convex_measure_le_lem_2826]
    exact (convex_measure_le_lem_2076 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (tendsto_le_lem_20 _ _)

theorem core_arithmetic_prop_of_tendsto_lem_4 {x y j : ConvexMeasureNs1758 Λ M} (h : Tendsto (fun s => convexMeasureDef_34 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => core_arithmetic_le_of_tendsto_lem_10 h fun s => ?_,
    fun w hw => core_arithmetic_le_of_tendsto_lem_10 h fun s => (convex_measure_le_lem_3936 _ ?_).trans (tendsto_le_lem_20 _ _)⟩
  · rw [convex_measure_le_lem_2826]
    refine (convex_measure_le_lem_2076 ?_ _).trans (tendsto_le_lem_20 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendsto_eq_lem_638 {x y m : ConvexMeasureNs1758 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => convexMeasureDef_34 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := tendsto_eq_lem_550 x y
  rwa [h.unique (core_arithmetic_prop_of_tendsto_lem_22 hm)]

theorem tendsto_eq_lem_244 {x y j : ConvexMeasureNs1758 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => convexMeasureDef_34 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := tendsto_eq_lem_630 x y
  rwa [h.unique (core_arithmetic_prop_of_tendsto_lem_4 hj)]

theorem core_arithmetic_eq_lem_23258 {x y j m : ConvexMeasureNs1758 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.artinGaloisDef_56 + m.artinGaloisDef_56 = x.artinGaloisDef_56 + y.artinGaloisDef_56 := by
  have h := (tendsto_eq_lem_286 (tendsto_eq_lem_244 hj)).add (tendsto_eq_lem_286 (tendsto_eq_lem_638 hm))
  simp only [matrix_linear_exists_of_matrix_lem_30, core_arithmetic_eq_lem_11058] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem core_arithmetic_exists_lem_18 (S : Set (ConvexMeasureNs1758 Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : ConvexMeasureNs1758 Λ M => (tendsto_eq_lem_630 x y).imp fun _ => core_arithmetic_prop_of_tendsto_lem_4
  choose m hm using fun x y : ConvexMeasureNs1758 Λ M => (tendsto_eq_lem_550 x y).imp fun _ => core_arithmetic_prop_of_tendsto_lem_22
  let : Lattice (ConvexMeasureNs1758 Λ M) :=
    { (inferInstance : PartialOrder (ConvexMeasureNs1758 Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (ConvexMeasureNs1758 Λ M) :=
    { top := ⟨_, core_arithmetic_eq_lem_2798 ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, core_arithmetic_eq_lem_2798 ⊥⟩, bot_le := fun _ _ => bot_le }
  let : ConvexMeasureNs2062 (ConvexMeasureNs1758 Λ M) :=
    ⟨ConvexMeasureNs1758.artinGaloisDef_56, fun x y => core_arithmetic_eq_lem_23258 (hj x y) (hm x y), core_arithmetic_le_lem_5270, fun a h _ => tendsto_exists_of_mono_lem_8 a h, fun a h _ => tendsto_exists_lem_46 a h⟩
  exact mono_exists_lem_12 S

end CoreArithmeticNs976
end ConvexMeasureNs2026
end PlacedTensorLiouville
