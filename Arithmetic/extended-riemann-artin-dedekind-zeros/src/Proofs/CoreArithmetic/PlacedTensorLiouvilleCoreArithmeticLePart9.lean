module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasureNe

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs976
open ConvexMeasureNs2062
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

private theorem core_arithmetic_le_lem_4062 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ convexMeasureDef_34 c b := by
  linarith [convex_measure_le_lem_2974 a b c, convex_measure_eq_zero_lem_766 h, convex_measure_le_lem_906 b c, convex_measure_le_lem_2826 b c, convex_measure_le_lem_3808 c b]

private theorem core_arithmetic_le_lem_1312 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ convexMeasureDef_34 a b := by
  linarith [convex_measure_le_lem_2974 a b c, convex_measure_eq_zero_lem_766 h, convex_measure_le_lem_906 a b, convex_measure_le_lem_3808 b a]

theorem core_arithmetic_eq_lem_2798 (S : M.Sub Unit) : IsConvexMeasureExistsPred124 Λ fun _ => S := fun ε hε =>
  ⟨0, MatrixLinearNs1896.const S, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1, fun s => by simp [MatrixLinearNs1896.at, MatrixLinearNs1896.convex_measure_eq_lem_1444, convex_measure_eq_zero_lem_548, hε.le]⟩

theorem core_arithmetic_le_lem_5270 : StrictMono (ConvexMeasureNs1758.artinGaloisDef_56 : ConvexMeasureNs1758 Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (ConvexMeasureNs1758.ext fun s => convex_measure_le_lem_460 (hle s) ?_)
  · simpa only [core_arithmetic_eq_lem_11058] using convex_measure_le_lem_2072 (hle OnePoint.infty)
  · rw [core_arithmetic_eq_lem_11058, core_arithmetic_eq_lem_11058, he]

theorem core_arithmetic_prop_of_tendsto_abs_lem {g : OnePoint K → M.Sub Unit} {a : ℕ → ConvexMeasureNs1758 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 (val (g s))))
    (h : ∀ n s, convexMeasureDef_34 (g s) ((a n).1 s) = |val (g s) - (a n).artinGaloisDef_56|) : IsConvexMeasureExistsPred124 Λ g := by
  have core_arithmetic_eq_lem_15176 : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine core_arithmetic_prop_lem_3410 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, core_arithmetic_eq_lem_15176, abs_sub_comm]; exact hn'.le⟩

theorem tendsto_exists_of_mono_lem_8 (a : ℕ → ConvexMeasureNs1758 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 b.artinGaloisDef_56) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [core_arithmetic_eq_lem_11058] using
      CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : ConvexMeasureNs1758 Λ M := ⟨g, core_arithmetic_prop_of_tendsto_abs_lem lim fun n s => by
    rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 (le n s), core_arithmetic_eq_lem_11058,
      abs_of_nonneg (sub_nonneg.2 (core_arithmetic_eq_lem_11058 (a n) s ▸ convex_measure_le_lem_2072 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, core_arithmetic_eq_lem_11058 b OnePoint.infty ▸ lim _⟩

theorem tendsto_exists_lem_46 (a : ℕ → ConvexMeasureNs1758 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 b.artinGaloisDef_56) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).artinGaloisDef_56) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [core_arithmetic_eq_lem_11058] using
      CoreArithmeticExtendNs4.tendsto_eq_lem_404 (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : ConvexMeasureNs1758 Λ M := ⟨g, core_arithmetic_prop_of_tendsto_abs_lem lim fun n s => by
    rw [convex_measure_eq_lem_1834 (le n s), core_arithmetic_eq_lem_11058, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (core_arithmetic_eq_lem_11058 (a n) s ▸ convex_measure_le_lem_2072 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, core_arithmetic_eq_lem_11058 b OnePoint.infty ▸ lim _⟩

theorem tendsto_eq_lem_286 {c : ConvexMeasureNs1758 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => convexMeasureDef_34 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.artinGaloisDef_56) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← core_arithmetic_eq_lem_11058 c s, abs_sub_comm]
  exact abs_le_lem_772 _ _

variable [Infinite K]

section IsLinIndepSubmoduleExistsPred6
variable {𝔞 𝔟 : MatrixLinearNs1896 M} (ha : 𝔞.ConvexMeasureNs128) (hb : 𝔟.ConvexMeasureNs128) (f : ℕ)
include ha hb

theorem tendsto_eq_lem_22 :
    Tendsto (fun s => convexMeasureDef_34 ((𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, convexMeasureDef_34 ((𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 := fun s => by
    have hle : (𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (MatrixLinearNs1896.mono_le_lem_2 (MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => inf_le_left) _)
        (MatrixLinearNs1896.mono_le_lem_2 (MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => inf_le_right) _)
    rw [convex_measure_eq_lem_1834 hle, core_arithmetic_eq_lem_20372]
  simp only [e]
  simpa using (tendsto_eq_lem_178 ha hb f).sub_const (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56

theorem tendsto_eq_lem_140 :
    Tendsto (fun s => convexMeasureDef_34 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, convexMeasureDef_34 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s :=
      sup_le (MatrixLinearNs1896.mono_le_lem_2 MatrixLinearNs1896.convex_measure_le_lem_1144 _) (MatrixLinearNs1896.mono_le_lem_2 MatrixLinearNs1896.sum_le_lem_1336 _)
    rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 hle]
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (𝔞.at Λ f s) (𝔟.at Λ f s), core_arithmetic_eq_lem_20372 (Λ := Λ) (𝔞.core_arithmetic_eq_lem_224 𝔟) f s,
      core_arithmetic_eq_lem_20372 (Λ := Λ) 𝔞 f s, core_arithmetic_eq_lem_20372 (Λ := Λ) 𝔟 f s, MatrixLinearNs1896.convex_measure_le_lem_1330 ha hb]
  simp only [e]
  simpa using (tendsto_eq_lem_178 ha hb f).sub_const (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56
end IsLinIndepSubmoduleExistsPred6

theorem tendsto_eq_lem_550 (x y : ConvexMeasureNs1758 Λ M) : ∃ m : ConvexMeasureNs1758 Λ M, Tendsto (fun s => convexMeasureDef_34 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine mvpoly_poly_eq_zero_lem_108 fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := core_arithmetic_exists_lem_706 x y (by positivity : 0 < ε / 3)
  refine ⟨ConvexMeasureNs1758.gen Λ f _ (ha.convex_measure_prop_lem_8 hb), ?_⟩
  filter_upwards [(tendsto_eq_lem_22 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show convexMeasureDef_34 ((𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s) _ ≤ ε
  linarith [convex_measure_eq_zero_lem_780 ((𝔞.convex_measure_prop_lem_8 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    core_arithmetic_le_lem_4044 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), convex_measure_le_lem_2826 (x.1 s) (𝔞.at Λ f s),
    convex_measure_le_lem_2826 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem tendsto_eq_lem_630 (x y : ConvexMeasureNs1758 Λ M) : ∃ j : ConvexMeasureNs1758 Λ M, Tendsto (fun s => convexMeasureDef_34 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine mvpoly_poly_eq_zero_lem_108 fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := core_arithmetic_exists_lem_706 x y (by positivity : 0 < ε / 3)
  refine ⟨ConvexMeasureNs1758.gen Λ f _ (ha.core_arithmetic_eq_lem_224 hb), ?_⟩
  filter_upwards [(tendsto_eq_lem_140 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show convexMeasureDef_34 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) _ ≤ ε
  linarith [convex_measure_eq_zero_lem_780 ((𝔞.core_arithmetic_eq_lem_224 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    core_arithmetic_le_lem_4666 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), convex_measure_le_lem_2826 (x.1 s) (𝔞.at Λ f s),
    convex_measure_le_lem_2826 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem core_arithmetic_prop_of_tendsto_lem_22 {x y m : ConvexMeasureNs1758 Λ M} (h : Tendsto (fun s => convexMeasureDef_34 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := core_arithmetic_le_of_tendsto_lem_10 h fun s => core_arithmetic_le_lem_1312 _ inf_le_left
  have hy : m ≤ y := core_arithmetic_le_of_tendsto_lem_10 h fun s => core_arithmetic_le_lem_1312 _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => core_arithmetic_le_of_tendsto_lem_10 h fun s => ?_⟩
  exact core_arithmetic_le_lem_4062 _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem core_arithmetic_prop_of_tendsto_lem_4 {x y j : ConvexMeasureNs1758 Λ M} (h : Tendsto (fun s => convexMeasureDef_34 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := core_arithmetic_le_of_tendsto_lem_10 h fun s => core_arithmetic_le_lem_4062 _ le_sup_left
  have hy : y ≤ j := core_arithmetic_le_of_tendsto_lem_10 h fun s => core_arithmetic_le_lem_4062 _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => core_arithmetic_le_of_tendsto_lem_10 h fun s => ?_⟩
  exact core_arithmetic_le_lem_1312 _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem tendsto_eq_lem_638 {x y m : ConvexMeasureNs1758 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => convexMeasureDef_34 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := tendsto_eq_lem_550 x y
  rwa [h.unique (core_arithmetic_prop_of_tendsto_lem_22 hm')]

theorem tendsto_eq_lem_244 {x y j : ConvexMeasureNs1758 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => convexMeasureDef_34 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := tendsto_eq_lem_630 x y
  rwa [h.unique (core_arithmetic_prop_of_tendsto_lem_4 hj')]

theorem core_arithmetic_eq_lem_23258 {x y j m : ConvexMeasureNs1758 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.artinGaloisDef_56 + m.artinGaloisDef_56 = x.artinGaloisDef_56 + y.artinGaloisDef_56 := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((tendsto_eq_lem_286 (tendsto_eq_lem_244 hj)).add
    (tendsto_eq_lem_286 (tendsto_eq_lem_638 hm))) ?_
  simp only [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30, core_arithmetic_eq_lem_11058]
  exact tendsto_const_nhds

theorem core_arithmetic_exists_lem_18 (S : Set (ConvexMeasureNs1758 Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (ConvexMeasureNs1758 Λ M) :=
    { (inferInstance : PartialOrder (ConvexMeasureNs1758 Λ M)) with
      sup := fun x y => (tendsto_eq_lem_630 x y).choose
      inf := fun x y => (tendsto_eq_lem_550 x y).choose
      le_sup_left := fun x y => (core_arithmetic_prop_of_tendsto_lem_4 (tendsto_eq_lem_630 x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (core_arithmetic_prop_of_tendsto_lem_4 (tendsto_eq_lem_630 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (core_arithmetic_prop_of_tendsto_lem_4 (tendsto_eq_lem_630 x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (core_arithmetic_prop_of_tendsto_lem_22 (tendsto_eq_lem_550 x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (core_arithmetic_prop_of_tendsto_lem_22 (tendsto_eq_lem_550 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (core_arithmetic_prop_of_tendsto_lem_22 (tendsto_eq_lem_550 y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : ConvexMeasureNs2062 (ConvexMeasureNs1758 Λ M) := ⟨ConvexMeasureNs1758.artinGaloisDef_56,
    fun a b => core_arithmetic_eq_lem_23258 (core_arithmetic_prop_of_tendsto_lem_4 (tendsto_eq_lem_630 a b).choose_spec)
      (core_arithmetic_prop_of_tendsto_lem_22 (tendsto_eq_lem_550 a b).choose_spec),
    core_arithmetic_le_lem_5270, fun a h _ => tendsto_exists_of_mono_lem_8 a h, fun a h _ => tendsto_exists_lem_46 a h⟩
  let _ : BoundedOrder (ConvexMeasureNs1758 Λ M) :=
    { top := ⟨_, core_arithmetic_eq_lem_2798 ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, core_arithmetic_eq_lem_2798 ⊥⟩, bot_le := fun _ _ => bot_le }
  exact ConvexMeasureNs2062.mono_exists_lem_12 S

end CoreArithmeticNs976
end ConvexMeasureNs2026
end PlacedTensorLiouville
