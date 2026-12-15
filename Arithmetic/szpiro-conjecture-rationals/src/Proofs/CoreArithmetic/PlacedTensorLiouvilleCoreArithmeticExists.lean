module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearExpansion
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs976
open ConvexMeasureNs2062
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_exists_lem_958 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [MatrixLinearNs1896.at, MatrixLinearNs1896.at, MatrixLinearNs1896.matrix_eq_lem_2380 _ _ _ (convex_measure_ne_zero_lem_80 _), ← ConvexMeasureNs412.matrix_linear_lt_lem_428, ConvexMeasureNs412.abs_eq_lem_1388]

theorem core_arithmetic_exists_lem_1316 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, MatrixLinearExpansionNs Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.combinatorics_graph_eq_lem_660 Λ).2.1.2 hc.1, fun s => (core_arithmetic_exists_lem_958 𝔠 _).symm ▸ hc.2 s⟩

theorem core_arithmetic_exists_lem_706 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔞 ε ∧ MatrixLinearExpansionNs Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨h_step_hyp_23402, ha'⟩ := core_arithmetic_exists_lem_1316 ha (le_max_left f g)
  obtain ⟨h_step_hyp_22880, hb'⟩ := core_arithmetic_exists_lem_1316 hb (le_max_right f g)
  exact ⟨_, h_step_hyp_23402, h_step_hyp_22880, ha', hb'⟩

theorem core_arithmetic_eq_lem_20372 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.artinGaloisDef_56 := 𝔟.convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 _)

theorem core_arithmetic_eq_lem_11058 (x : ConvexMeasureNs1758 Λ M) (s : OnePoint K) : val (x.1 s) = x.artinGaloisDef_56 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((abs_le_lem_772 _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((abs_le_lem_772 _ _).trans (hb.2 OnePoint.infty))
  rw [core_arithmetic_eq_lem_20372] at h₁ h₂
  rw [ConvexMeasureNs1758.artinGaloisDef_56, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, abs_le]
  constructor <;> linarith

theorem core_arithmetic_prop_lem_3410 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : ConvexMeasureNs1758 Λ M, ∀ s, convexMeasureDef_34 (g s) (c.1 s) ≤ ε) :
    IsConvexMeasureExistsPred124 Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [convex_measure_eq_zero_lem_780 (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem core_arithmetic_le_of_tendsto_lem_2 (c : ℕ → ConvexMeasureNs1758 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, convexMeasureDef_34 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : ConvexMeasureNs1758 Λ M, ∀ n s, convexMeasureDef_34 (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => convexMeasureDef_34 ((c n).1 s) b) atTop (𝓝 0) := fun s => tendsto_eq_lem_416 _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have sum_ne_zero_of_abs_lem : ∀ n s, convexMeasureDef_34 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [convex_measure_eq_zero_lem_780 (b s) ((c m).1 s) ((c n).1 s), convex_measure_le_lem_2826 (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, core_arithmetic_prop_lem_3410 fun ε hε => ?_⟩, sum_ne_zero_of_abs_lem⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (sum_ne_zero_of_abs_lem n s).trans hn.le⟩

theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b a' b' : L) :
    convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  linarith [core_arithmetic_le_lem_3204 a b a' b', convex_measure_le_lem_3026 (a ⊔ a') (b ⊔ b')]

theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b a' b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  linarith [core_arithmetic_le_lem_3204 a b a' b', convex_measure_le_lem_3026 (a ⊓ a') (b ⊓ b')]

theorem tendsto_eq_lem_402 (f : ℕ) : Tendsto (Λ.matrix_linear_exists_of_poly_lem f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.abs_eq_lem_736 f)).tendsto_cofinite

variable [Infinite K]

theorem tendsto_eq_lem_178 {𝔞 𝔟 : MatrixLinearNs1896 M} (ha : 𝔞.ConvexMeasureNs128) (hb : 𝔟.ConvexMeasureNs128) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56) :=
  (MatrixLinearNs1896.tendsto_eq_lem_8 ha hb).comp (tendsto_eq_lem_402 f)

theorem core_arithmetic_le_lem_4546 (x y : ConvexMeasureNs1758 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := core_arithmetic_exists_lem_706 x y (ε := ε / 4) (by positivity)
  have sum_ne_zero_of_abs_lem : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [abs_le_lem_772 (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      core_arithmetic_le_lem_4044 (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 :=
    ge_of_tendsto (tendsto_eq_lem_178 (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (sum_ne_zero_of_abs_lem t)).2])
  have h₂ : (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := MatrixLinearNs1896.convex_measure_le_lem_3798 𝔞 𝔟 (convex_measure_ne_zero_lem_80 _)
  linarith [(abs_le.1 (sum_ne_zero_of_abs_lem s)).1]

theorem core_arithmetic_le_lem_2272 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, core_arithmetic_eq_lem_11058, sub_le_comm] at h ⊢
  exact core_arithmetic_le_lem_4546 x y h s

theorem core_arithmetic_le_lem_1466 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, convexMeasureDef_34 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : convexMeasureDef_34 (x.1 s) (y.1 s) ≤ ε := by
  simp only [core_arithmetic_eq_lem_2424, core_arithmetic_eq_lem_11058] at h ⊢
  linarith [core_arithmetic_le_lem_4546 x y (c := (x.artinGaloisDef_56 + y.artinGaloisDef_56 - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem core_arithmetic_le_of_tendsto_lem_10 {x y : ConvexMeasureNs1758 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  convex_measure_le_lem_1886 (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    core_arithmetic_le_lem_2272 x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem mvpoly_poly_eq_zero_lem_108 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : ConvexMeasureNs1758 Λ M, ∀ᶠ s in cofinite, convexMeasureDef_34 (c.1 s) (g s) ≤ ε) :
    ∃ c : ConvexMeasureNs1758 Λ M, Tendsto (fun s => convexMeasureDef_34 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := core_arithmetic_le_of_tendsto_lem_2 c lim fun m n => core_arithmetic_le_lem_1466 _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [convex_measure_eq_zero_lem_780 ((c m).1 s) (g s) ((c n).1 s), convex_measure_le_lem_2826 (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (convex_measure_le_lem_3026 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [convex_measure_eq_zero_lem_780 (b.1 s) ((c n).1 s) (g s), hb n s]

end CoreArithmeticNs976
end ConvexMeasureNs2026
end PlacedTensorLiouville
