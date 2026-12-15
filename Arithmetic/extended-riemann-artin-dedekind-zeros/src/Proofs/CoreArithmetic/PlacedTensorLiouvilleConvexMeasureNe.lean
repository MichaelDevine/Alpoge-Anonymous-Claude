module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearExpansionPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs976
open ConvexMeasureNs2062
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}
private theorem convex_measure_ne_zero_lem_80 (s : OnePoint K) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [IsConvexMeasureExistsPred2]

theorem core_arithmetic_exists_lem_958 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [MatrixLinearNs1896.at]
  rw [𝔟.matrix_eq_lem_2380 Λ _ (convex_measure_ne_zero_lem_80 _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [IsConvexMeasureExistsPred2, ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem core_arithmetic_prop_lem_1156 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε) :
    MatrixLinearExpansionNs Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h.1, fun s => by rw [core_arithmetic_exists_lem_958]; exact h.2 s⟩

theorem core_arithmetic_exists_lem_1316 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : MatrixLinearExpansionNs Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, MatrixLinearExpansionNs Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, h_step_hyp_984⟩ := ih; exact ⟨_, core_arithmetic_prop_lem_1156 h_step_hyp_984⟩

theorem core_arithmetic_exists_lem_706 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, MatrixLinearExpansionNs Λ x.1 f 𝔞 ε ∧ MatrixLinearExpansionNs Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨h_step_hyp_23402, ha'⟩, ⟨h_step_hyp_22880, hb'⟩⟩ :=
    And.intro (core_arithmetic_exists_lem_1316 ha (le_max_left f g)) (core_arithmetic_exists_lem_1316 hb (le_max_right f g))
  exact ⟨_, h_step_hyp_23402, h_step_hyp_22880, ha', hb'⟩

theorem core_arithmetic_eq_lem_20372 (𝔟 : MatrixLinearNs1896 M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.artinGaloisDef_56 := 𝔟.convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 _)
theorem core_arithmetic_eq_lem_11058 (x : ConvexMeasureNs1758 Λ M) (s : OnePoint K) : val (x.1 s) = x.artinGaloisDef_56 := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((abs_le_lem_772 (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((abs_le_lem_772 (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [core_arithmetic_eq_lem_20372] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem core_arithmetic_prop_lem_3410 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : ConvexMeasureNs1758 Λ M, ∀ s, convexMeasureDef_34 (g s) (c.1 s) ≤ ε) :
    IsConvexMeasureExistsPred124 Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, h_eq_hyp_258⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, h_eq_hyp_258.1, fun s => (convex_measure_eq_zero_lem_780 _ (c.1 s) _).trans (by linarith [hc s, h_eq_hyp_258.2 s])⟩
theorem core_arithmetic_le_of_tendsto_lem_2 (c : ℕ → ConvexMeasureNs1758 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, convexMeasureDef_34 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : ConvexMeasureNs1758 Λ M, ∀ n s, convexMeasureDef_34 (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => tendsto_eq_lem_416 (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, convexMeasureDef_34 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (convex_measure_eq_zero_lem_780 (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [convex_measure_le_lem_2826 (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, core_arithmetic_prop_lem_3410 fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b a' b' : L) :
    convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  linarith [core_arithmetic_le_lem_3204 a b a' b', convex_measure_le_lem_3026 (a ⊔ a') (b ⊔ b')]
theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a b a' b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  linarith [core_arithmetic_le_lem_3204 a b a' b', convex_measure_le_lem_3026 (a ⊓ a') (b ⊓ b')]

theorem tendsto_eq_lem_402 (f : ℕ) : Tendsto (Λ.matrix_linear_exists_of_poly_lem f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem tendsto_eq_lem_178 {𝔞 𝔟 : MatrixLinearNs1896 M} (ha : 𝔞.ConvexMeasureNs128) (hb : 𝔟.ConvexMeasureNs128) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56) :=
  (MatrixLinearNs1896.tendsto_eq_lem_8 ha hb).comp (tendsto_eq_lem_402 f)

theorem core_arithmetic_le_lem_4546 (x y : ConvexMeasureNs1758 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := core_arithmetic_exists_lem_706 x y (show 0 < ε / 4 by positivity)
  have sum_ne_zero_of_abs_lem : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (abs_le_lem_772 _ _).trans ((core_arithmetic_le_lem_4044 _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 := ge_of_tendsto (tendsto_eq_lem_178 (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (sum_ne_zero_of_abs_lem t)).2])
  have hs : (𝔞.convex_measure_prop_lem_8 𝔟).artinGaloisDef_56 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := MatrixLinearNs1896.convex_measure_le_lem_3798 𝔞 𝔟 (convex_measure_ne_zero_lem_80 _)
  linarith [(abs_le.1 (sum_ne_zero_of_abs_lem s)).1]

theorem core_arithmetic_le_lem_2272 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.artinGaloisDef_56 - val (x.1 t ⊓ y.1 t) := fun t => by rw [ConvexMeasureNs2062.rel, core_arithmetic_eq_lem_11058]
  have := core_arithmetic_le_lem_4546 x y (c := x.artinGaloisDef_56 - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem core_arithmetic_le_lem_1466 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, convexMeasureDef_34 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : convexMeasureDef_34 (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, convexMeasureDef_34 (x.1 t) (y.1 t) = x.artinGaloisDef_56 + y.artinGaloisDef_56 - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [core_arithmetic_eq_lem_2424, core_arithmetic_eq_lem_11058, core_arithmetic_eq_lem_11058]
  have := core_arithmetic_le_lem_4546 x y (c := (x.artinGaloisDef_56 + y.artinGaloisDef_56 - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem core_arithmetic_le_of_tendsto_lem_10 {x y : ConvexMeasureNs1758 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  convex_measure_le_lem_1886 (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    core_arithmetic_le_lem_2272 x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem mvpoly_poly_eq_zero_lem_108 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : ConvexMeasureNs1758 Λ M, ∀ᶠ s in cofinite, convexMeasureDef_34 (c.1 s) (g s) ≤ ε) :
    ∃ c : ConvexMeasureNs1758 Λ M, Tendsto (fun s => convexMeasureDef_34 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := core_arithmetic_le_of_tendsto_lem_2 c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact core_arithmetic_le_lem_1466 _ _ (((hc m).and (hc n)).mono fun t ht =>
      (convex_measure_eq_zero_lem_780 _ (g t) _).trans (by rw [convex_measure_le_lem_2826 (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (convex_measure_le_lem_3026 _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : convexMeasureDef_34 (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [convex_measure_eq_zero_lem_780 (b.1 s) ((c n).1 s) (g s)]

end CoreArithmeticNs976
end ConvexMeasureNs2026
end PlacedTensorLiouville
