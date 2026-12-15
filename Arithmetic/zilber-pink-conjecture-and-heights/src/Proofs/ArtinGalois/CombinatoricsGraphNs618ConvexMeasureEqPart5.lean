module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq394
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodNePrime
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_eq_zero_lem_460 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι) :
    core_arithmetic_prop_lem_1546 s (fun _ : ι => (0 : X)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem combinatorics_graph_prop_of_zmod_lem_10 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, towerBound → Γ α}
    (hU : MatrixLinearNs1134 fun ω α => X α ω) : CombinatoricsGraphNs454 X :=
  ((convex_measure_iff_lem_316 (E := X)).mp hU).2

private theorem convex_measure_eq_lem_5760 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, towerBound → Γ α}
    (hX : MatrixLinearNs1134 fun o α => X α o) (α : σ) : MatrixLinearNs1134 (X α) := by
  exact (convex_measure_iff_lem_316.mp hX).1 α

private theorem combinatorics_graph_eq_lem_170 (h : ConvexMeasureReductionNs L) : ConvexMeasureConeNs14 (0 : h.W.M.F) := by
  have h0 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 h.W (fun _ : towerBound => ())) := convex_measure_eq_lem_3042 ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.convex_measure_prop_lem_88).2.2 0 _ h0
  rwa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at this

private theorem abs_prop_lem_2 (h : ConvexMeasureReductionNs L) : ConvexMeasureConeNs22 {x : h.W.M.F | ConvexMeasureConeNs14 x} where
  zero := combinatorics_graph_eq_lem_170 h
  smul c x hx := (h.toExt.convex_measure_prop_lem_88).2.2 c x hx
  box x hx y hy := (h.toExt.convex_measure_prop_lem_88).2.1 x y hx hy

omit [DecidableEq σ] in
private theorem artin_galois_prop_lem_3038 (h : ConvexMeasureReductionNs L) {Γ : σ → Type} (Z : ∀ α, towerBound → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : ConvexMeasureConeNs14 (coreArithmeticDef_1216 h.W Z t) :=
  (abs_prop_lem_2 h).core_arithmetic_prop_lem_1546 fun j _ => (abs_prop_lem_2 h).smul _ _ (convex_measure_eq_lem_3042 (hL j))

omit [Fintype σ] [DecidableEq σ] in
private theorem schemes_curves_eq_lem_436 {Γ : σ → Type} {E : towerBound → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem IsMvpolyPolyEqPred34 {h : ConvexMeasureReductionNs L} {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α)) (hy : ∀ α, ConvexMeasureConeNs14 (y α) ∧ ConvexMeasureConeNs2 (Z α) (y α)) :
    core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ y = core_arithmetic_prop_lem_1546 Finset.univ (fun α => x α ⊞₂ y α) ∧
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem (x α) ^ 2 ∧
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ y) = ∑ α, tensorLiouvilleDef_126 (x α) (y α) := by
  have hx' : ∀ α, ConvexMeasureConeNs2 (Z α) (x α) ∧ ConvexMeasureConeNs14 (x α) := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, ConvexMeasureConeNs2 (Z α) (y α) ∧ ConvexMeasureConeNs14 (y α) := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, ConvexMeasureConeNs2 (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ ConvexMeasureConeNs14 ((fun _ => (0 : h.W.M.F)) α) :=
    fun α => ⟨(closed_abs_eq_lem_2 (Z α)).1.zero, combinatorics_graph_eq_lem_170 h⟩
  obtain ⟨-, hip, prod_prop_lem⟩ := sum_eq_lem_394 h IsConvexMeasureExistsPred82 hx' hy'
  obtain ⟨hd, -, -⟩ := sum_eq_lem_394 h IsConvexMeasureExistsPred82 hx' h0
  refine ⟨prod_prop_lem, ?_, hip⟩
  rw [convex_measure_eq_zero_lem_460] at hd
  simpa [norm_integral_eq_of_measurable_lem] using hd

variable (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def CombinatoricsGraphNs232.IsZmodZmodEqPred12 (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • (J α).Y (X α)

theorem CombinatoricsGraphNs232.zmod_eq_lem_346 (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : towerBound → (∀ α, convexMeasureDef_696 w.D (q α)) => w.IsZmodZmodEqPred12 J s fun α ω => E ω α) := by
  intro g E hE
  unfold CombinatoricsGraphNs232.IsZmodZmodEqPred12
  rw [abs_eq_lem_178]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (convex_measure_eq_lem_5760 (X := fun α ω => E ω α) hE α)]
  rfl

theorem CombinatoricsGraphNs232.combinatorics_graph_eq_zero_of_zmod_lem_8 (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)}
    (hU : MatrixLinearNs1134 fun ω α => X α ω) : ConvexMeasureConeNs14 (w.IsZmodZmodEqPred12 J s X) :=
  (abs_prop_lem_2 w.toConvexMeasureReductionNs).core_arithmetic_prop_lem_1546 fun α _ => (abs_prop_lem_2 w.toConvexMeasureReductionNs).smul _ _
    ((J α).coreArithmeticDef_824 (X α) (convex_measure_eq_lem_5760 hU α))

theorem CombinatoricsGraphNs232.combinatorics_graph_eq_of_zmod_lem_94 (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)}
    (hU : MatrixLinearNs1134 fun ω α => X α ω) : ConvexMeasureConeNs2 (fun ω α => X α ω) (w.IsZmodZmodEqPred12 J s X) := by
  exact (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α _ => (closed_abs_eq_lem_2 _).1.smul _ _
    (((J α).fix (X α) (convex_measure_eq_lem_5760 hU α)).mono fun ω ω' h => congrFun h α)

theorem CombinatoricsGraphNs232.sum_le_of_zmod_lem_24 (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} (hU : MatrixLinearNs1134 fun ω α => X α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (sumIntegralDef sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : CombinatoricsGraphNs454 X := combinatorics_graph_prop_of_zmod_lem_10 hU
  have hc : ∀ α, ConvexMeasureConeNs14 (s α • (J α).Y (X α)) ∧ ConvexMeasureConeNs2 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨(abs_prop_lem_2 w.toConvexMeasureReductionNs).smul _ _ ((J α).coreArithmeticDef_824 (X α) (convex_measure_eq_lem_5760 hU α)),
      (closed_abs_eq_lem_2 _).1.smul _ _ ((J α).fix (X α) (convex_measure_eq_lem_5760 hU α))⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hI hc hc
  unfold CombinatoricsGraphNs232.IsZmodZmodEqPred12
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J α) (convex_measure_eq_lem_5760 hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [convex_measure_eq_lem_6884, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 ≤ sumIntegralDef sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq core_arithmetic_le_lem_1142
    _ ≤ (s₀ : ℝ) ^ 2 * (sumIntegralDef sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem convex_measure_prop_lem_406 {h : ConvexMeasureReductionNs L} (s : σ → ℝ≥0) :
    ConvexMeasureStruct116 (fun E : towerBound → (∀ α, G α) => coreArithmeticDef_1216 h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (schemes_curves_eq_lem_436 hE.1 α)]
    rfl
  · exact artin_galois_prop_lem_3038 h _ (fun α => schemes_curves_eq_lem_436 hE.1 α) s

private theorem combinatorics_graph_eq_of_disjoint_lem_30 {h : ConvexMeasureReductionNs L} {ι : Type} [DecidableEq ι] (I : ι → Finset CombinatoricsGraphNs16)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → ConvexMeasureNs406 CombinatoricsGraphNs16)
    (hy : ∀ a, (y a).ConvexMeasureNs1992 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, h.W.integral_ne_zero_lem_4⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : ConvexMeasureNs406 CombinatoricsGraphNs16, xa.ConvexMeasureNs1992 (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, by rw [h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]; exact h.W.integral_ne_zero_lem_4⟩
      · exact ⟨(y a).tensorLiouvilleDef_6 (s a), (hy a).tensorLiouvilleDef_6 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem combinatorics_graph_eq_of_zmod_lem_158 {h : ConvexMeasureReductionNs L} (s : σ → ℝ≥0) {E : towerBound → (∀ α, G α)} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticNs3832 h (coreArithmeticDef_1216 h.W (fun α ω => E ω α) s) := by
  classical
  have hI : CombinatoricsGraphNs454 fun α ω => E ω α := combinatorics_graph_prop_of_zmod_lem_10 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => schemes_curves_eq_lem_436 hE.1 α
  have hy : ∀ α, (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g fun ω => E ω α))).ConvexMeasureNs1992 (I α) :=
    fun α => ConvexMeasureNs406.convex_measure_eq_lem_6660 (convex_measure_iff_lem_274.mp (h_lin_indep_not_hyp α))
  obtain ⟨x, hx, hF⟩ := combinatorics_graph_eq_of_disjoint_lem_30 (h := h) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • coreArithmeticDef_1216 h.W (fun α ω => E ω α) s =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • h.W.F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g fun ω => E ω α))) := by
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (hL α)]
    rfl
  have hP : x.CombinatoricsGraphNs34 := ⟨_, hx⟩
  have hx' : h.W.F x = g • coreArithmeticDef_1216 h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : ConvexMeasureNs1526 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.convex_measure_eq_zero_lem_816 (g⁻¹) hP, ← h.W.convex_measure_eq_lem_14, hx', inv_smul_smul]

private theorem combinatorics_graph_eq_lem_3104 {h : ConvexMeasureReductionNs L} {Γ Δ : Type} {X : towerBound → Γ} {Y : towerBound → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • IsMvpolyPolyIdealEqZeroPred12 h.W X ⊞₂ (t + r) • IsMvpolyPolyIdealEqZeroPred12 h.W Y = t • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 X Y) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 h.W Y := by
  haveI : h.W.IsDense := h.toExt.artin_galois_eq_lem_1964
  have hX : Loc X := hi.1
  have hY : Loc Y := hi.2.1
  have hN : ConvexMeasureConeNs14 (t • IsMvpolyPolyIdealEqZeroPred12 h.W X) := (abs_prop_lem_2 h).smul _ _ (convex_measure_eq_lem_3042 hX)
  rw [← convex_measure_mem_lem_142, (convex_measure_eq_lem_3186 hi hN ((closed_abs_eq_lem_2 X).1.smul _ _ (convex_measure_eq_lem_6708 hX))
    ((closed_abs_eq_lem_2 Y).1.smul _ _ (convex_measure_eq_lem_6708 hY)) ((closed_abs_eq_lem_2 Y).1.smul _ _ (convex_measure_eq_lem_6708 hY))).2, ← convex_measure_eq_lem_5054,
    ← (convex_measure_eq_zero_lem_1022 hi).1]

private theorem combinatorics_graph_eq_of_zmod_lem_38 {h : ConvexMeasureReductionNs L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : towerBound → (∀ α, G α)} (hV : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V E')) :
    coreArithmeticDef_1216 h.W (fun α ω => V ω α) s ⊞₂ s₀ • IsMvpolyPolyIdealEqZeroPred12 h.W E' =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.artin_galois_eq_lem_1964
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E' := MatrixLinearNs1134.snd hV
  have h_eq_hyp_7068 : ∀ α, Loc fun ω => E' ω α := fun α => schemes_curves_eq_lem_436 h_exp_le_hyp_114.1 α
  have h_step_hyp_53104 : ∀ α, Loc fun ω => V ω α := fun α => schemes_curves_eq_lem_436 (MatrixLinearNs1134.computable_eq_lem_10 hV).1 α
  have h_step_hyp_33742 : CombinatoricsGraphNs454 fun α ω => E' ω α := ((convex_measure_iff_lem_316 (E := fun α ω => E' ω α)).mp h_exp_le_hyp_114).2
  have h1 : coreArithmeticDef_1216 h.W (fun α ω => E' ω α) 1 = IsMvpolyPolyIdealEqZeroPred12 h.W E' := zmod_exists_lem_20 h.W h_step_hyp_33742 h_eq_hyp_7068
  have hF : s₀ • IsMvpolyPolyIdealEqZeroPred12 h.W E' = core_arithmetic_prop_lem_1546 Finset.univ fun α => s₀ • IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω => E' ω α) := by
    rw [← h1]
    unfold coreArithmeticDef_1216
    rw [convex_measure_eq_lem_336]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : MatrixLinearNs1134 fun ω α => (V ω α, E' ω α) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV e
  have hIP : CombinatoricsGraphNs454 fun α ω => (V ω α, E' ω α) :=
    ((convex_measure_iff_lem_316 (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, ConvexMeasureConeNs2 (fun ω => (V ω α, E' ω α)) (s α • IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω => V ω α)) ∧
      ConvexMeasureConeNs14 (s α • IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω => V ω α)) := fun α =>
    ⟨(closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (h_step_hyp_53104 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (abs_prop_lem_2 h).smul _ _ (convex_measure_eq_lem_3042 (h_step_hyp_53104 α))⟩
  have hx' : ∀ α, ConvexMeasureConeNs2 (fun ω => (V ω α, E' ω α)) (s₀ • IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω => E' ω α)) ∧
      ConvexMeasureConeNs14 (s₀ • IsMvpolyPolyIdealEqZeroPred12 h.W (fun ω => E' ω α)) := fun α =>
    ⟨(closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (h_eq_hyp_7068 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (abs_prop_lem_2 h).smul _ _ (convex_measure_eq_lem_3042 (h_eq_hyp_7068 α))⟩
  obtain ⟨-, -, hb⟩ := sum_eq_lem_394 h hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (MatrixLinearNs1134.mvpoly_poly_val_le_lem hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := combinatorics_graph_eq_lem_3104 (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem zmod_eq_lem_122 {h : ConvexMeasureReductionNs L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : towerBound → (∀ α, G α) => coreArithmeticDef_1216 h.W (fun α ω => E ω α) s) (fun E => s₀ • IsMvpolyPolyIdealEqZeroPred12 h.W E) := by
  intro E E' hE
  have hD : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := MatrixLinearNs1134.matrix_linear_eq_lem_2346 hE id
  refine (combinatorics_graph_eq_of_zmod_lem_38 hs hD).trans (Eq.trans ?_ (combinatorics_graph_eq_of_zmod_lem_38 hs hE).symm)
  refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun α => ?_)
  have f1 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (mvpoly_poly_eq_lem_28 (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun ω => E ω α) fun ω => E' ω α) (mvpoly_poly_eq_lem_28 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [convex_measure_eq_lem_5488 f1 f2]

end AnalyticZeroFree.Field.Quantitative
