module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618SumEq394
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart25
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Add

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_eq_zero_lem_460 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι) :
    core_arithmetic_prop_lem_1546 s (fun _ : ι => (0 : X)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem combinatorics_graph_prop_of_zmod_lem_10 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, towerBound → ZMod (q α)}
    (hU : MatrixLinearNs1134 fun ω α => X α ω) : CombinatoricsGraphNs454 X := by
  refine ⟨fun α => (convex_measure_prop_of_zmod_lem_206 hU α).1, fun c => ?_⟩
  have h1 : card_abs_prod_le_lem (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, card_abs_prod_le_lem (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(convex_measure_prop_of_zmod_lem_206 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem abs_eq_zero_lem_408 (A : MatrixLinearNs110) : ConvexMeasureConeNs22 {x : A.M.F | x.integrable_integral_eq_of_tendsto_lem = 0} where
  zero := FilteredRingGrading.convex_measure_eq_zero_lem_854
  smul c x hx := by
    show (c • x).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.integral_le_lem_12, show x.integrable_integral_eq_of_tendsto_lem = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, show x.integrable_integral_eq_of_tendsto_lem = 0 from hx, show y.integrable_integral_eq_of_tendsto_lem = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem combinatorics_graph_eq_zero_lem_382 (A : MatrixLinearNs110) {Γ : σ → Type} (Z : ∀ α, towerBound → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (coreArithmeticDef_1216 A.toConvexMeasureNs210 Z t).integrable_integral_eq_of_tendsto_lem = 0 :=
  (abs_eq_zero_lem_408 A).core_arithmetic_prop_lem_1546 fun j _ => (abs_eq_zero_lem_408 A).smul _ _ (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem schemes_curves_eq_lem_436 {Γ : σ → Type} {E : towerBound → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem IsMvpolyPolyEqPred34 {A : MatrixLinearNs110} {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z α) (x α)) (hy : ∀ α, (y α).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z α) (y α)) :
    core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ y = core_arithmetic_prop_lem_1546 Finset.univ (fun α => x α ⊞₂ y α) ∧
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem (x α) ^ 2 ∧
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ y) = ∑ α, tensorLiouvilleDef_126 (x α) (y α) := by
  have hx' : ∀ α, ConvexMeasureConeNs2 (Z α) (x α) ∧ (x α).integrable_integral_eq_of_tendsto_lem = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, ConvexMeasureConeNs2 (Z α) (y α) ∧ (y α).integrable_integral_eq_of_tendsto_lem = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, ConvexMeasureConeNs2 (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun α => ⟨(closed_abs_eq_lem_2 (Z α)).1.zero, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩
  obtain ⟨-, hip, prod_prop_lem⟩ := sum_eq_lem_394 A IsConvexMeasureExistsPred82 hx' hy'
  obtain ⟨hd, -, -⟩ := sum_eq_lem_394 A IsConvexMeasureExistsPred82 hx' h0
  refine ⟨prod_prop_lem, ?_, hip⟩
  rw [convex_measure_eq_zero_lem_460] at hd
  simpa [norm_integral_eq_of_measurable_lem] using hd

theorem combinatorics_graph_eq_lem_2416 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, towerBound → Γ α}
    {B : ∀ α, towerBound → Δ α} (hA : MatrixLinearNs1134 fun ω α => A α ω) (hB : ∀ α, IsConvexMeasureEqPred184 (B α) (A α)) (h_ne_zero_hyp_2002 : ∀ α, MatrixLinearNs1134 (B α)) :
    MatrixLinearNs1134 fun ω α => B α ω := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 (convex_measure_iff_lem_316.mp hA).2
  have h_step_hyp_38314 : ∀ α, DependsOn (convex_measure_eq_lem_1760 g (B α)) (I α : Set CombinatoricsGraphNs16) := fun α =>
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 (h_lin_indep_not_hyp α) fun ω ω' h => hB α _ _ h
  have hI : CombinatoricsGraphNs454 fun α => convex_measure_eq_lem_1760 g (B α) := CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h_step_hyp_38314 hd
  have hU : MatrixLinearNs1134 fun ω α => convex_measure_eq_lem_1760 g (B α) ω := convex_measure_iff_lem_316.mpr ⟨fun α => (h_ne_zero_hyp_2002 α).convex_measure_eq_lem_1760 g, hI⟩
  have hU' := hU.convex_measure_eq_lem_1760 g⁻¹
  convert hU' using 1
  funext ω α
  simp [convex_measure_eq_lem_1760, Equiv.Perm.inv_def]

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def CombinatoricsGraphNs232.IsZmodZmodEqPred12 (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, towerBound → ZMod (q α)) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • (J α).Y (X α)

theorem CombinatoricsGraphNs232.zmod_eq_lem_346 (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : towerBound → (∀ α, ZMod (q α)) => w.IsZmodZmodEqPred12 J s fun α ω => E ω α) := by
  intro g E hE
  unfold CombinatoricsGraphNs232.IsZmodZmodEqPred12
  rw [abs_eq_lem_178]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (convex_measure_prop_of_zmod_lem_206 (X := fun α ω => E ω α) hE α)]
  rfl

theorem CombinatoricsGraphNs232.combinatorics_graph_eq_zero_of_zmod_lem_8 (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, towerBound → ZMod (q α)}
    (hU : MatrixLinearNs1134 fun ω α => X α ω) : (w.IsZmodZmodEqPred12 J s X).integrable_integral_eq_of_tendsto_lem = 0 := by
  exact w.artin_galois_eq_zero_lem_582 Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (convex_measure_prop_of_zmod_lem_206 hU α)

theorem CombinatoricsGraphNs232.combinatorics_graph_eq_of_zmod_lem_94 (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, towerBound → ZMod (q α)}
    (hU : MatrixLinearNs1134 fun ω α => X α ω) : ConvexMeasureConeNs2 (fun ω α => X α ω) (w.IsZmodZmodEqPred12 J s X) := by
  exact (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α _ => (closed_abs_eq_lem_2 _).1.smul _ _
    (((J α).fix (X α) (convex_measure_prop_of_zmod_lem_206 hU α)).mono fun ω ω' h => congrFun h α)

theorem CombinatoricsGraphNs232.sum_le_of_zmod_lem_24 (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, towerBound → ZMod (q α)} (hU : MatrixLinearNs1134 fun ω α => X α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (sumIntegralDef sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : CombinatoricsGraphNs454 X := combinatorics_graph_prop_of_zmod_lem_10 hU
  have hc : ∀ α, (s α • (J α).Y (X α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [FilteredRingGrading.integral_le_lem_12, (J α).mean (X α) (convex_measure_prop_of_zmod_lem_206 hU α), mul_zero],
      (closed_abs_eq_lem_2 _).1.smul _ _ ((J α).fix (X α) (convex_measure_prop_of_zmod_lem_206 hU α))⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hc hc
  unfold CombinatoricsGraphNs232.IsZmodZmodEqPred12
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J α) (convex_measure_prop_of_zmod_lem_206 hU α))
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

theorem convex_measure_prop_lem_406 {A : MatrixLinearNs110} (s : σ → ℝ≥0) :
    ConvexMeasureStruct116 (fun E : towerBound → (∀ α, ZMod (q α)) => coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (schemes_curves_eq_lem_436 hE.1 α)]
    rfl
  · exact convex_measure_mem_lem_406 A.prod (combinatorics_graph_eq_zero_lem_382 A _ (fun α => schemes_curves_eq_lem_436 hE.1 α) s)

private theorem combinatorics_graph_eq_of_disjoint_lem_30 {A : MatrixLinearNs110} {ι : Type} [DecidableEq ι] (I : ι → Finset CombinatoricsGraphNs16)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → ConvexMeasureNs406 CombinatoricsGraphNs16)
    (hy : ∀ a, (y a).ConvexMeasureNs1992 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, A.toConvexMeasureNs210.integral_ne_zero_lem_4⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : ConvexMeasureNs406 CombinatoricsGraphNs16, xa.ConvexMeasureNs1992 (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, by rw [h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]; exact A.toConvexMeasureNs210.integral_ne_zero_lem_4⟩
      · exact ⟨(y a).tensorLiouvilleDef_6 (s a), (hy a).tensorLiouvilleDef_6 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.toConvexMeasureNs210.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.toConvexMeasureNs210.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem combinatorics_graph_eq_of_zmod_lem_158 {A : MatrixLinearNs110} (s : σ → ℝ≥0) {E : towerBound → (∀ α, ZMod (q α))} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticNs3832 A (coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => E ω α) s) := by
  classical
  have hI : CombinatoricsGraphNs454 fun α ω => E ω α := combinatorics_graph_prop_of_zmod_lem_10 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => schemes_curves_eq_lem_436 hE.1 α
  have hy : ∀ α, (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g fun ω => E ω α))).ConvexMeasureNs1992 (I α) :=
    fun α => ConvexMeasureNs406.convex_measure_eq_lem_6660 (convex_measure_iff_lem_274.mp (h_lin_indep_not_hyp α))
  obtain ⟨x, hx, hF⟩ := combinatorics_graph_eq_of_disjoint_lem_30 (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => E ω α) s =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • A.F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g fun ω => E ω α))) := by
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [smul_comm g (s α), convex_measure_eq_lem_5350 g (hL α)]
    rfl
  have hP : x.CombinatoricsGraphNs34 := ⟨_, hx⟩
  have hx' : A.F x = g • coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : ConvexMeasureNs1526 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.toConvexMeasureNs210.convex_measure_eq_zero_lem_816 (g⁻¹) hP, ← A.toConvexMeasureNs210.convex_measure_eq_lem_14, hx', inv_smul_smul]

private theorem combinatorics_graph_eq_lem_3104 {A : MatrixLinearNs110} {Γ Δ : Type} {X : towerBound → Γ} {Y : towerBound → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X ⊞₂ (t + r) • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Y =
      t • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X Y) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : ConvexMeasureConeNs14 (t • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X) :=
    convex_measure_mem_lem_406 A.prod ((abs_eq_zero_lem_408 A).smul _ _ (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hX)).1)
  rw [← convex_measure_mem_lem_142, (convex_measure_eq_lem_3186 h hN ((closed_abs_eq_lem_2 X).1.smul _ _ (convex_measure_eq_lem_6708 hX))
    ((closed_abs_eq_lem_2 Y).1.smul _ _ (convex_measure_eq_lem_6708 hY)) ((closed_abs_eq_lem_2 Y).1.smul _ _ (convex_measure_eq_lem_6708 hY))).2, ← convex_measure_eq_lem_5054,
    ← (convex_measure_eq_zero_lem_1022 h).1]

private theorem combinatorics_graph_eq_of_zmod_lem_38 {A : MatrixLinearNs110} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : towerBound → (∀ α, ZMod (q α))} (hV : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V E')) :
    coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => V ω α) s ⊞₂ s₀ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E' =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => E' ω α) := by
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E' := MatrixLinearNs1134.snd hV
  have h_eq_hyp_7068 : ∀ α, Loc fun ω => E' ω α := fun α => schemes_curves_eq_lem_436 h_exp_le_hyp_114.1 α
  have h_step_hyp_53104 : ∀ α, Loc fun ω => V ω α := fun α => schemes_curves_eq_lem_436 (MatrixLinearNs1134.computable_eq_lem_10 hV).1 α
  have h_step_hyp_33742 : CombinatoricsGraphNs454 fun α ω => E' ω α := ((convex_measure_iff_lem_316 (E := fun α ω => E' ω α)).mp h_exp_le_hyp_114).2
  have h1 : coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => E' ω α) 1 = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E' := zmod_exists_lem_20 A.toConvexMeasureNs210 h_step_hyp_33742 h_eq_hyp_7068
  have hF : s₀ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E' =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => s₀ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => E' ω α) := by
    rw [← h1]
    unfold coreArithmeticDef_1216
    rw [convex_measure_eq_lem_336]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : MatrixLinearNs1134 fun ω α => (V ω α, E' ω α) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV e
  have hIP : CombinatoricsGraphNs454 fun α ω => (V ω α, E' ω α) :=
    ((convex_measure_iff_lem_316 (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, ConvexMeasureConeNs2 (fun ω => (V ω α, E' ω α)) (s α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => V ω α)) ∧
      (s α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => V ω α)).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨(closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (h_step_hyp_53104 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (abs_eq_zero_lem_408 A).smul _ _ (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_step_hyp_53104 α))).1⟩
  have hx' : ∀ α, ConvexMeasureConeNs2 (fun ω => (V ω α, E' ω α)) (s₀ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => E' ω α)) ∧
      (s₀ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => E' ω α)).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨(closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (h_eq_hyp_7068 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (abs_eq_zero_lem_408 A).smul _ _ (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_eq_hyp_7068 α))).1⟩
  obtain ⟨-, -, hb⟩ := sum_eq_lem_394 A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (MatrixLinearNs1134.mvpoly_poly_val_le_lem hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := combinatorics_graph_eq_lem_3104 (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem zmod_eq_lem_122 {A : MatrixLinearNs110} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : towerBound → (∀ α, ZMod (q α)) => coreArithmeticDef_1216 A.toConvexMeasureNs210 (fun α ω => E ω α) s)
      (fun E => s₀ • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E) := by
  intro E E' h
  have hD : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h id
  refine (combinatorics_graph_eq_of_zmod_lem_38 hs hD).trans (Eq.trans ?_ (combinatorics_graph_eq_of_zmod_lem_38 hs h).symm)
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

end AnalyticZeroFree
