module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod26
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConeAbsLe1556

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime]

section h_step_hyp_25340
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem convex_measure_eq_zero_lem_398 (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ γ' = primeIntegralPrimeDef p γ' γ := by
  simp only [primeIntegralPrimeDef, mul_comm]

theorem sum_eq_zero_lem_12 (γ : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ 0 = 0 := by
  simp [primeIntegralPrimeDef]

theorem sum_mem_lem_178 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ)
    (hf : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i)) : primeIntegralPrimeDef p γ (∑ i ∈ s, f i) = ∑ i ∈ s, primeIntegralPrimeDef p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_eq_zero_lem_12]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, convex_measure_eq_lem_2398 hf.1.1 (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 hf.2).1 hγ.1, ih hf.2]

abbrev absDef_114 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • convexMeasureDef_566 η l

omit [Fact p.Prime] in
theorem convex_measure_le_lem_104 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.sum_le_lem_8, h.val_fld_1200]

theorem convex_measure_le_lem_2884 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) :
    primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) = lo η l ^ 2 * absDef_16 η := by
  have matrix_linear_eq_of_inj_lem_20 : 0 ≤ lo η l := le_trans (by linarith [h.sum_le_lem_8]) (convex_measure_le_lem_104 h)
  have e : ∀ μ, (absDef_114 η l μ : ℝ) * absDef_114 η l μ = lo η l ^ 2 * (convexMeasureDef_566 η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ, Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20, sq]
  simp only [primeIntegralPrimeDef, e, MeasureTheory.integral_const_mul, h.integral_eq_lem_82.1]

theorem sum_eq_zero_lem_238 {l' : ℝ} (h : polynomial_rings_prop_lem_12 η l ≤ lo η l') : primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l') = 0 := by
  have e : ∀ μ, (absDef_114 η l μ : ℝ) * absDef_114 η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l
    · have : μ ∉ coreArithmeticDef_804 η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [convexMeasureDef_566, this]
    · simp [convexMeasureDef_566, hμ]
  unfold primeIntegralPrimeDef
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem sum_mem_lem_1150 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) :
    primeIntegralPrimeDef p (∑ l ∈ Λ, absDef_114 η l) (∑ l ∈ Λ, absDef_114 η l) =
      ∑ l ∈ Λ, primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) := by
  have pf : ∀ l ∈ Λ, CombinatoricsGraphNs812 p (absDef_114 η l) := fun l hl => (measurable_subset_lem (hI l hl)).smul _
  rw [sum_mem_lem_178 (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [convex_measure_eq_zero_lem_398, sum_mem_lem_178 (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [convex_measure_eq_zero_lem_398]
    exact sum_eq_zero_lem_238 (h.lin_indep_submodule_disjoint_exists_lem l' hl' l hl lt)
  · exact sum_eq_zero_lem_238 (h.lin_indep_submodule_disjoint_exists_lem l hl l' hl' lt)

theorem convex_measure_le_lem_3194 {U : Set ℝ} (h : coreArithmeticDef_804 η l ⊆ U) : absDef_114 η l ≤ artinGaloisDef_1432 U := by
  intro μ
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · simp [convexMeasureDef_566, artinGaloisDef_1432, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [convexMeasureDef_566, hμ]

theorem convex_measure_le_lem_2004 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) {t : ℝ} (ht : 0 < t) (core_arithmetic_eq_lem_1284 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * absDef_16 η) ≤ 4 * t * primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) ∧
      2 * (η * l) ^ 2 * absDef_16 η ≤ 8 * t * primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) := by
  rw [convex_measure_le_lem_2884 h]
  have val_fld_3528 := h.val_fld_3528
  have val_fld_1200 := h.val_fld_1200
  have sqrtNormIntegralDef := h.sum_le_lem_8
  have hw : 2 * η / 3 ≤ absDef_16 η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold absDef_16
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have h_le_hyp_2028 : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη val_fld_3528.le
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * absDef_16 η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * absDef_16 η) * (2 * L ^ 2) * (2 * absDef_16 η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * absDef_16 η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this polynomial_rings_lt_lem_158]
end h_step_hyp_25340

variable {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem convex_measure_eq_lem_4402 {ℒ : Set W.M.F} (h : CoreArithmeticNs488 ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.convex_measure_eq_lem_18 ha hb (h.box _ hc _ hd), ← h.convex_measure_eq_lem_18 hb hc hd, convex_measure_eq_lem_5090 b c, h.convex_measure_eq_lem_18 hc hb hd,
    ← h.convex_measure_eq_lem_18 ha hc (h.box _ hb _ hd)]

theorem core_arithmetic_mem_lem_204 {A B : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
    (∀ {γ j}, CombinatoricsGraphNs812 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, CombinatoricsGraphNs812 p γ → CombinatoricsGraphNs812 p γ' → j ≤ n → j' ≤ n →
      tensorLiouvilleDef_126 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : MatrixLinearNs1134 fun ω α => ![A, B] α ω := by
    convert hE.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, matrix_linear_eq_zero_lem_1342⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    matrix_linear_eq_zero_lem_1342 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem convex_measure_eq_of_zmod_lem_572 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨core_arithmetic_mem_lem_1174, h_eq_hyp_9048, -⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := core_arithmetic_mem_lem_204 S hE
  rw [S.convex_measure_eq_lem_5582 hγ hγ' hj core_arithmetic_mem_lem_1174, S.convex_measure_eq_lem_5582 hγ hγ' hj' h_eq_hyp_9048]
  exact convex_measure_eq_lem_4402 flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem convex_measure_le_of_zmod_lem_28 (hγ : CombinatoricsGraphNs812 p γ) {j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    {u : W.M.F} (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 u (S.G γ n j E) := by
  rw [convex_measure_eq_lem_500]
  exact convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_prop_lem_922 hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : towerBound → ZMod (p ^ (m + 1))}

abbrev zmodZmodDef_140 (γ : ℝ → ℝ≥0) (X Y : towerBound → ZMod (p ^ (m + 1))) : OnePoint (AlgClosureLoc6 p) → W.M.F :=
  zmodZmodDef_26 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev zmodZmodDef_114 (γ : ℝ → ℝ≥0) (X Y : towerBound → ZMod (p ^ (m + 1))) : OnePoint (AlgClosureLoc6 p) → W.M.F :=
  zmodZmodDef_190 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev zmodDef_286 (γ : ℝ → ℝ≥0) (X Y : towerBound → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  zmodZmodDef_252 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y))
include hE

omit [W.IsDense] in
private theorem zmod_eq_lem_710 (c : ℕ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using CoreArithmeticNs2898.core_arithmetic_eq_lem_11714 hE 1 c

omit [W.IsDense] in
theorem convex_measure_eq_lem_792 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω + Y ω) Y) := by
  simpa using zmod_eq_lem_710 hE 1

theorem convex_measure_eq_lem_740 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (v) :
    zmodZmodDef_140 S (γ + γ') X Y v = zmodZmodDef_140 S γ X Y v ⊞₂ zmodZmodDef_140 S γ' X Y v := by
  obtain ⟨h_step_hyp_17554, h_step_hyp_18576, -⟩ := convex_measure_iff_lem_102.1 hE
  simp only [zmodZmodDef_140, zmodZmodDef_26]
  rw [convex_measure_eq_of_zmod_lem_572 S hγ hγ' le_rfl m.le_succ (convex_measure_eq_lem_792 hE), S.convex_measure_eq_lem_5582 hγ hγ' le_rfl h_step_hyp_17554,
    S.convex_measure_eq_lem_5582 hγ hγ' le_rfl h_step_hyp_18576, core_arithmetic_eq_lem_24418]

theorem convex_measure_eq_lem_5258 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (v) :
    zmodZmodDef_114 S (γ + γ') X Y v = zmodZmodDef_114 S γ X Y v ⊞₂ zmodZmodDef_114 S γ' X Y v := by
  obtain ⟨-, h_step_hyp_18576, -⟩ := convex_measure_iff_lem_102.1 hE
  simp only [zmodZmodDef_114, zmodZmodDef_190]
  rw [convex_measure_eq_of_zmod_lem_572 S hγ hγ' le_rfl m.le_succ hE,
    S.convex_measure_eq_lem_5582 hγ hγ' le_rfl (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)).1, S.convex_measure_eq_lem_5582 hγ hγ' le_rfl h_step_hyp_18576, core_arithmetic_eq_lem_24418]

omit [W.IsDense] in
theorem convex_measure_prop_lem_312 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, MatrixLinearNs1134 E → IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (zmodZmodDef_140 S γ X Y v) ∧ P (zmodZmodDef_114 S γ X Y v) := by
  obtain ⟨h_step_hyp_17554, h_step_hyp_18576, -⟩ := convex_measure_iff_lem_102.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y h_step_hyp_18576 fun _ _ e => congrArg Prod.snd e
  have tX := top X h_step_hyp_17554 fun _ _ e => congrArg Prod.fst e
  have artinGaloisDef_682 := top Y h_step_hyp_18576 fun _ _ e => congrArg Prod.snd e
  have coeffSumDef_6 := top _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)).1 fun _ _ e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨core_arithmetic_lt_lem_372 tX (box _ _ coeffSumDef_6 low) artinGaloisDef_682 v, core_arithmetic_lt_lem_372 (box _ _ tX low) coeffSumDef_6 artinGaloisDef_682 v⟩

theorem convex_measure_le_lem_778 (hγ : CombinatoricsGraphNs812 p γ) (v) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Y) (zmodZmodDef_140 S γ X Y v) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Y) (zmodZmodDef_114 S γ X Y v) :=
  convex_measure_prop_lem_312 S hE (P := fun x => ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Y) x) (fun _ _ hx hy => (closed_abs_eq_lem_2 _).1.box _ hx _ hy)
    (fun _ hj _ h_exp_le_hyp_114 f => ((S.convex_measure_le_lem_3974 hγ hj).eqv.polynomial_rings_exists_lem h_exp_le_hyp_114).mono f) v

theorem convex_measure_le_lem_2716 (hγ : CombinatoricsGraphNs812 p γ) {u : W.M.F} (hu : ConvexMeasureNs956 u) (v) :
    0 ≤ tensorLiouvilleDef_126 u (zmodZmodDef_140 S γ X Y v) ∧ 0 ≤ tensorLiouvilleDef_126 u (zmodZmodDef_114 S γ X Y v) :=
  convex_measure_prop_lem_312 S hE (P := fun x => 0 ≤ tensorLiouvilleDef_126 u x)
    (fun _ _ hx hy => (closed_abs_le_lem_2 u).1.box _ hx _ hy)
    (fun _ hj _ h_exp_le_hyp_114 _ => convex_measure_le_of_zmod_lem_28 S hγ hj h_exp_le_hyp_114 hu) v

theorem convex_measure_le_lem_2878 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (le : γ ≤ γ') :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S γ X Y)) ^ 2 ≤
      tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S γ X Y)) (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S γ' X Y)) ∧
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S γ X Y)) ^ 2 ≤
      tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S γ X Y)) (submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S γ' X Y)) := by
  have hd := hγ'.core_arithmetic_prop_lem_12 hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨core_arithmetic_le_lem_2974 p (r := zmodZmodDef_140 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    core_arithmetic_le_lem_2974 p (r := zmodZmodDef_114 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← convex_measure_eq_lem_740 S hE hγ hd, sum]
  · rw [convex_measure_eq_lem_500]
    exact (convex_measure_le_lem_2716 S hE hd ((core_arithmetic_prop_of_prime_lem_54 (fun v _ => (convex_measure_le_lem_778 S hE hγ v).1) s).convex_measure_eq_lem_7594 hE.1) v).1
  · rw [← convex_measure_eq_lem_5258 S hE hγ hd, sum]
  · rw [convex_measure_eq_lem_500]
    exact (convex_measure_le_lem_2716 S hE hd ((core_arithmetic_prop_of_prime_lem_54 (fun v _ => (convex_measure_le_lem_778 S hE hγ v).2) s).convex_measure_eq_lem_7594 hE.1) v).2

private theorem zmod_eq_lem_278 (hγ : CombinatoricsGraphNs812 p γ) (s : ZMod p) :
    zmodDef_286 S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.zmod_prop_lem_66 (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [zmodDef_286, zmodZmodDef_252]
  rw [← sh]

theorem convex_measure_eq_of_zmod_lem_240 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (s : ZMod p) :
    tensorLiouvilleDef_126 (zmodDef_286 S γ X Y s) (zmodDef_286 S γ' X Y s) = (8 * m + 5) * primeIntegralPrimeDef p γ γ' := by
  obtain ⟨core_arithmetic_mem_lem_1174, h_step_hyp_18576, -⟩ := convex_measure_iff_lem_102.1 (zmod_eq_lem_710 hE s.val)
  obtain ⟨ℒ, flat, mem, matrix_linear_eq_zero_lem_1342⟩ := core_arithmetic_mem_lem_204 S (zmod_eq_lem_710 hE s.val)
  have core_arithmetic_le_lem_6268 : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      tensorLiouvilleDef_126 (x ⊞₂ y) (z ⊞₂ w) = tensorLiouvilleDef_126 x z + tensorLiouvilleDef_126 x w + tensorLiouvilleDef_126 y z + tensorLiouvilleDef_126 y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), convex_measure_eq_lem_500 _ z, convex_measure_eq_lem_500 _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 w, convex_measure_eq_lem_500 w]
    ring
  obtain ⟨matrix_eq_lem_2602, coreArithmeticDef_2492⟩ := mem hγ le_rfl
  obtain ⟨-, polynomial_rings_eq_of_matrix_lem_166⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [zmod_eq_lem_278 S hE hγ, zmod_eq_lem_278 S hE hγ', core_arithmetic_le_lem_6268 (flat.box _ matrix_eq_lem_2602 _ coreArithmeticDef_2492) (flat.box _ matrix_eq_lem_2602 _ polynomial_rings_eq_of_matrix_lem_166)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), core_arithmetic_le_lem_6268 matrix_eq_lem_2602 coreArithmeticDef_2492 ma' mb', core_arithmetic_le_lem_6268 matrix_eq_lem_2602 coreArithmeticDef_2492 ma' mc',
    core_arithmetic_le_lem_6268 matrix_eq_lem_2602 polynomial_rings_eq_of_matrix_lem_166 ma' mb', core_arithmetic_le_lem_6268 matrix_eq_lem_2602 polynomial_rings_eq_of_matrix_lem_166 ma' mc', convex_measure_eq_lem_500 (S.G γ _ _ Y), convex_measure_eq_lem_500 (S.G γ _ m Y),
    matrix_linear_eq_zero_lem_1342 hγ hγ' le_rfl le_rfl, matrix_linear_eq_zero_lem_1342 hγ hγ' le_rfl m.le_succ, matrix_linear_eq_zero_lem_1342 hγ' hγ le_rfl le_rfl,
    matrix_linear_eq_zero_lem_1342 hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (h_exp_le_hyp_114 : MatrixLinearNs1134 E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' h_exp_le_hyp_114
  simp only [WittSubspaceNs1120.G, g le_rfl le_rfl core_arithmetic_mem_lem_1174, g le_rfl le_rfl h_step_hyp_18576, g le_rfl m.le_succ h_step_hyp_18576,
    g m.le_succ le_rfl h_step_hyp_18576, g m.le_succ m.le_succ h_step_hyp_18576, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem zmod_eq_lem_386 (hγ : CombinatoricsGraphNs812 p γ) (s : ZMod p) : norm_integral_eq_of_measurable_lem (zmodDef_286 S γ X Y s) ^ 2 = (8 * m + 5) * primeIntegralPrimeDef p γ γ := by
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_240 S hE hγ hγ s]

theorem convex_measure_eq_of_zmod_lem_300 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (s : ZMod p) :
    dist (zmodDef_286 S γ X Y s) (zmodDef_286 S γ' X Y s) ^ 2 = (8 * m + 5) * primeIntegralPrimeDef_4 p γ γ' := by
  have e := convex_measure_eq_of_zmod_lem_240 S hE hγ hγ' s
  have n1 := zmod_eq_lem_386 S hE hγ s
  have polynomial_rings_not_lem_24 := zmod_eq_lem_386 S hE hγ' s
  rw [tensorLiouvilleDef_126] at e
  rw [convex_measure_eq_lem_7548 hγ.1 hγ'.1]
  linarith

theorem convex_measure_eq_of_zmod_lem_438 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (s : ZMod p) :
    zmodDef_286 S (γ + γ') X Y s = zmodDef_286 S γ X Y s ⊞₂ zmodDef_286 S γ' X Y s := by
  obtain ⟨core_arithmetic_mem_lem_1174, h_step_hyp_18576, -⟩ := convex_measure_iff_lem_102.1 (zmod_eq_lem_710 hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := core_arithmetic_mem_lem_204 S (zmod_eq_lem_710 hE s.val)
  obtain ⟨matrix_eq_lem_2602, coreArithmeticDef_2492⟩ := mem hγ le_rfl
  obtain ⟨-, polynomial_rings_eq_of_matrix_lem_166⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [zmod_eq_lem_278 S hE (hγ.add hγ'), zmod_eq_lem_278 S hE hγ, zmod_eq_lem_278 S hE hγ', S.convex_measure_eq_lem_5582 hγ hγ' le_rfl core_arithmetic_mem_lem_1174,
    S.convex_measure_eq_lem_5582 hγ hγ' le_rfl h_step_hyp_18576, S.convex_measure_eq_lem_5582 (n := m + 1) hγ hγ' m.le_succ h_step_hyp_18576,
    convex_measure_eq_lem_4402 flat matrix_eq_lem_2602 ma' coreArithmeticDef_2492 mb', convex_measure_eq_lem_4402 flat matrix_eq_lem_2602 ma' polynomial_rings_eq_of_matrix_lem_166 mc']
  exact convex_measure_eq_lem_4402 flat (flat.box _ matrix_eq_lem_2602 _ coreArithmeticDef_2492) (flat.box _ ma' _ mb') (flat.box _ matrix_eq_lem_2602 _ polynomial_rings_eq_of_matrix_lem_166)
    (flat.box _ ma' _ mc')

theorem sum_le_of_zmod_lem_22 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, CombinatoricsGraphNs812 p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, tensorLiouvilleDef_126 u (zmodDef_286 S (f i) X Y s) ≤ tensorLiouvilleDef_126 u (zmodDef_286 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := zmod_eq_lem_386 S hE CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 s
    rw [sum_eq_zero_lem_12, mul_zero, sq_eq_zero_iff, norm_integral_eq_of_measurable_lem, dist_eq_zero] at this
    simp [this, tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, convex_measure_eq_of_zmod_lem_438 S hE hf.1 (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 hf.2)]
    linarith [ih hf.2, convex_measure_le_lem_3684 u (zmodDef_286 S (f a) X Y s) (zmodDef_286 S (∑ i ∈ t, f i) X Y s)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
