module
public import Proofs.CoreArithmetic.MatrixLinearNs1650ZmodZmod26
public import Proofs.CoreArithmetic.MatrixLinearNs1650Zmod2
public import Proofs.CoreArithmetic.ConvexMeasureNs688ConeAbsLe1556

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime]

section h_step_hyp_25340
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem convex_measure_eq_zero_lem_398 (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ γ' = primeIntegralPrimeDef p γ' γ := by simp only [primeIntegralPrimeDef, mul_comm]
theorem sum_eq_zero_lem_12 (γ : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ 0 = 0 := by simp [primeIntegralPrimeDef]
theorem sum_mem_lem_178 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (hf : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i)) :
    primeIntegralPrimeDef p γ (∑ i ∈ s, f i) = ∑ i ∈ s, primeIntegralPrimeDef p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_eq_zero_lem_12]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, convex_measure_eq_lem_2398 (hf a (Finset.mem_insert_self a s)).1 (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 hs).1 hγ.1,
      ih hs]

abbrev absDef_114 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • convexMeasureDef_566 η l

omit [Fact p.Prime] in
theorem convex_measure_le_lem_104 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.val_fld_1200, h.sqrtNormIntegralDef]
theorem convex_measure_le_lem_2884 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) = lo η l ^ 2 * absDef_16 η := by
  have matrix_linear_eq_of_inj_lem_20 : 0 ≤ lo η l := by linarith [convex_measure_le_lem_104 h, h.sqrtNormIntegralDef]
  rw [← h.integral_eq_lem_82.1, ← MeasureTheory.integral_const_mul, primeIntegralPrimeDef]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ, matrix_linear_eq_of_inj_lem_20, pow_two]
theorem sum_eq_zero_lem_238 {l' : ℝ} (h : polynomial_rings_prop_lem_12 η l ≤ lo η l') : primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · simp [convexMeasureDef_566, show μ ∉ coreArithmeticDef_804 η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [convexMeasureDef_566, hμ]
theorem sum_mem_lem_1150 {Λ : Finset ℝ} (h : CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ) (hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) :
    primeIntegralPrimeDef p (∑ l ∈ Λ, absDef_114 η l) (∑ l ∈ Λ, absDef_114 η l) = ∑ l ∈ Λ, primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) := by
  have pf : ∀ l ∈ Λ, CombinatoricsGraphNs812 p (absDef_114 η l) := fun l hl => (measurable_subset_lem (hI l hl)).smul _
  rw [sum_mem_lem_178 (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [convex_measure_eq_zero_lem_398, sum_mem_lem_178 (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [convex_measure_eq_zero_lem_398, sum_eq_zero_lem_238 (h.lin_indep_submodule_disjoint_exists_lem l' hl' l hl lt)]
  · exact sum_eq_zero_lem_238 (h.lin_indep_submodule_disjoint_exists_lem l hl l' hl' lt)
theorem convex_measure_le_lem_3194 {U : Set ℝ} (h : coreArithmeticDef_804 η l ⊆ U) : absDef_114 η l ≤ artinGaloisDef_1432 U := fun μ => by
  by_cases hμ : μ ∈ coreArithmeticDef_804 η l
  · simpa [convexMeasureDef_566, artinGaloisDef_1432, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [convexMeasureDef_566, hμ]
theorem convex_measure_le_lem_2004 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) {t : ℝ} (ht : 0 < t) (core_arithmetic_eq_lem_1284 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * absDef_16 η) ≤ 4 * t * primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) ∧
      2 * (η * l) ^ 2 * absDef_16 η ≤ 8 * t * primeIntegralPrimeDef p (absDef_114 η l) (absDef_114 η l) := by
  have val_fld_3528 := h.val_fld_3528
  have abs_mem_lem_130 : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1]
  have det_eq_lem_278 := convex_measure_le_lem_104 h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.sqrtNormIntegralDef])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.sqrtNormIntegralDef]
  rw [convex_measure_le_lem_2884 h]
  have low : η / 2 ≤ lo η l ^ 2 * absDef_16 η := h.core_arithmetic_le_lem_3084.1.trans (le_mul_of_one_le_left abs_mem_lem_130 one)
  have err : 2 * (η * l) ^ 2 * absDef_16 η ≤ 8 * η ^ 2 * (lo η l ^ 2 * absDef_16 η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) abs_mem_lem_130)]
  generalize lo η l ^ 2 * absDef_16 η = P at low err
  have P0 : 0 ≤ P := by linarith
  have h_log_hyp_470 : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) val_fld_3528.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.val_fld_1200]
end h_step_hyp_25340

variable {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem core_arithmetic_mem_lem_204 {A B : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
    (∀ {γ j}, CombinatoricsGraphNs812 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, CombinatoricsGraphNs812 p γ → CombinatoricsGraphNs812 p γ' → j ≤ n → j' ≤ n → tensorLiouvilleDef_126 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : MatrixLinearNs1134 fun ω α => ![A, B] α ω := by
    convert hE.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, matrix_linear_eq_zero_lem_1342⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 two
  have gen : ∀ {γ j} (E : towerBound → ZMod (p ^ n)), CombinatoricsGraphNs812 p γ → j ≤ n → Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => matrix_linear_eq_zero_lem_1342 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem convex_measure_eq_of_zmod_lem_572 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := core_arithmetic_mem_lem_204 S hE
  obtain ⟨hA, hB, -⟩ := convex_measure_iff_lem_102.1 hE
  rw [S.convex_measure_eq_lem_5582 hγ hγ' hj hA, S.convex_measure_eq_lem_5582 hγ hγ' hj' hB,
    flat.convex_measure_eq_lem_4540 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem convex_measure_le_of_zmod_lem_28 (hγ : CombinatoricsGraphNs812 p γ) {j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {u : W.M.F}
    (hu : ConvexMeasureNs956 u) : 0 ≤ tensorLiouvilleDef_126 u (S.G γ n j E) :=
  (convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_prop_lem_922 hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (convex_measure_eq_lem_500 _ _)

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
theorem convex_measure_eq_lem_792 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE 1

theorem convex_measure_eq_lem_740 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (v) : zmodZmodDef_140 S (γ + γ') X Y v = zmodZmodDef_140 S γ X Y v ⊞₂ zmodZmodDef_140 S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := convex_measure_iff_lem_102.1 hE
  simp only [zmodZmodDef_140, zmodZmodDef_26]
  rw [← core_arithmetic_eq_lem_24418, convex_measure_eq_of_zmod_lem_572 S hγ hγ' le_rfl m.le_succ (convex_measure_eq_lem_792 hE), S.convex_measure_eq_lem_5582 hγ hγ' le_rfl hX,
    S.convex_measure_eq_lem_5582 hγ hγ' le_rfl hY]
theorem convex_measure_eq_lem_5258 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (v) : zmodZmodDef_114 S (γ + γ') X Y v = zmodZmodDef_114 S γ X Y v ⊞₂ zmodZmodDef_114 S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)
  simp only [zmodZmodDef_114, zmodZmodDef_190]
  rw [← core_arithmetic_eq_lem_24418, convex_measure_eq_of_zmod_lem_572 S hγ hγ' le_rfl m.le_succ hE, S.convex_measure_eq_lem_5582 hγ hγ' le_rfl hS, S.convex_measure_eq_lem_5582 hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem convex_measure_prop_lem_312 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, MatrixLinearNs1134 E → IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (zmodZmodDef_140 S γ X Y v) ∧ P (zmodZmodDef_114 S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := convex_measure_iff_lem_102.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨core_arithmetic_lt_lem_372 x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, core_arithmetic_lt_lem_372 (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem convex_measure_le_lem_778 (hγ : CombinatoricsGraphNs812 p γ) (v) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Y) (zmodZmodDef_140 S γ X Y v) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Y) (zmodZmodDef_114 S γ X Y v) :=
  convex_measure_prop_lem_312 S hE (fun x y hx hy => (closed_abs_eq_lem_2 _).1.box x hx y hy)
    (fun _ hj _ h_exp_le_hyp_114 fn => ((S.convex_measure_le_lem_3974 hγ hj).eqv.polynomial_rings_exists_lem h_exp_le_hyp_114).mono fn) v
theorem convex_measure_le_lem_2716 (hγ : CombinatoricsGraphNs812 p γ) {u : W.M.F} (hu : ConvexMeasureNs956 u) (v) :
    0 ≤ tensorLiouvilleDef_126 u (zmodZmodDef_140 S γ X Y v) ∧ 0 ≤ tensorLiouvilleDef_126 u (zmodZmodDef_114 S γ X Y v) :=
  convex_measure_prop_lem_312 S hE (P := fun x => 0 ≤ tensorLiouvilleDef_126 u x) (fun x y hx hy => (add_nonneg hx hy).trans (convex_measure_le_lem_3684 u x y))
    (fun _ hj _ h_exp_le_hyp_114 _ => convex_measure_le_of_zmod_lem_28 S hγ hj h_exp_le_hyp_114 hu) v

theorem convex_measure_le_lem_2878 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (le : γ ≤ γ') :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S γ X Y)) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S γ X Y)) (submoduleDef p (primeDef_168 p) (zmodZmodDef_140 S γ' X Y)) ∧
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S γ X Y)) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S γ X Y)) (submoduleDef p (primeDef_168 p) (zmodZmodDef_114 S γ' X Y)) := by
  have IsCombinatoricsGraphLtPred14 : CombinatoricsGraphNs812 p (γ' - γ) := hγ'.core_arithmetic_prop_lem_12 hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine core_arithmetic_le_lem_2974 p (r := zmodZmodDef_140 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← convex_measure_eq_lem_740 S hE hγ IsCombinatoricsGraphLtPred14, ← split]
    · exact ((convex_measure_le_lem_2716 S hE IsCombinatoricsGraphLtPred14 ((core_arithmetic_prop_of_prime_lem_54 (fun v _ => (convex_measure_le_lem_778 S hE hγ v).1) s).convex_measure_eq_lem_7594 hE.1) v).1).trans_eq
        (convex_measure_eq_lem_500 _ _)
  · refine core_arithmetic_le_lem_2974 p (r := zmodZmodDef_114 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← convex_measure_eq_lem_5258 S hE hγ IsCombinatoricsGraphLtPred14, ← split]
    · exact ((convex_measure_le_lem_2716 S hE IsCombinatoricsGraphLtPred14 ((core_arithmetic_prop_of_prime_lem_54 (fun v _ => (convex_measure_le_lem_778 S hE hγ v).2) s).convex_measure_eq_lem_7594 hE.1) v).2).trans_eq
        (convex_measure_eq_lem_500 _ _)

theorem convex_measure_eq_of_zmod_lem_240 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (s : ZMod p) :
    tensorLiouvilleDef_126 (zmodDef_286 S γ X Y s) (zmodDef_286 S γ' X Y s) = (8 * m + 5) * primeIntegralPrimeDef p γ γ' := by
  have h_exp_le_hyp_114 := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, CombinatoricsGraphNs812 p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.zmod_prop_lem_66 (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, matrix_linear_eq_zero_lem_1342⟩ := core_arithmetic_mem_lem_204 S h_exp_le_hyp_114
  obtain ⟨hA, hY, -⟩ := convex_measure_iff_lem_102.1 h_exp_le_hyp_114
  simp only [zmodDef_286, zmodZmodDef_252]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, CombinatoricsGraphNs812 p γ → tensorLiouvilleDef_126 z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * tensorLiouvilleDef_126 z (S.G γ (m + 1) (m + 1) A) +
        tensorLiouvilleDef_126 z (S.G γ (m + 1) (m + 1) Y) + tensorLiouvilleDef_126 z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', convex_measure_eq_lem_500 _ (S.G γ' _ _ A),
    convex_measure_eq_lem_500 _ (S.G γ' _ (m + 1) Y), convex_measure_eq_lem_500 _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, matrix_linear_eq_zero_lem_1342 hγ' hγ le_rfl le_rfl, matrix_linear_eq_zero_lem_1342 hγ' hγ le_rfl m.le_succ,
    convex_measure_eq_lem_500 (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), convex_measure_eq_lem_500 (S.G γ' _ m Y) (S.G γ _ _ A), matrix_linear_eq_zero_lem_1342 hγ hγ' le_rfl le_rfl,
    matrix_linear_eq_zero_lem_1342 hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, convex_measure_eq_zero_lem_398 γ' γ]
  push_cast
  ring

theorem zmod_eq_lem_386 (hγ : CombinatoricsGraphNs812 p γ) (s : ZMod p) : norm_integral_eq_of_measurable_lem (zmodDef_286 S γ X Y s) ^ 2 = (8 * m + 5) * primeIntegralPrimeDef p γ γ := by
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_240 S hE hγ hγ]
theorem convex_measure_eq_of_zmod_lem_300 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (s : ZMod p) :
    dist (zmodDef_286 S γ X Y s) (zmodDef_286 S γ' X Y s) ^ 2 = (8 * m + 5) * primeIntegralPrimeDef_4 p γ γ' := by
  rw [abs_le_lem_16, zmod_eq_lem_386 S hE hγ, zmod_eq_lem_386 S hE hγ', convex_measure_eq_of_zmod_lem_240 S hE hγ hγ', convex_measure_eq_lem_7548 hγ.1 hγ'.1]
  ring
theorem convex_measure_eq_of_zmod_lem_438 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (s : ZMod p) :
    zmodDef_286 S (γ + γ') X Y s = zmodDef_286 S γ X Y s ⊞₂ zmodDef_286 S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : norm_integral_eq_of_measurable_lem (zmodDef_286 S γ X Y s ⊞₂ zmodDef_286 S γ' X Y s) ^ 2 = (8 * m + 5) * primeIntegralPrimeDef p (γ + γ') (γ + γ') := by
    rw [convex_measure_le_lem_3988, zmod_eq_lem_386 S hE hγ, zmod_eq_lem_386 S hE hγ', convex_measure_eq_of_zmod_lem_240 S hE hγ hγ', convex_measure_eq_lem_2398 hγ.1 hγ'.1 sum.1,
      convex_measure_eq_zero_lem_398 (γ + γ') γ, convex_measure_eq_zero_lem_398 (γ + γ') γ', convex_measure_eq_lem_2398 hγ.1 hγ'.1 hγ.1, convex_measure_eq_lem_2398 hγ.1 hγ'.1 hγ'.1, convex_measure_eq_zero_lem_398 γ' γ]
    ring
  refine convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 ?_) ?_
  · rw [norm, zmod_eq_lem_386 S hE sum]
  · rw [norm, convex_measure_eq_of_zmod_lem_240 S hE sum hγ, convex_measure_eq_of_zmod_lem_240 S hE sum hγ', convex_measure_eq_lem_2398 hγ.1 hγ'.1 sum.1, mul_add]
theorem sum_le_of_zmod_lem_22 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, CombinatoricsGraphNs812 p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, tensorLiouvilleDef_126 u (zmodDef_286 S (f i) X Y s) ≤ tensorLiouvilleDef_126 u (zmodDef_286 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := zmod_eq_lem_386 S hE CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 s
    rw [sum_eq_zero_lem_12, mul_zero, pow_eq_zero_iff two_ne_zero, convex_measure_iff_lem_82] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, convex_measure_eq_zero_lem_128]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, CombinatoricsGraphNs812 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, convex_measure_eq_of_zmod_lem_438 S hE (hf a (Finset.mem_insert_self a t)) (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 ht)]
    exact (add_le_add le_rfl (ih ht)).trans (convex_measure_le_lem_3684 ..)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
