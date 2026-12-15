module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2598
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field

theorem sum_exists_lem_78 {κ : Type} (s : Finset κ) (A : κ → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, card_abs_prod_le_lem (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (ConvexMeasureNs72.abs_eq_zero_lem_78 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

def IsSumZmodZmodLtPred (k q : ℕ) (x : ZMod q) (u : ZMod k) : ZMod k :=
  if x.val < q / k * k then ((x.val : ℤ) : ZMod k) else u

theorem sum_zmod_mem_lem_14 (m : ℕ) (c : ZMod (m + 1)) (a : ℕ) :
    (∑ i ∈ Finset.range (a * (m + 1)), if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0) = a := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    have h : ∀ i : ℕ, (((a * (m + 1) + i : ℕ) : ZMod (m + 1))) = (i : ZMod (m + 1)) := by
      intro i
      have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ]
        exact ZMod.natCast_self _
      push_cast
      rw [h0, mul_zero, zero_add]
    refine (Finset.sum_congr rfl fun x _ => if_congr (Q := ((x : ℕ) : ZMod (m + 1)) = c)
      ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩ rfl rfl).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0)]
    refine (Finset.sum_congr rfl fun (x : Fin (m + 1)) _ => if_congr (Q := @Eq (ZMod (m + 1)) x c)
      ⟨fun e => (ZMod.natCast_zmod_val (n := m + 1) x).symm.trans e,
        fun e => (ZMod.natCast_zmod_val (n := m + 1) x).trans e⟩ rfl rfl).trans ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_eq_one.2 ⟨c, by ext y; simp; exact Finset.mem_singleton.symm⟩

theorem zmod_eq_lem_166 (k q : ℕ) [NeZero k] [NeZero q] (hk : k ≤ q) :
    CoreArithmeticNs118 (fun z : ZMod q × ZMod k => IsSumZmodZmodLtPred k q z.1 z.2) := by
  classical
  intro c
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hx : ∀ x : ZMod (n + 1), (∑ u : ZMod (m + 1), if IsSumZmodZmodLtPred (m + 1) (n + 1) x u = c then 1 else 0) =
      if x.val < (n + 1) / (m + 1) * (m + 1) then (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0)
      else 1 := by
    intro x
    unfold IsSumZmodZmodLtPred
    by_cases h1 : x.val < (n + 1) / (m + 1) * (m + 1)
    · simp only [h1, ite_true, Int.cast_natCast]
      by_cases h2 : ((x.val : ℕ) : ZMod (m + 1)) = c
      · simp [h2]
      · simp only [h2, ite_false, Finset.sum_const_zero]
    · simp only [h1, ite_false]
      exact Finset.sum_ite_eq' Finset.univ c (fun _ => 1) |>.trans (by simp)
  rw [Finset.sum_congr rfl fun x _ => hx x]
  rw [show (∑ x : ZMod (n + 1), if x.val < (n + 1) / (m + 1) * (m + 1) then
      (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) =
      ∑ i ∈ Finset.range (n + 1), if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1 from
    Fin.sum_univ_eq_sum_range (fun i => if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) (n + 1)]
  set a := (n + 1) / (m + 1)
  have ha : a * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ ha]
  have e1 : (∑ i ∈ Finset.range (a * (m + 1)), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = (m + 1) * a := by
    conv_rhs => rw [← sum_zmod_mem_lem_14 m c a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_range.1 hi) hn]
    split_ifs <;> simp
  have e2 : (∑ i ∈ Finset.Ico (a * (m + 1)) (n + 1), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = n + 1 - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1))]
    simp
  rw [e1, e2]
  rw [Nat.mul_comm]
  omega

theorem convex_measure_eq_lem_1394 {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → Type} [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (f : ∀ s, A s → B s) (hf : ∀ s, CoreArithmeticNs118 (f s)) :
    CoreArithmeticNs118 (fun (x : ∀ s, A s) s => f s (x s)) := by
  intro c
  have e : {x : ∀ s, A s // (fun s => f s (x s)) = c} ≃ ∀ s, {a // f s a = c s} :=
    (Equiv.subtypeEquivRight fun x => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun s a => f s a = c s))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hf s (c s)

theorem card_le_lem_754 (k q : ℕ) [NeZero k] [NeZero q] :
    (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ k := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ (Finset.Ico (q / k * k) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Nat.le_of_not_lt hx, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at h1
  have h2 := Nat.div_add_mod q k
  have h3 := Nat.mod_lt q hk
  have h4 : q / k * k = k * (q / k) := Nat.mul_comm _ _
  omega

theorem convex_measure_prop_lem_146 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} (hf : CoreArithmeticNs118 f) :
    CoreArithmeticNs118 (fun z : A × C => (f z.1, z.2)) := by
  intro c
  have e : {z : A × C // (f z.1, z.2) = c} ≃ {a // f a = c.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      invFun := fun a => ⟨(a.1, c.2), Prod.ext a.2 rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, h⟩ := z
        obtain rfl : b = c.2 := congrArg Prod.snd h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf c.1]

theorem card_zmod_ne_lem_6 {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Fintype Γ] (k : ℕ) [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 D (q i))
    (V : towerBound → Γ) (hk : ∀ i, k ≤ q i) (hX : MatrixLinearNs1134 (fun o => ((fun i => X i o), V o))) :
    ∃ Ê : ι → towerBound → convexMeasureDef_696 D k, MatrixLinearNs1134 (fun o => ((fun i => Ê i o), V o)) ∧
      ∀ i, card_abs_prod_le_lem (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, h_step_hyp_46402⟩ := sum_eq_zero_of_submodule_card_lem (ι → D → ZMod k) (Z := fun o => ((fun i => X i o), V o)) hX.1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => ((fun i => X i o), V o)) F) := convex_measure_iff_lem_102.2 ⟨hX, hF, h_step_hyp_46402.symm⟩
  let e : ((∀ i, convexMeasureDef_696 D (q i)) × Γ) × (ι → D → ZMod k) ≃ (∀ p : ι × D, ZMod (q p.1) × ZMod k) × Γ :=
    { toFun := fun z => (fun p => (z.1.1 p.1 p.2, z.2 p.1 p.2), z.1.2)
      invFun := fun y => ((fun i j => (y.1 (i, j)).1, y.2), fun i j => (y.1 (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP e
  have h2 := MatrixLinearNs1134.comp h1 (convex_measure_prop_lem_146 (C := Γ)
    (convex_measure_eq_lem_1394 (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => IsSumZmodZmodLtPred k (q p.1) z.1 z.2)
      fun (p : ι × D) => zmod_eq_lem_166 k (q p.1) (hk p.1)))
  have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2 (Equiv.prodCongr (Equiv.curry ι D (ZMod k)) (Equiv.refl Γ))
  refine ⟨fun i o j => IsSumZmodZmodLtPred k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => IsSumZmodZmodLtPred k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [IsSumZmodZmodLtPred, hn j (Finset.mem_univ j)])
  refine (ConvexMeasureNs72.convex_measure_iff_lem_124 hsub).trans ((sum_exists_lem_78 _ _).trans ?_)
  have h_step_hyp_61424 : MatrixLinearNs1134 (fun o i => X i o) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := V) hX
  have hj : ∀ j, card_abs_prod_le_lem (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, convexMeasureDef_696 D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => convexMeasureDef_696 D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : MatrixLinearNs1134 (fun o => X i o j) := MatrixLinearNs1134.comp h_step_hyp_61424 (convex_measure_prop_of_surj_lem_8 g hg)
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [ZMod.card]
    gcongr
    have := card_le_lem_754 k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), card_abs_prod_le_lem (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2598

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2598
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_282 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138]

theorem card_le_lem_462 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 2) : E.Z ≤ E.sc.T :=
  (le_self_pow₀ (le_trans (by norm_num) E.prop_fld_1142) (by norm_num)).trans hE.2.1

theorem card_le_lem_280 (E : SchemesCurvesNs564 L) (hcR : 2 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) :
    32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hW := E.exp_eventually_lem_18.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_exp_hyp_66 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_hyp_3552 hcR).trans hW.2.2.2.1
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ h_mem_hyp_3552) h_exp_hyp_66
  have h_le_hyp_12376 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [SchemesCurvesNs564.Υ, Nat.cast_pow]; exact E.prop_fld_1228
  have h_le_hyp_15214 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_le_hyp_3136 (by norm_num)).trans h_le_hyp_12376
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.core_arithmetic_le_lem_6742) _
    exact_mod_cast (h1.le.trans h2)
  have h_step_hyp_60940 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_step_hyp_38728 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_step_hyp_38728 (h_exp_hyp_66.trans h_le_hyp_15214) (by positivity) E.sc.core_arithmetic_lt_lem_244.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.artin_galois_le_lem_1846]) (by linarith)
  linarith

theorem card_le_lem_42 (E : SchemesCurvesNs564 L) (hd : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ) {r q : ℕ}
    (hq : E.P ^ r * E.Υ ^ 2 ≤ q) : Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have h_le_hyp_11730 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hP0 : 0 < E.P := lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742
  have h_prod_le_hyp_18 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hP0 r
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_prod_le_hyp_18 (by positivity)) hq'
  have h_le_hyp_8702 : 0 ≤ E.sc.τ := E.sc.core_arithmetic_lt_lem_244.le
  have h_le_hyp_12626 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ h_le_hyp_11730 (by norm_num)
  have a1 := mul_le_mul_of_nonneg_right hd h_prod_le_hyp_18.le
  have a2 := mul_le_mul_of_nonneg_left hq' h_le_hyp_8702
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
  nlinarith [mul_nonneg (mul_nonneg h_le_hyp_8702 h_prod_le_hyp_18.le) (sub_nonneg.2 h_le_hyp_12626)]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2598

namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_82 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Fintype Γ] (r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (Y : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (V : towerBound → Γ),
      MatrixLinearNs1134 (fun o => ((fun i => Y i o), V o)) → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      ∃ Ê : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ r), MatrixLinearNs1134 (fun o => ((fun i => Ê i o), V o)) ∧
        ∀ i, card_abs_prod_le_lem (fun o => Ê i o ≠ E.tensor_liouville_le_lem_2 r (Y i) o) ≤ E.sc.τ / 32 := by
  refine ⟨2, fun E hE ι _ _ Γ _ r q _ Y V hU hq => ?_⟩
  have hd := ArtinGaloisNs2598.card_le_lem_280 E hE.1 (ArtinGaloisNs2598.card_le_lem_462 E hE)
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) (hq i)
  obtain ⟨Ê, h_step_hyp_59994, h_eq_hyp_3334⟩ := ArtinGaloisNs2598.card_zmod_ne_lem_6 (E.P ^ r) q Y V hk hU
  refine ⟨Ê, h_step_hyp_59994, fun i => ?_⟩
  have h1 : ∀ o, E.tensor_liouville_le_lem_2 r (Y i) o = fun j => (((Y i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (ArtinGaloisNs2598.zmod_eq_lem_282 E r (Y i) o)
  simp only [h1]
  exact (h_eq_hyp_3334 i).trans (ArtinGaloisNs2598.card_le_lem_42 E hd (hq i))

theorem artin_galois_ne_lem_10 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {Γ : Type} [Fintype Γ] (r q' : ℕ) [NeZero q'] (Y : towerBound → convexMeasureDef_696 E.w.D q') (V : towerBound → Γ),
      MatrixLinearNs1134 (fun o => (Y o, V o)) → E.P ^ r * E.Υ ^ 2 ≤ q' →
      ∃ Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r), MatrixLinearNs1134 (fun o => (Ê o, V o)) ∧
        card_abs_prod_le_lem (fun o => Ê o ≠ E.tensor_liouville_le_lem_2 r Y o) ≤ E.sc.τ / 32 := by
  obtain ⟨c, hc⟩ := artin_galois_ne_lem_82 (L := L)
  refine ⟨c, fun E hE Γ _ r q' _ Y V hU hq => ?_⟩
  let e : convexMeasureDef_696 E.w.D q' × Γ ≃ (Unit → convexMeasureDef_696 E.w.D q') × Γ :=
    { toFun := fun z => (fun _ => z.1, z.2)
      invFun := fun y => (y.1 (), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Ê, h_step_hyp_59994, h_eq_hyp_3334⟩ := @hc E hE Unit _ _ Γ _ r (fun _ => q') (fun _ => inferInstance) (fun _ => Y) V
    (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e) (fun _ => hq)
  let e' : (Unit → convexMeasureDef_696 E.w.D (E.P ^ r)) × Γ ≃ convexMeasureDef_696 E.w.D (E.P ^ r) × Γ :=
    { toFun := fun y => (y.1 (), y.2)
      invFun := fun z => (fun _ => z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Ê (), CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_59994 e', h_eq_hyp_3334 ()⟩

theorem artin_galois_ne_lem_130 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (r q q₁ : ℕ) [NeZero q] [NeZero q₁] (X : towerBound → convexMeasureDef_696 E.w.D q) (Y : towerBound → convexMeasureDef_696 E.w.D q₁),
      MatrixLinearNs1134 (fun o => (X o, Y o)) → q₁ * E.Υ ≤ q →
      card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 X Y) o ≠ E.w.artinGaloisDef_1058 1 X o + E.w.artinGaloisDef_1058 1 Y o) ≤ E.sc.τ / 32 ∧
        card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 X Y) o ≠ E.tensor_liouville_le_lem_2 r X o + E.tensor_liouville_le_lem_2 r Y o) ≤ E.sc.τ / 32 := by
  classical
  refine ⟨2, fun E hE r q q₁ _ _ X Y hU hq => ?_⟩
  have hd := ArtinGaloisNs2598.card_le_lem_280 E hE.1 (ArtinGaloisNs2598.card_le_lem_462 E hE)
  have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := X) (E' := Y) hU
  have polynomial_rings_eq_lem_774 : q₁ ≤ q := le_trans (Nat.le_mul_of_pos_right q₁ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) hq
  have core_arithmetic_eq_lem_15176 : ∀ o, ¬ (∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) →
      ∀ j, (E.mvpoly_poly_deriv_exists_lem_52 X Y o j).val = (X o j).val + (Y o j).val := by
    intro o hn j
    have h1 : (X o j).val < q - q₁ := by
      by_contra h
      exact hn ⟨j, Finset.mem_univ j, Nat.le_of_not_lt h⟩
    have h2 := ZMod.val_lt (Y o j)
    simp only [SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (Y o j).val < q),
      Nat.mod_eq_of_lt (by omega)]
  have hW : card_abs_prod_le_lem (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) ≤ E.sc.τ / 32 := by
    refine (ArtinGaloisNs2598.sum_exists_lem_78 _ _).trans ?_
    have hj : ∀ j, card_abs_prod_le_lem (fun o => q - q₁ ≤ (X o j).val) ≤ (q₁ : ℝ) / q := by
      intro j
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod q) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h_step_hyp_25760 : MatrixLinearNs1134 (fun o => X o j) := by
        have := MatrixLinearNs1134.comp hX (convex_measure_prop_of_surj_lem_8 _ hs)
        convert this using 1
        funext o
        rfl
      have := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_step_hyp_25760 (q - q₁)
      rwa [Nat.sub_sub_self polynomial_rings_eq_lem_774] at this
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_step_hyp_62604 : (q₁ : ℝ) * E.Υ ≤ q := by exact_mod_cast hq
    calc ∑ j ∈ (Finset.univ : Finset E.w.D), card_abs_prod_le_lem (fun o => q - q₁ ≤ (X o j).val)
        ≤ ∑ _j ∈ (Finset.univ : Finset E.w.D), (q₁ : ℝ) / q := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card E.w.D * (q₁ : ℝ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ E.sc.τ / 32 := by
        rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
        have a1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ q₁)
        have a2 := mul_le_mul_of_nonneg_left h_step_hyp_62604 E.sc.core_arithmetic_lt_lem_244.le
        nlinarith
  constructor
  · refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, core_arithmetic_eq_lem_15176 o hn, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    funext j
    simp only [Pi.add_apply, ArtinGaloisNs2598.zmod_eq_lem_282, core_arithmetic_eq_lem_15176 o hn j, Nat.cast_add, Int.cast_add]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
