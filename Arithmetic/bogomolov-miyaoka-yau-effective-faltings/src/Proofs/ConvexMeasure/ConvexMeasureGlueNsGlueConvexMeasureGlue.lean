module

public import Proofs.ConvexMeasure.ConvexMeasureGlueNsConvexMeasureEq
public import Proofs.CoreArithmetic.ConvexMeasureGlueNsCoreArithmeticNs3032
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
variable {I : Finset matrixDef_658} {j : ℕ}

structure ConvexMeasureGlueNs2 (c : ConvexMeasureNs434 I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : CMFieldProperties I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logDef_70 (c.Y i.castSucc) I j - logDef_70 (c.Y i.succ) I j
  convexMeasureDef_462 : ∀ m ω ω', ω.convexMeasureDef_462 (c.Y m) = ω'.convexMeasureDef_462 (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_eq_lem_600 (I : Finset matrixDef_658) (Y : ConvexMeasureNs106 matrixDef_658) :
    Tendsto (fun j => logDef_70 Y I j / 2 ^ j) atTop (𝓝 (artinGaloisDef_934 I Y)) := by
  obtain ⟨C, hC⟩ := abs_le_lem_2136 I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (artinGaloisDef_934 I Y)]
  exact hC Y j hj

theorem tendsto_log_le_lem (c : ConvexMeasureNs434 I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (ConvexMeasureGlueNs2 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (ConvexMeasureGlueNs2 c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := zmod_eq_of_lin_indep_lem_2 hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendsto_eq_lem_600 I _).sub (tendsto_eq_lem_600 I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem convex_measure_mem_lem_396 {S : Set EuclideanPlaneR2} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem log_sum_eq_zero_lem {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlaneR2) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace ConvexMeasureGlueNs2
variable {c : ConvexMeasureNs434 I} {n : Fin c.q → ℕ} (R : ConvexMeasureGlueNs2 c j n) {x : ConvexMeasureNs406 matrixDef_658} {ξ : Fin c.q → ℝ}
include R

theorem log_le_of_sum_lem_2 (m : Fin (c.q + 1)) :
    logDef_70 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, combinatorics_graph_eq_zero_lem_554]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem log_sum_mem_lem_20 (h : c.ConvexMeasureNs412 x ξ) : integralDef_22 x I j = absDef_16 j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), logDef_70 (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.log_le_of_sum_lem_2]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [integralDef_22, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem convex_measure_ne_zero_lem_104 (h : c.ConvexMeasureNs412 x ξ) (hx : x.CombinatoricsGraphNs34) : ((IsTensorLiouvillePropPred10 n j ξ).tensorLiouvilleDef_10 R.e).TensorLiouvilleNs146 (tensorLiouvilleDef_174 I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ matrix_linear_exists_lem_284 x := fun i hi =>
    h.convex_measure_mem_lem_130 (tensor_liouville_subset_lem hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((core_arithmetic_eq_lem_7634 n j ξ).tensorLiouvilleDef_10 R.e).IsAbsExistsPred156 (tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)) ?_ (neg_le_neg (R.log_sum_mem_lem_20 h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (log_sum_eq_zero_lem hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (log_sum_eq_zero_lem hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have val_fld_5684 : ω.convexMeasureDef_462 (x (ξ i)) = ω'.convexMeasureDef_462 (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at val_fld_5684
        exact (R.convexMeasureDef_462 m ω ω').1 val_fld_5684 i ((hle i).2 le_rfl)

theorem convex_measure_exists_lem_24 (h : c.ConvexMeasureNs412 x ξ) : (tensorLiouvilleDef_174 I j x).TensorLiouvilleTellNs2 ((IsTensorLiouvillePropPred10 n j ξ).tensorLiouvilleDef_10 R.e) := by
  classical
  have h_exists_hyp_250 : ∀ t ∈ matrix_linear_exists_lem_284 x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (tensor_liouville_lt_lem_16 h.convex_measure_lt_lem_22 ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨matrix_linear_exists_lem_284 x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * absDef_16 j, 0], ?_, ?_⟩
  · refine (tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)).IsAbsExistsPred156 (((core_arithmetic_eq_lem_7634 n j ξ).tensorLiouvilleDef_10 R.e).tensorLiouvilleDef_14 _ _ _) ?_
      (neg_le_neg (R.log_sum_mem_lem_20 h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (h_exists_hyp_250 t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * absDef_16 j, 0] : EuclideanPlaneR2)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (h_exists_hyp_250 t t.2).1
        change ω.convexMeasureDef_462 (x t) = ω'.convexMeasureDef_462 (x t)
        rw [hm, R.convexMeasureDef_462]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * absDef_16 j, 0] : EuclideanPlaneR2)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      convex_measure_mem_lem_396 ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (h_exists_hyp_250 t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((core_arithmetic_eq_lem_7634 n j ξ).tensorLiouvilleDef_10 R.e).core_arithmetic_exists_lem_304 hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem statement_type_bridge (h : c.ConvexMeasureNs412 x ξ) (hx : x.CombinatoricsGraphNs34) : CombinatoricsGraphNs772 (tensorLiouvilleDef_174 I j x) ((IsTensorLiouvillePropPred10 n j ξ).tensorLiouvilleDef_10 R.e) :=
  ⟨R.convex_measure_exists_lem_24 h, (R.convex_measure_ne_zero_lem_104 h hx).tensor_liouville_eq_lem_402⟩

end ConvexMeasureGlueNs2

section glue
variable {q q' : ℕ}

def core_arithmetic_exists_of_log_surj_lem {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem convex_measure_eq_lem_3258 {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    core_arithmetic_exists_of_log_surj_lem f g (finSumFinEquiv p) = Sum.elim f g p := by rw [core_arithmetic_exists_of_log_surj_lem, Equiv.symm_apply_apply]

theorem abs_eq_lem_996 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • core_arithmetic_exists_of_log_surj_lem f g = core_arithmetic_exists_of_log_surj_lem (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, convex_measure_eq_lem_3258] <;> rfl

theorem sum_eq_lem_1030 (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def IsConvexMeasureIffPred10 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (core_arithmetic_exists_of_log_surj_lem n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem convex_measure_iff_lem_218 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    IsConvexMeasureIffPred10 n n' ω i = IsConvexMeasureIffPred10 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem convex_measure_prop_lem_1426 (j : ℕ) (ξ : Fin q → ℝ) (val_fld_48 : Fin q' → ℝ) :
    ((IsTensorLiouvillePropPred10 n j ξ).mul (IsTensorLiouvillePropPred10 n' j val_fld_48)).Eqv ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 (IsConvexMeasureIffPred10 n n')) := by
  have h₁ := (core_arithmetic_eq_lem_7634 n j ξ).mul (core_arithmetic_eq_lem_7634 n' j val_fld_48)
  have h₂ := (core_arithmetic_eq_lem_7634 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 (IsConvexMeasureIffPred10 n n')
  have hw : ((IsTensorLiouvillePropPred10 n j ξ).mul (IsTensorLiouvillePropPred10 n' j val_fld_48)).polynomial_rings_lt_lem_158 = (IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).polynomial_rings_lt_lem_158 := by
    simp only [TensorLiouvilleTellNs.mul, IsTensorLiouvillePropPred10, sum_eq_lem_1030 (q := q) (q' := q'), convex_measure_eq_lem_3258, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 (IsConvexMeasureIffPred10 n n')).d (some (finSumFinEquiv p)) =
      ((IsTensorLiouvillePropPred10 n j ξ).mul (IsTensorLiouvillePropPred10 n' j val_fld_48)).d (p.map some some) := fun p => by
    change (!₂[core_arithmetic_exists_of_log_surj_lem ξ val_fld_48 (finSumFinEquiv p) * absDef_16 j, 0] : EuclideanPlaneR2) = _
    rw [convex_measure_eq_lem_3258]
    cases p <;> rfl
  refine ⟨h₁.IsAbsExistsPred156 h₂ ?_ hw.le ?_, h₂.IsAbsExistsPred156 h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((IsConvexMeasureIffPred10 n n').injective (hω none rfl))
    · have := (convex_measure_iff_lem_218 n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((IsConvexMeasureIffPred10 n n').injective (hω none rfl))
    · have := (convex_measure_iff_lem_218 n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (IsConvexMeasureIffPred10 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (convex_measure_iff_lem_218 n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem ConvexMeasureGlueNs2.convex_measure_exists_lem_526 {I' : Finset matrixDef_658} {c : ConvexMeasureNs434 I} {c' : ConvexMeasureNs434 I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : ConvexMeasureGlueNs2 c j n) (R' : ConvexMeasureGlueNs2 c' j n') {x x' : ConvexMeasureNs406 matrixDef_658} {ξ : Fin c.q → ℝ} {val_fld_48 : Fin c'.q → ℝ}
    (h : c.ConvexMeasureNs412 x ξ) (h' : c'.ConvexMeasureNs412 x' val_fld_48) (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    ∃ e, CombinatoricsGraphNs772 ((tensorLiouvilleDef_174 I j x).mul (tensorLiouvilleDef_174 I' j x')) e ∧
      CombinatoricsGraphNs772 e ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 ((R.e.prodCongr R'.e).trans (IsConvexMeasureIffPred10 n n'))) :=
  ⟨_, (R.statement_type_bridge h hx).mul (R'.statement_type_bridge h' hx'), ((convex_measure_prop_lem_1426 n n' j ξ val_fld_48).1.tensorLiouvilleDef_10 (R.e.prodCongr R'.e)).tensor_liouville_eq_lem_402,
    ((convex_measure_prop_lem_1426 n n' j ξ val_fld_48).2.tensorLiouvilleDef_10 (R.e.prodCongr R'.e)).tensor_liouville_eq_lem_402⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
