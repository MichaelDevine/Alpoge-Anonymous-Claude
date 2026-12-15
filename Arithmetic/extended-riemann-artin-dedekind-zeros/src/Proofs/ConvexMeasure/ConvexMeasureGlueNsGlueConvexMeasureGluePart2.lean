module

public import Proofs.ConvexMeasure.ConvexMeasureGlueNsConvexMeasureEqPart2
public import Proofs.CoreArithmetic.ConvexMeasureGlueNsCoreArithmeticNs3032Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2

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
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : logDef_70 Y I j / 2 ^ j - artinGaloisDef_934 I Y = (logDef_70 Y I j - 2 ^ j * artinGaloisDef_934 I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem tendsto_log_le_lem (c : ConvexMeasureNs434 I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (ConvexMeasureGlueNs2 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (ConvexMeasureGlueNs2 c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := zmod_eq_of_lin_indep_lem_2 hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((tendsto_eq_lem_600 I (c.Y i.castSucc)).sub (tendsto_eq_lem_600 I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem log_sum_eq_zero_lem {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlaneR2) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem convex_measure_mem_lem_396 {S : Set EuclideanPlaneR2} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with polynomial_rings_eq_lem_496 | polynomial_rings_eq_lem_496
  · obtain rfl : a = 0 := le_antisymm (polynomial_rings_eq_lem_496 ▸ hab) ha
    rw [log_sum_eq_zero_lem rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha polynomial_rings_eq_lem_496.le, div_le_one_of_le₀ hab polynomial_rings_eq_lem_496.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace ConvexMeasureGlueNs2
variable {c : ConvexMeasureNs434 I} {n : Fin c.q → ℕ} (R : ConvexMeasureGlueNs2 c j n) {x : ConvexMeasureNs406 matrixDef_658} {ξ : Fin c.q → ℝ}
include R

theorem log_le_of_sum_lem_2 (m : Fin (c.q + 1)) :
    logDef_70 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, combinatorics_graph_eq_zero_lem_554]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show logDef_70 (c.Y k.castSucc) I j = logDef_70 (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem log_sum_mem_lem_20 (h : c.ConvexMeasureNs412 x ξ) : integralDef_22 x I j = absDef_16 j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      logDef_70 (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.log_le_of_sum_lem_2]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [integralDef_22, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem convex_measure_ne_zero_lem_104 (h : c.ConvexMeasureNs412 x ξ) (hx : x.CombinatoricsGraphNs34) : ((IsTensorLiouvillePropPred10 n j ξ).tensorLiouvilleDef_10 R.e).TensorLiouvilleNs146 (tensorLiouvilleDef_174 I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ matrix_linear_exists_lem_284 x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.convex_measure_mem_lem_130 (tensor_liouville_subset_lem hx))
  refine ((core_arithmetic_eq_lem_7634 n j ξ).tensorLiouvilleDef_10 R.e).IsAbsExistsPred156 (tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (log_sum_eq_zero_lem h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(absDef_16 j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -integralDef_22 x I j
    rw [R.log_sum_mem_lem_20 h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (log_sum_eq_zero_lem h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((tensor_liouville_subset_lem hx).1 _ hm)
        refine (R.convexMeasureDef_462 m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem convex_measure_exists_lem_24 (h : c.ConvexMeasureNs412 x ξ) : (tensorLiouvilleDef_174 I j x).TensorLiouvilleTellNs2 ((IsTensorLiouvillePropPred10 n j ξ).tensorLiouvilleDef_10 R.e) := by
  classical
  have hb := tensor_liouville_lt_lem_16 h.convex_measure_lt_lem_22
  let M : matrix_linear_exists_lem_284 x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let convexMeasureDef_462 : ∀ p, CMFieldProperties I j → M p := fun p ω => some (R.e ω p.2)
  let q : matrix_linear_exists_lem_284 x × Fin c.q → EuclideanPlaneR2 := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * absDef_16 j, 0]
  refine ⟨matrix_linear_exists_lem_284 x × Fin c.q, inferInstance, M, inferInstance, convexMeasureDef_462, q, ?_, fun p => ?_⟩
  · refine (tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)).IsAbsExistsPred156 (((core_arithmetic_eq_lem_7634 n j ξ).tensorLiouvilleDef_10 R.e).tensorLiouvilleDef_14 M convexMeasureDef_462 q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * absDef_16 j, 0] : EuclideanPlaneR2) = !₂[ξ i * absDef_16 j, 0]
        rw [min_self]
    · show -integralDef_22 x I j ≤ -(absDef_16 j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.log_sum_mem_lem_20 h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.convexMeasureDef_462 (x t) = ω'.convexMeasureDef_462 (x t)
        rw [hm, R.convexMeasureDef_462]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * absDef_16 j, 0] : EuclideanPlaneR2) = !₂[t * absDef_16 j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact convex_measure_mem_lem_396 ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((core_arithmetic_eq_lem_7634 n j ξ).tensorLiouvilleDef_10 R.e).core_arithmetic_exists_lem_304 hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem statement_type_bridge (h : c.ConvexMeasureNs412 x ξ) (hx : x.CombinatoricsGraphNs34) : CombinatoricsGraphNs772 (tensorLiouvilleDef_174 I j x) ((IsTensorLiouvillePropPred10 n j ξ).tensorLiouvilleDef_10 R.e) := by
  exact ⟨R.convex_measure_exists_lem_24 h, (R.convex_measure_ne_zero_lem_104 h hx).tensor_liouville_eq_lem_402⟩

end ConvexMeasureGlueNs2

section glue
variable {q q' : ℕ}

def core_arithmetic_exists_of_log_surj_lem {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem convex_measure_eq_lem_3258 {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    core_arithmetic_exists_of_log_surj_lem f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [core_arithmetic_exists_of_log_surj_lem]

theorem abs_eq_lem_996 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • core_arithmetic_exists_of_log_surj_lem f g = core_arithmetic_exists_of_log_surj_lem (y • f) (y • g) := by
  funext i
  simp only [core_arithmetic_exists_of_log_surj_lem, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sum_eq_lem_1030 (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def IsConvexMeasureIffPred10 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (core_arithmetic_exists_of_log_surj_lem n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem convex_measure_iff_lem_218 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    IsConvexMeasureIffPred10 n n' ω i = IsConvexMeasureIffPred10 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem convex_measure_prop_lem_1426 (j : ℕ) (ξ : Fin q → ℝ) (val_fld_48 : Fin q' → ℝ) :
    ((IsTensorLiouvillePropPred10 n j ξ).mul (IsTensorLiouvillePropPred10 n' j val_fld_48)).Eqv
      ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 (IsConvexMeasureIffPred10 n n')) := by
  have hd := (core_arithmetic_eq_lem_7634 n j ξ).mul (core_arithmetic_eq_lem_7634 n' j val_fld_48)
  have hg := (core_arithmetic_eq_lem_7634 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 (IsConvexMeasureIffPred10 n n')
  have polynomial_rings_lt_lem_158 : ((IsTensorLiouvillePropPred10 n j ξ).mul (IsTensorLiouvillePropPred10 n' j val_fld_48)).polynomial_rings_lt_lem_158 =
      ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10 (IsConvexMeasureIffPred10 n n')).polynomial_rings_lt_lem_158 := by
    simp only [IsTensorLiouvillePropPred10, TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.tensorLiouvilleDef_10, sum_eq_lem_1030, convex_measure_eq_lem_3258, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[core_arithmetic_exists_of_log_surj_lem ξ val_fld_48 (finSumFinEquiv p) * absDef_16 j, 0] : EuclideanPlaneR2) =
      !₂[Sum.elim ξ val_fld_48 p * absDef_16 j, 0] := fun p => by rw [convex_measure_eq_lem_3258]
  have g : ∀ p ω ω', IsConvexMeasureIffPred10 n n' ω (finSumFinEquiv p) = IsConvexMeasureIffPred10 n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [convex_measure_iff_lem_218, Equiv.symm_apply_apply]
  refine ⟨hd.IsAbsExistsPred156 hg ?_ polynomial_rings_lt_lem_158.le ?_, hg.IsAbsExistsPred156 hd ?_ polynomial_rings_lt_lem_158.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((IsConvexMeasureIffPred10 n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((IsConvexMeasureIffPred10 n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (IsConvexMeasureIffPred10 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem ConvexMeasureGlueNs2.convex_measure_exists_lem_526 {I' : Finset matrixDef_658} {c : ConvexMeasureNs434 I} {c' : ConvexMeasureNs434 I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : ConvexMeasureGlueNs2 c j n) (R' : ConvexMeasureGlueNs2 c' j n') {x x' : ConvexMeasureNs406 matrixDef_658} {ξ : Fin c.q → ℝ} {val_fld_48 : Fin c'.q → ℝ}
    (h : c.ConvexMeasureNs412 x ξ) (h' : c'.ConvexMeasureNs412 x' val_fld_48) (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    ∃ e, CombinatoricsGraphNs772 ((tensorLiouvilleDef_174 I j x).mul (tensorLiouvilleDef_174 I' j x')) e ∧
      CombinatoricsGraphNs772 e ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem n n') j (core_arithmetic_exists_of_log_surj_lem ξ val_fld_48)).tensorLiouvilleDef_10
        ((R.e.prodCongr R'.e).trans (IsConvexMeasureIffPred10 n n'))) := by
  refine ⟨_, (R.statement_type_bridge h hx).mul (R'.statement_type_bridge h' hx'), ?_⟩
  have H := convex_measure_prop_lem_1426 n n' j ξ val_fld_48
  exact ⟨(H.1.tensorLiouvilleDef_10 (Prod.map R.e R'.e)).tensor_liouville_eq_lem_402, (H.2.tensorLiouvilleDef_10 (Prod.map R.e R'.e)).tensor_liouville_eq_lem_402⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
