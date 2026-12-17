module

public import Proofs.Measure.MeasureIntegralEventuallyEqZero
public import Proofs.Matrix.MatrixFinsetOptionDefs
public import Proofs.Matrix.MatrixTendstoEventually6

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs559
variable {I : Finset auxDef_9505} {j : ℕ}

structure AuxNs2091 (c : AuxNs1512 I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : aux_sym_8238 I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = aux_sym_9555 (c.Y i.castSucc) I j - aux_sym_9555 (c.Y i.succ) I j
  aux_sym_5829 : ∀ m ω ω', ω.aux_sym_5829 (c.Y m) = ω'.aux_sym_5829 (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_nhds_of_finset_lem_8 (I : Finset auxDef_9505) (Y : aux_sym_384 auxDef_9505) :
    Tendsto (fun j => aux_sym_9555 Y I j / 2 ^ j) atTop (𝓝 (aux_sym_6188 I Y)) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_125 I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (aux_sym_6188 I Y)]
  exact hC Y j hj

theorem log_lem_15 (c : AuxNs1512 I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (AuxNs2091 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (AuxNs2091 c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := aux_lem_30523 hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendsto_nhds_of_finset_lem_8 I _).sub (tendsto_nhds_of_finset_lem_8 I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem convex_mem_lem_2 {S : Set AuxNs119} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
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

private theorem aux_eq_zero_lem_1650 {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : AuxNs119) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace AuxNs2091
variable {c : AuxNs1512 I} {n : Fin c.q → ℕ} (R : AuxNs2091 c j n) {x : aux_sym_1917 auxDef_9505} {ξ : Fin c.q → ℝ}
include R

theorem log_sum_le_lem_48 (m : Fin (c.q + 1)) :
    aux_sym_9555 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, aux_eq_zero_lem_1922]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem aux_eq_lem_7180 (h : c.AuxNs1460 x ξ) : integralFinsetDef_2 x I j = aux_sym_197 j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), aux_sym_9555 (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.log_sum_le_lem_48]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [integralFinsetDef_2, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem aux_lem_17558 (h : c.AuxNs1460 x ξ) (hx : x.AuxNs392) : ((aux_sym_9899 n j ξ).aux_sym_254 R.e).aux_sym_7606 (aux_sym_10296 I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ aux_sym_2134 x := fun i hi =>
    h.mem_of_finset_lem_33 (aux_lem_1691 hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((option_lem_7 n j ξ).aux_sym_254 R.e).aux_sym_4418 (option_of_finset_lem I j x (aux_sym_2134 x)) ?_ (neg_le_neg (R.aux_eq_lem_7180 h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (aux_eq_zero_lem_1650 hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (aux_eq_zero_lem_1650 hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have aux_sym_9320 : ω.aux_sym_5829 (x (ξ i)) = ω'.aux_sym_5829 (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at aux_sym_9320
        exact (R.aux_sym_5829 m ω ω').1 aux_sym_9320 i ((hle i).2 le_rfl)

theorem aux_lem_1622 (h : c.AuxNs1460 x ξ) : (aux_sym_10296 I j x).AuxNs1515 ((aux_sym_9899 n j ξ).aux_sym_254 R.e) := by
  classical
  have h_step_28062 : ∀ t ∈ aux_sym_2134 x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (aux_subset_lem_89 h.aux_lt_lem_116 ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨aux_sym_2134 x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * aux_sym_197 j, 0], ?_, ?_⟩
  · refine (option_of_finset_lem I j x (aux_sym_2134 x)).aux_sym_4418 (((option_lem_7 n j ξ).aux_sym_254 R.e).aux_decl_346 _ _ _) ?_
      (neg_le_neg (R.aux_eq_lem_7180 h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (h_step_28062 t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * aux_sym_197 j, 0] : AuxNs119)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (h_step_28062 t t.2).1
        change ω.aux_sym_5829 (x t) = ω'.aux_sym_5829 (x t)
        rw [hm, R.aux_sym_5829]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * aux_sym_197 j, 0] : AuxNs119)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      convex_mem_lem_2 ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (h_step_28062 t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((option_lem_7 n j ξ).aux_sym_254 R.e).aux_eq_lem_3492 hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem aux_sym_1626 (h : c.AuxNs1460 x ξ) (hx : x.AuxNs392) : aux_sym_7859 (aux_sym_10296 I j x) ((aux_sym_9899 n j ξ).aux_sym_254 R.e) :=
  ⟨R.aux_lem_1622 h, (R.aux_lem_17558 h hx).aux_lem_13947⟩

end AuxNs2091

section glue
variable {q q' : ℕ}

def aux_sym_229 {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem aux_eq_lem_7124 {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    aux_sym_229 f g (finSumFinEquiv p) = Sum.elim f g p := by rw [aux_sym_229, Equiv.symm_apply_apply]

theorem aux_eq_lem_10783 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • aux_sym_229 f g = aux_sym_229 (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, aux_eq_lem_7124] <;> rfl

theorem sum_eq_lem_359 (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def auxDef_6712 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (aux_sym_229 n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem aux_iff_lem_1201 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    auxDef_6712 n n' ω i = auxDef_6712 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem aux_lem_26958 (j : ℕ) (ξ : Fin q → ℝ) (aux_sym_444 : Fin q' → ℝ) :
    ((aux_sym_9899 n j ξ).mul (aux_sym_9899 n' j aux_sym_444)).Eqv ((aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 (auxDef_6712 n n')) := by
  have h₁ := (option_lem_7 n j ξ).mul (option_lem_7 n' j aux_sym_444)
  have h₂ := (option_lem_7 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 (auxDef_6712 n n')
  have hw : ((aux_sym_9899 n j ξ).mul (aux_sym_9899 n' j aux_sym_444)).aux_sym_6643 = (aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_6643 := by
    simp only [aux_sym_340.mul, aux_sym_9899, sum_eq_lem_359 (q := q) (q' := q'), aux_eq_lem_7124, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 (auxDef_6712 n n')).d (some (finSumFinEquiv p)) =
      ((aux_sym_9899 n j ξ).mul (aux_sym_9899 n' j aux_sym_444)).d (p.map some some) := fun p => by
    change (!₂[aux_sym_229 ξ aux_sym_444 (finSumFinEquiv p) * aux_sym_197 j, 0] : AuxNs119) = _
    rw [aux_eq_lem_7124]
    cases p <;> rfl
  refine ⟨h₁.aux_sym_4418 h₂ ?_ hw.le ?_, h₂.aux_sym_4418 h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((auxDef_6712 n n').injective (hω none rfl))
    · have := (aux_iff_lem_1201 n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((auxDef_6712 n n').injective (hω none rfl))
    · have := (aux_iff_lem_1201 n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (auxDef_6712 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (aux_iff_lem_1201 n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem AuxNs2091.exists_of_finset_lem_12 {I' : Finset auxDef_9505} {c : AuxNs1512 I} {c' : AuxNs1512 I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : AuxNs2091 c j n) (R' : AuxNs2091 c' j n') {x x' : aux_sym_1917 auxDef_9505} {ξ : Fin c.q → ℝ} {aux_sym_444 : Fin c'.q → ℝ}
    (h : c.AuxNs1460 x ξ) (h' : c'.AuxNs1460 x' aux_sym_444) (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    ∃ e, aux_sym_7859 ((aux_sym_10296 I j x).mul (aux_sym_10296 I' j x')) e ∧
      aux_sym_7859 e ((aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 ((R.e.prodCongr R'.e).trans (auxDef_6712 n n'))) :=
  ⟨_, (R.aux_sym_1626 h hx).mul (R'.aux_sym_1626 h' hx'), ((aux_lem_26958 n n' j ξ aux_sym_444).1.aux_sym_254 (R.e.prodCongr R'.e)).aux_lem_13947,
    ((aux_lem_26958 n n' j ξ aux_sym_444).2.aux_sym_254 (R.e.prodCongr R'.e)).aux_lem_13947⟩

end aux_sym_4249.AuxNs65.AuxNs559
