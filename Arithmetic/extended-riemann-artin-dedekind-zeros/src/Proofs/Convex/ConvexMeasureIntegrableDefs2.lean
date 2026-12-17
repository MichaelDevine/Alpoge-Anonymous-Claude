module

public import Proofs.Measure.MeasureIntegralEventuallyEqZero2
public import Proofs.Matrix.MatrixFinsetOptionDefs2
public import Proofs.Matrix.MatrixTendstoEventually14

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
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) one_lt_two
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun j : ℕ => C * ((j : ℝ) ^ 1 / 2 ^ j + (j : ℝ) ^ 0 / 2 ^ j))
    (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (h1.add h0).const_mul C)
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : aux_sym_9555 Y I j / 2 ^ j - aux_sym_6188 I Y = (aux_sym_9555 Y I j - 2 ^ j * aux_sym_6188 I Y) / 2 ^ j := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc _ ≤ C * (j + 1) := hC Y j hj
    _ = _ := by field_simp

theorem log_lem_15 (c : AuxNs1512 I) :
    ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (AuxNs2091 c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have H : ∀ j, #I ≤ j → ∃ n, Nonempty (AuxNs2091 c j n) := fun j hj => by
    obtain ⟨n, e, hl, he⟩ := aux_lem_30523 hj c.Y c.mono.monotone c.bot.le c.top
    exact ⟨n, ⟨⟨e, hl, he⟩⟩⟩
  choose! n hn using H
  refine ⟨n, hn, fun i => ?_⟩
  refine ((tendsto_nhds_of_finset_lem_8 I (c.Y i.castSucc)).sub (tendsto_nhds_of_finset_lem_8 I (c.Y i.succ))).congr' ?_
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem aux_eq_zero_lem_1650 {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : AuxNs119) = 0 := by
  subst h
  ext i
  fin_cases i <;> simp

private theorem convex_mem_lem_2 {S : Set AuxNs119} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S)
    (ha : 0 ≤ a) (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  rcases (ha.trans hab).eq_or_lt with aux_sym_989 | aux_sym_989
  · obtain rfl : a = 0 := le_antisymm (aux_sym_989 ▸ hab) ha
    rw [aux_eq_zero_lem_1650 rfl]
    exact subset_convexHull ℝ S h0
  · have := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0)
      (subset_convexHull ℝ S hb) (t := a / b) ⟨div_nonneg ha aux_sym_989.le, div_le_one_of_le₀ hab aux_sym_989.le⟩
    convert this using 1
    ext i
    fin_cases i <;> simp
    field_simp

namespace AuxNs2091
variable {c : AuxNs1512 I} {n : Fin c.q → ℕ} (R : AuxNs2091 c j n) {x : aux_sym_1917 auxDef_9505} {ξ : Fin c.q → ℝ}
include R

theorem log_sum_le_lem_48 (m : Fin (c.q + 1)) :
    aux_sym_9555 (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  refine Fin.reverseInduction ?_ (fun k ih => ?_) m
  · rw [c.top, aux_eq_zero_lem_1922]
    exact (Finset.sum_eq_zero fun i _ => by simp [not_le.2 (Fin.castSucc_lt_last i)]).symm
  · have hk : Real.log (n k) = ∑ i, if i = k then Real.log (n i) else 0 := by simp
    rw [show aux_sym_9555 (c.Y k.castSucc) I j = aux_sym_9555 (c.Y k.succ) I j + Real.log (n k) by
      linarith [R.log k], ih, hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [not_le.2 h, not_lt.2 h.le, h.ne]

theorem aux_eq_lem_7180 (h : c.AuxNs1460 x ξ) : integralFinsetDef_2 x I j = aux_sym_197 j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ),
      aux_sym_9555 (x t) I j = ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := by
    intro t ht
    obtain ⟨m, hm, hmi⟩ := h.eq t ht
    rw [hm, R.log_sum_le_lem_48]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator, Set.mem_Iic, hmi]
  rw [integralFinsetDef_2, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc_of_le (h.nonneg i), smul_eq_mul, sub_zero]
  · intro i _
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne

theorem aux_lem_17558 (h : c.AuxNs1460 x ξ) (hx : x.AuxNs392) : ((aux_sym_9899 n j ξ).aux_sym_254 R.e).aux_sym_7606 (aux_sym_10296 I j x) := by
  have key : ∀ i, ξ i = 0 ∨ ξ i ∈ aux_sym_2134 x := fun i =>
    (h.nonneg i).eq_or_lt.imp Eq.symm (h.mem_of_finset_lem_33 (aux_lem_1691 hx))
  refine ((option_lem_7 n j ξ).aux_sym_254 R.e).aux_sym_4418 (option_of_finset_lem I j x (aux_sym_2134 x)) ?_ ?_ ?_
  · rintro (_ | i)
    · exact .inl rfl
    · rcases key i with h0 | hm
      · exact .inl (aux_eq_zero_lem_1650 h0)
      · exact .inr ⟨some ⟨ξ i, hm⟩, rfl⟩
  · show -(aux_sym_197 j / 2 * ∑ i, ξ i * Real.log (n i)) ≤ -integralFinsetDef_2 x I j
    rw [R.aux_eq_lem_7180 h]
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · rcases key i with h0 | hm
      · exact congrArg (R.e · i) (hω none (aux_eq_zero_lem_1650 h0).symm)
      · obtain ⟨m, hm', hmi⟩ := h.eq (ξ i) ((aux_lem_1691 hx).1 _ hm)
        refine (R.aux_sym_5829 m ω ω').1 ?_ i ((hmi i).2 le_rfl)
        have e := hω (some ⟨ξ i, hm⟩) rfl
        rw [← hm']
        exact e

theorem aux_lem_1622 (h : c.AuxNs1460 x ξ) : (aux_sym_10296 I j x).AuxNs1515 ((aux_sym_9899 n j ξ).aux_sym_254 R.e) := by
  classical
  have hb := aux_subset_lem_89 h.aux_lt_lem_116
  let M : aux_sym_2134 x × Fin c.q → Type := fun p => Option (Fin (n p.2))
  let aux_sym_5829 : ∀ p, aux_sym_8238 I j → M p := fun p ω => some (R.e ω p.2)
  let q : aux_sym_2134 x × Fin c.q → AuxNs119 := fun p => !₂[min (p.1 : ℝ) (ξ p.2) * aux_sym_197 j, 0]
  refine ⟨aux_sym_2134 x × Fin c.q, inferInstance, M, inferInstance, aux_sym_5829, q, ?_, fun p => ?_⟩
  · refine (option_of_finset_lem I j x (aux_sym_2134 x)).aux_sym_4418 (((option_lem_7 n j ξ).aux_sym_254 R.e).aux_decl_346 M aux_sym_5829 q) ?_ ?_ ?_
    · rintro (_ | ⟨t, ht⟩)
      · exact .inl rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hb ht)).1
        refine .inr ⟨.inr (⟨_, ht⟩, i), ?_⟩
        show (!₂[min (ξ i) (ξ i) * aux_sym_197 j, 0] : AuxNs119) = !₂[ξ i * aux_sym_197 j, 0]
        rw [min_self]
    · show -integralFinsetDef_2 x I j ≤ -(aux_sym_197 j / 2 * ∑ i, ξ i * Real.log (n i))
      rw [R.aux_eq_lem_7180 h]
    · rintro (_ | ⟨t, ht⟩) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hmi⟩ := h.eq t (Finset.mem_filter.1 (hb ht)).2
        show ω.aux_sym_5829 (x t) = ω'.aux_sym_5829 (x t)
        rw [hm, R.aux_sym_5829]
        intro i hi
        refine Option.some_injective _ (hω (.inr (⟨t, ht⟩, i)) ?_)
        show (!₂[min t (ξ i) * aux_sym_197 j, 0] : AuxNs119) = !₂[t * aux_sym_197 j, 0]
        rw [min_eq_left ((hmi i).1 hi)]
  · obtain ⟨⟨t, ht⟩, i⟩ := p
    refine ⟨{none, some i}, fun
      | none => fun z => some (z i)
      | some i' => fun z => if hi : i' = i then some (hi ▸ z) else none, ?_, ?_⟩
    · exact convex_mem_lem_2 ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (Finset.mem_filter.1 (hb ht)).2.le (h.nonneg i)) (min_le_right _ _)
    · intro ω z hz l hl
      obtain rfl := ((option_lem_7 n j ξ).aux_sym_254 R.e).aux_eq_lem_3492 hz
      rcases hl with rfl | rfl
      · rfl
      · show (if hi : i = i then some (hi ▸ R.e ω i) else none) = some (R.e ω i)
        simp

theorem aux_sym_1626 (h : c.AuxNs1460 x ξ) (hx : x.AuxNs392) : aux_sym_7859 (aux_sym_10296 I j x) ((aux_sym_9899 n j ξ).aux_sym_254 R.e) := by
  exact ⟨R.aux_lem_1622 h, (R.aux_lem_17558 h hx).aux_lem_13947⟩

end AuxNs2091

section glue
variable {q q' : ℕ}

def aux_sym_229 {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

theorem aux_eq_lem_7124 {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    aux_sym_229 f g (finSumFinEquiv p) = Sum.elim f g p := by
  simp [aux_sym_229]

theorem aux_eq_lem_10783 (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) :
    y • aux_sym_229 f g = aux_sym_229 (y • f) (y • g) := by
  funext i
  simp only [aux_sym_229, Pi.smul_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem sum_eq_lem_359 (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  exact (finSumFinEquiv.sum_comp φ).symm.trans (Fintype.sum_sum_type _)

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def auxDef_6712 : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (aux_sym_229 n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem aux_iff_lem_1201 (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    auxDef_6712 n n' ω i = auxDef_6712 n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem aux_lem_26958 (j : ℕ) (ξ : Fin q → ℝ) (aux_sym_444 : Fin q' → ℝ) :
    ((aux_sym_9899 n j ξ).mul (aux_sym_9899 n' j aux_sym_444)).Eqv
      ((aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 (auxDef_6712 n n')) := by
  have hd := (option_lem_7 n j ξ).mul (option_lem_7 n' j aux_sym_444)
  have hg := (option_lem_7 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 (auxDef_6712 n n')
  have aux_sym_6643 : ((aux_sym_9899 n j ξ).mul (aux_sym_9899 n' j aux_sym_444)).aux_sym_6643 =
      ((aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254 (auxDef_6712 n n')).aux_sym_6643 := by
    simp only [aux_sym_9899, aux_sym_340.mul, aux_sym_340.aux_sym_254, sum_eq_lem_359, aux_eq_lem_7124, Sum.elim_inl, Sum.elim_inr]
    ring
  have pl : ∀ p, (!₂[aux_sym_229 ξ aux_sym_444 (finSumFinEquiv p) * aux_sym_197 j, 0] : AuxNs119) =
      !₂[Sum.elim ξ aux_sym_444 p * aux_sym_197 j, 0] := fun p => by rw [aux_eq_lem_7124]
  have g : ∀ p ω ω', auxDef_6712 n n' ω (finSumFinEquiv p) = auxDef_6712 n n' ω' (finSumFinEquiv p) ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) p := fun p ω ω' => by
    rw [aux_iff_lem_1201, Equiv.symm_apply_apply]
  refine ⟨hd.aux_sym_4418 hg ?_ aux_sym_6643.le ?_, hg.aux_sym_4418 hd ?_ aux_sym_6643.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨some (finSumFinEquiv (.inl a)), pl (.inl a)⟩, .inl rfl,
      .inr ⟨some (finSumFinEquiv (.inr b)), pl (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    exacts [congrArg Prod.fst ((auxDef_6712 n n').injective (hω none rfl)),
      (g (.inl a) ω ω').1 (hω (some (finSumFinEquiv (.inl a))) (pl (.inl a))),
      congrArg Prod.snd ((auxDef_6712 n n').injective (hω none rfl)),
      (g (.inr b) ω ω').1 (hω (some (finSumFinEquiv (.inr b))) (pl (.inr b)))]
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [.inr ⟨.inl (some a), (pl (.inl a)).symm⟩, .inr ⟨.inr (some b), (pl (.inr b)).symm⟩]
  · rintro (_ | i) ω ω' hω
    · exact congrArg (auxDef_6712 n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
      exacts [(g _ ω ω').2 (hω (.inl (some a)) (pl (.inl a)).symm),
        (g _ ω ω').2 (hω (.inr (some b)) (pl (.inr b)).symm)]

end glue

theorem AuxNs2091.exists_of_finset_lem_12 {I' : Finset auxDef_9505} {c : AuxNs1512 I} {c' : AuxNs1512 I'} {n : Fin c.q → ℕ}
    {n' : Fin c'.q → ℕ}
    (R : AuxNs2091 c j n) (R' : AuxNs2091 c' j n') {x x' : aux_sym_1917 auxDef_9505} {ξ : Fin c.q → ℝ} {aux_sym_444 : Fin c'.q → ℝ}
    (h : c.AuxNs1460 x ξ) (h' : c'.AuxNs1460 x' aux_sym_444) (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    ∃ e, aux_sym_7859 ((aux_sym_10296 I j x).mul (aux_sym_10296 I' j x')) e ∧
      aux_sym_7859 e ((aux_sym_9899 (aux_sym_229 n n') j (aux_sym_229 ξ aux_sym_444)).aux_sym_254
        ((R.e.prodCongr R'.e).trans (auxDef_6712 n n'))) := by
  refine ⟨_, (R.aux_sym_1626 h hx).mul (R'.aux_sym_1626 h' hx'), ?_⟩
  have H := aux_lem_26958 n n' j ξ aux_sym_444
  exact ⟨(H.1.aux_sym_254 (Prod.map R.e R'.e)).aux_lem_13947, (H.2.aux_sym_254 (Prod.map R.e R'.e)).aux_lem_13947⟩

end aux_sym_4249.AuxNs65.AuxNs559
