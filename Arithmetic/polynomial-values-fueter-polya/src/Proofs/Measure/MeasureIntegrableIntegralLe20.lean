module

public import Proofs.Measure.MeasureFilterEnnrealLe
public import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_6193 (x y : aux_sym_6440 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [aux_lem_27740]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem aux_eq_lem_2248 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x = y := by
  ext a
  exact AuxStruct315.aux_eq_lem_1841 (h a) (by rw [← aux_eq_lem_3850, ← aux_eq_lem_3850, aux_eq_lem_7538 h hm])

theorem aux_eq_lem_1030 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.aux_sym_181 ≤ x.aux_sym_181 + y.aux_sym_181) : x ⊞₂ y = z :=
  aux_eq_lem_2248 (aux_le_lem_1601 h) (by rwa [aux_eq_lem_2289])

theorem eq_of_finset_lem_225 {x y z : aux_sym_6440 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine aux_eq_lem_1030 (fun s t => ?_) (by simp only [aux_eq_lem_2289, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [aux_lem_27740]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, aux_sym_7861.i_sup_eq_lem_11 (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := aux_le_lem_6193 y z (c - t - a) t
  have h₃ := aux_le_lem_6193 x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_nhds_lem_152 (y : aux_sym_6440 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := aux_sym_7861.tendsto_nhds_lem_204 y.anti
  rwa [y.bot, aux_sym_7861.val_bot] at this

theorem of_sum_lem_44 {L' J : Type*} [aux_sym_7861 L'] [Fintype J] (y : J → aux_sym_6440 L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, aux_sym_127 L - val (s a) ≤ ∑ j, (aux_sym_127 L' - val ((y j).step a))) : AuxNs639 s := by
  have aux_sym_6589 : Antitone fun a => val (s a) := fun a b h => aux_sym_5520 (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine AuxStruct315.aux_eq_lem_1841 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_nhds_lem_297 (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := aux_sym_5520 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine aux_sym_7861.aux_eq_lem_10454 ?_
    have lim : Tendsto (fun n : ℕ => aux_sym_127 L - ∑ j, (aux_sym_127 L' - val ((y j).step (-n)))) atTop (𝓝 (aux_sym_127 L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_nhds_lem_126 (y j)).const_sub (aux_sym_127 L')).const_sub (aux_sym_127 L)
    refine le_of_tendsto' lim fun n => ?_
    have := aux_sym_5520 (le_iSup s (-n))
    linarith [lo (-n)]
  · refine aux_sym_7861.aux_eq_lem_16269 ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_nhds_lem_152 (y j)
    exact ge_of_tendsto' lim fun a => (aux_sym_5520 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_fld)
      (measurable_id.mul aux_sym_6589.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (aux_sym_10201 _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_fld_2).neg
      (measurable_id.mul (measurable_const.sub aux_sym_6589.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (aux_sym_630 _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem integral_le_lem_2 (x : aux_sym_6440 L) : x.aux_sym_181 = ∫ a, (val (x.step a) - if a ≤ 0 then aux_sym_127 L else 0) := by
  simpa [aux_eq_lem_4087, aux_eq_lem_2372, aux_sym_127] using integral_le_lem_47 ⊤ x

theorem aux_le_lem_4862 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) : |x.aux_sym_181| ≤ aux_sym_2804 x := by
  have h := aux_le_lem_2748 (aux_sym_294 (⊤ : L)) x
  have h₁ : aux_sym_2804 (aux_sym_294 (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (aux_sym_6881 _) zero_le_one).1 (by rw [aux_eq_lem_10643, one_pow]; exact hm)
  rwa [h₁, aux_eq_lem_4087, aux_eq_lem_2372, one_mul, one_mul] at h

end aux_sym_6440
end aux_sym_4249
