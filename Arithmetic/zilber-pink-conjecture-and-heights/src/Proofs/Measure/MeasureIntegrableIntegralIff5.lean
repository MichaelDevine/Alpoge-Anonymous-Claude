module

public import Proofs.Measure.MeasurableMeasureIntegrableIff3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

variable {x x' : aux_sym_6440 L}

theorem aux_sym_6701 (h : aux_sym_9799 x x') (z : aux_sym_6440 L) : AuxNs5301 x x' z ↔ aux_sym_6129 z x + aux_sym_6129 z x' = 0 := by
  set d : ℝ → ℝ := fun a => aux_sym_6129 (aux_sym_294 (z.step a)) x + aux_sym_6129 (aux_sym_294 (z.step a)) x'
  have e : (fun a => aux_sym_6129 (aux_sym_294 (z.step a)) x - (if a ≤ 0 then x.aux_sym_181 else 0)) +
      (fun a => aux_sym_6129 (aux_sym_294 (z.step a)) x' - if a ≤ 0 then x'.aux_sym_181 else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, aux_eq_lem_3383 h]; split_ifs <;> ring
  have hi : Integrable d := ((integrable_le_lem_5 z x).add (integrable_le_lem_5 z x')).congr e
  have he : aux_sym_6129 z x + aux_sym_6129 z x' = ∫ a, d a := by
    rw [integral_lem_11 z x, integral_lem_11 z x',
      ← integral_add (integrable_le_lem_5 z x) (integrable_le_lem_5 z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact eq_of_measure_tendsto_lem (measure_of_integrable_integral_lem hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => aux_le_lem_7342 h _) (by simp [h0]))
      ((tendsto_nhds_lem_294 z x a).add (tendsto_nhds_lem_294 z x' a)) tendsto_const_nhds

private theorem aux_lem_3619 (x x' : aux_sym_6440 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := integrable_le_lem_2 S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (integrable_le_lem_2 S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [integral_le_lem_47 S x, integral_le_lem_47 S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem aux_eq_lem_15810 (h : aux_sym_9799 x x') (S : L) {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (aux_lem_10401 h ha).inf_eq_bot.le)
  have := AuxStruct315.aux_sym_4634 (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, aux_sym_7861.val_bot] at this
  linarith

theorem aux_iff_lem_127 (h : aux_sym_9799 x x') (S : L) :
    AuxNs6352 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := aux_lem_3619 x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [aux_eq_zero_lem_966 x] with a ha
    linarith [aux_eq_lem_15810 h S ha, AuxStruct315.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold AuxNs6352
  rw [he]
  constructor
  · intro h0 a
    have hae := measure_of_integrable_integral_lem hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine le_of_tendsto_nhds_lem_16 (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((tendsto_nhds_lem_121 S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := AuxStruct315.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro aux_sym_6589
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (aux_sym_6589 a)))

theorem aux_iff_lem_110 (h : aux_sym_9799 x x') (S : L) : AuxNs6352 x x' S ↔
    ∀ a, x.aux_decl_3 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have aux_sym_6589 := (aux_iff_lem_127 h S).1 hS a
    rw [← aux_eq_lem_15810 h S ha] at aux_sym_6589
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (AuxStruct315.strict hlt).not_ge aux_sym_6589).symm
  · intro hS
    refine ((aux_lem_3619 x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [aux_eq_zero_lem_966 x] with a ha
    rw [← aux_eq_lem_15810 h S ha, ← hS a ha, sub_self]; rfl

theorem aux_lem_31950 (h : aux_sym_9799 x x') {S T : L} (hS : AuxNs6352 x x' S)
    (hT : AuxNs6352 x x' T) : AuxNs6352 x x' (S ⊔ T) ∧ AuxNs6352 x x' (S ⊓ T) := by
  have h1 := aux_le_lem_735 x S T
  have h2 := aux_le_lem_735 x' S T
  have h3 := aux_le_lem_7342 h (aux_sym_294 (S ⊔ T))
  have h4 := aux_le_lem_7342 h (aux_sym_294 (S ⊓ T))
  unfold AuxNs6352 at *
  constructor <;> linarith

theorem aux_subset_lem_98 (h : aux_sym_9799 x x') : AuxNs6352 x x' ⊥ ∧ AuxNs6352 x x' ⊤ ∧
    SupClosed {S | AuxNs6352 x x' S} ∧ InfClosed {S | AuxNs6352 x x' S} ∧
    AuxStruct315.aux_decl_224 {S | AuxNs6352 x x' S} ⊆ {S | AuxNs6352 x x' S} := by
  refine ⟨(aux_iff_lem_110 h ⊥).2 fun a _ => by simp,
    (aux_iff_lem_110 h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (aux_lem_10401 h ha).sup_eq_top],
    fun S hS T hT => (aux_lem_31950 h hS hT).1, fun S hS T hT => (aux_lem_31950 h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | AuxNs6352 x x' S}, AuxStruct315.aux_decl_247 S b < ε at hS
  show aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 S) x'| ≤ (aux_sym_2804 x + aux_sym_2804 x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : aux_sym_6129 (aux_sym_294 T) x + aux_sym_6129 (aux_sym_294 T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (aux_sym_6881 x)
    have := mul_le_mul_of_nonneg_left hs (aux_sym_6881 x')
    obtain ⟨a1, a2⟩ := abs_le.1 (aux_le_lem_3639 S T x)
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := abs_le.1 (aux_le_lem_3639 S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem aux_lem_24368 (h : aux_sym_9799 x x') (φ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hφ' : AuxNs1460 fun a => -φ (-a))
    {S : L} (hS : AuxNs6352 x x' S) : AuxNs6352 (aux_sym_6440.comp φ hφ x) (aux_sym_6440.comp _ hφ' x') S := by
  rw [aux_iff_lem_127 (aux_lem_15066 h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases aux_sym_3246 : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (aux_sym_3246 b))))]
      linarith [aux_sym_10201 (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [aux_sym_10201 (S ⊓ A)]
    push Not at aux_sym_3246 hnone
    obtain ⟨aux_sym_3389, aux_sym_989⟩ := aux_sym_3246
    obtain ⟨aux_sym_8407, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨aux_sym_3389, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have aux_sym_6589 := (aux_iff_lem_127 h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (le_of_tendsto_nhds_lem_16 (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((tendsto_nhds_lem_121 S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [aux_sym_6589 c, AuxStruct315.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [AuxStruct315.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (le_of_tendsto_nhds_lem_16 (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (tendsto_nhds_lem_121 S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨aux_sym_8407, hb1⟩ (show t < -c by linarith)
        have := aux_sym_6589 (-c)
        rw [neg_neg] at this
        linarith [AuxStruct315.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [AuxStruct315.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [aux_sym_9987, aux_sym_9987]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end aux_sym_4249.aux_sym_6440.AuxNs820
