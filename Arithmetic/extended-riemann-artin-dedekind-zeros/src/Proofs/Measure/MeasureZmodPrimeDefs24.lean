module

public import Proofs.Measure.MeasureZmodPrimeEq29

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

structure AuxNs451 (X P₀ : AuxNs112 a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → AuxNs112 a
  Q : ℝ → AuxNs112 a
  aux_sym_4771 : AuxNs415 P₀ X
  base : ∀ t ∈ D, AuxNs415 (E t) X
  fld_1988 : ∀ t ∈ D, AuxNs415 (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, AuxNs415 (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  aux_sym_8686 : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → aux_sym_1324 (E s) (E t) = aux_sym_1324 (E s) (E s)
  bot : ∀ t ∈ D, t < lo → aux_sym_1324 (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, AuxNs3724 P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace AuxNs451
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : AuxNs112 a} {lo : ℝ} {D : Set ℝ} (R : AuxNs451 X P₀ lo D)

theorem aux_le_lem_7088 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    aux_sym_1324 (R.E s) (R.E s) ≤ aux_sym_1324 (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have h_step_25290 : AuxNs415 W (R.E t) := hW.aux_lem_25335 hc (aux_sym_9629 _)
  linarith [hW.aux_sym_1324 hc h_step_25290, h_step_25290.aux_le_lem_2133, R.aux_sym_8686 s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_30406 {t} (ht : t ∈ D) {W} (h₀ : AuxNs415 P₀ W) (h : AuxNs415 (R.E t) W) :
    AuxNs415 (R.Q t) W :=
  (R.sum t ht).aux_sym_258 h₀ (of_nnreal_lem_451 h _)
theorem aux_lem_244 {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, AuxNs6770 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, AuxNs415 (R.E (u k)) W) → AuxNs415 Y W := by
  have hu : CauchySeq fun k => aux_sym_1324 (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.aux_le_lem_7088 (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact aux_sym_4739 _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (aux_sym_1324 (R.E (u m)) (R.E (u m))) (aux_sym_1324 (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [dist_eq_lem_143, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.aux_sym_8686 _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [aux_eq_lem_15095 (R.E (u m)) (R.E (u n)), R.aux_sym_8686 _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := aux_lem_21994 _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem aux_lem_25395 (hD : Dense D) : ∃ R' : AuxNs451 X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => aux_sym_1324 (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ h_step_22761 h_step_44830 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' h_step_42058 hc using fun t => R.aux_lem_244 (hσ t).antitone fun k => (h_step_22761 t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (h_step_44830 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → aux_sym_1324 (E' t) (E' t) ≤ aux_sym_1324 (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (h_step_42058 t).aux_lem_31733 ((ev t s h).mono fun k hk => R.aux_le_lem_7088 (h_step_22761 t k).2 hs hk.le)
  have hmono : Monotone fun t => aux_sym_1324 (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (h_step_42058 t').aux_lem_31733 (Eventually.of_forall fun k =>
      hK t _ (h_step_22761 t' k).2 (h.trans_lt (h_step_22761 t' k).1))
  have aux_sym_9789 : ∀ t W, (∀ s ∈ D, AuxNs415 (R.E s) W) → AuxNs415 (E' t) W := fun t W h =>
    hc t W fun k => h _ (h_step_22761 t k).2
  have aux_sym_10316 : ∀ t t' m n, AuxNs415 (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (h_step_22761 t m).2 _ (h_step_22761 t' n).2
  have aux_sym_6129 : ∀ s t, s < t → aux_sym_1324 (E' s) (E' t) = aux_sym_1324 (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → aux_sym_1324 (E' t) (R.E r) = aux_sym_1324 (R.E r) (R.E r) := fun r hr aux_sym_1417 =>
      tendsto_nhds_unique ((h_step_42058 t).aux_sym_1324 _) (tendsto_const_nhds.congr fun k =>
        (R.aux_sym_8686 r hr _ (h_step_22761 t k).2 (aux_sym_1417.trans (h_step_22761 t k).1).le).symm.trans (aux_eq_lem_15095 _ _))
    exact tendsto_nhds_unique ((h_step_42058 s).aux_sym_1324 (E' t)) ((h_step_42058 s).aux_lem_31733.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (h_step_22761 s k).2 hk).symm.trans (aux_eq_lem_15095 _ _)))
  have h_step_32536 : ∀ s ∈ D, AuxNs415 (R.Q s) X := fun s hs => R.aux_lem_30406 hs R.aux_sym_4771 (R.base s hs)
  have h_step_51833 : ∀ t m n, AuxNs415 (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.aux_lem_30406 (h_step_22761 t m).2 (R.aux_lem_30406 (h_step_22761 t n).2 (aux_sym_9629 P₀) (R.fld_1988 _ (h_step_22761 t n).2)).symm
      (R.aux_lem_30406 (h_step_22761 t n).2 (R.fld_1988 _ (h_step_22761 t m).2).symm (aux_sym_10316 t t n m)).symm
  have aux_sym_6792 : ∀ t, AuxNs415 P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    of_nnreal_lem_12 (aux_sym_9789 t P₀ R.fld_1988).symm _
  have hQ : ∀ t, AuxNs6770 (fun k => R.Q (σ t k)) (P₀.box _ (aux_sym_6792 t)) := fun t =>
    aux_lem_17148 (fun k => R.sum _ (h_step_22761 t k).2) (aux_lem_16033 _) (aux_lem_315 P₀)
      (of_nnreal_lem_300 tendsto_const_nhds (h_step_42058 t))
  refine ⟨⟨E', fun t => P₀.box _ (aux_sym_6792 t), R.aux_sym_4771, fun t _ => aux_sym_9789 t X R.base,
    fun t _ => aux_sym_9789 t P₀ R.fld_1988, fun s _ t _ => aux_sym_9789 s _ fun r hr =>
      (aux_sym_9789 t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (aux_sym_6129 s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => aux_lem_16033 _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.aux_sym_169 _
    exact of_filter_lem_2 ((ev s t h).mono fun k hk =>
      R.mono _ (h_step_22761 s k).2 _ (h_step_22761 t k).2 (hk.trans (h_step_22761 t k).1).le)
      (aux_sym_10316 s s) (aux_sym_10316 s t) (aux_sym_10316 t t) (h_step_42058 s) (h_step_42058 t)
  · exact tendsto_nhds_unique (h_step_42058 t).aux_lem_31733 (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (h_step_22761 t k).2 hk).symm))
  · have e := fun k => R.top _ (h_step_22761 t k).2 (h.trans (h_step_22761 t k).1.le)
    exact ⟨tendsto_nhds_unique (h_step_42058 t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (h_step_42058 t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact of_filter_lem_2 (Eventually.of_forall fun k => R.lower _ (h_step_22761 t k).2)
      (fun _ _ => (aux_sym_9629 X).smul _ _)
      (fun _ n => of_nnreal_lem_451 (h_step_32536 _ (h_step_22761 t n).2).symm _) (h_step_51833 t)
      (of_nnreal_lem_300 ((continuous_real_toNNReal.tendsto _).comp ((h_step_44830 t).min tendsto_const_nhds))
        (aux_lem_315 X)) (hQ t)
  · exact of_filter_lem_2 (Eventually.of_forall fun k => R.upper _ (h_step_22761 t k).2 (h.trans (h_step_22761 t k).1.le))
      (h_step_51833 t) (fun m _ => of_nnreal_lem_12 (h_step_32536 _ (h_step_22761 t m).2) _)
      (fun _ _ => (aux_sym_9629 X).smul _ _) (hQ t)
      (of_nnreal_lem_300 ((continuous_real_toNNReal.tendsto _).comp ((h_step_44830 t).const_mul _)) (aux_lem_315 X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((h_step_42058 t).aux_lem_31733.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (h_step_22761 t k).1)] with t' ht'
  exact (hK t' _ (h_step_22761 t k).2 ht').trans_lt hk
end AuxNs451

end aux_sym_4249.aux_sym_1256.AuxNs4545
