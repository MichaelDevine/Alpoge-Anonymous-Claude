module

public import Proofs.Measure.MeasureZmodPrimeEq6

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
theorem aux_le_lem_7088 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : aux_sym_1324 (R.E s) (R.E s) ≤ aux_sym_1324 (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).aux_le_lem_823 (R.compat s hs t ht) (aux_sym_9629 _)
  rwa [R.aux_sym_8686 s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_30406 {t} (ht : t ∈ D) {W} (h₀ : AuxNs415 P₀ W) (h : AuxNs415 (R.E t) W) : AuxNs415 (R.Q t) W :=
  (R.sum t ht).aux_sym_258 h₀ (of_nnreal_lem_451 h _)

theorem aux_lem_244 {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, AuxNs6770 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, AuxNs415 (R.E (u k)) W) → AuxNs415 Y W := by
  let G : ℕ → ℝ := fun k => aux_sym_1324 (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.aux_le_lem_7088 (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact aux_sym_4739 _⟩
  have h_step_38345 : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [dist_eq_lem_143, R.aux_sym_8686 _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := aux_lem_21994 _ (fun m k => R.compat _ (hD m) _ (hD k)) h_step_38345
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem aux_lem_25395 (hD : Dense D) : ∃ R' : AuxNs451 X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => aux_sym_1324 (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu h_step_51465 hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE h_step_7328 using fun t => R.aux_lem_244 (hu t).antitone fun k => (h_step_51465 t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (h_step_51465 t k).2
  have aux_sym_10534 : ∀ t k, t < u t k := fun t k => (h_step_51465 t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have aux_sym_10316 : ∀ t, ∀ d ∈ D, AuxNs415 (E t) (R.E d) := fun t d hd => h_step_7328 t _ fun k => R.compat _ (uD t k) d hd
  have aux_sym_9789 : ∀ s t, AuxNs415 (E s) (E t) := fun s t => h_step_7328 s _ fun k => (aux_sym_10316 t _ (uD s k)).symm
  have c₀ : ∀ t, AuxNs415 (E t) P₀ := fun t => h_step_7328 t _ fun k => R.fld_1988 _ (uD t k)
  have aux_sym_1945 : ∀ t m k, AuxNs415 (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    of_filter_lem_2 ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (aux_sym_1945 t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => aux_sym_9629 _) (hE t) (aux_lem_315 _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    of_filter_lem_2 (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (aux_sym_10534 t k).le)) (fun _ _ => aux_sym_9629 _)
      (fun _ k => R.compat d hd _ (uD t k)) (aux_sym_1945 t) (aux_lem_315 _) (hE t)
  have h_step_29889 : ∀ t, ∀ d ∈ D, t < d → aux_sym_1324 (E t) (R.E d) = aux_sym_1324 (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).aux_sym_1324 _) ((hE t).aux_lem_31733.congr'
      ((ev h).mono fun k hk => (R.aux_sym_8686 _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → aux_sym_1324 (E t) (E t) ≤ aux_sym_1324 (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).aux_lem_31733 ((ev h).mono fun k hk => R.aux_le_lem_7088 (uD t k) hd hk.le)
  have hs : ∀ t, AuxNs415 P₀ (((p : ℝ≥0) - 1) • E t) := fun t => of_nnreal_lem_12 (c₀ t).symm _
  have hQ : ∀ t, AuxNs6770 (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    aux_lem_17148 (fun k => R.sum _ (uD t k)) (aux_lem_16033 _) (aux_lem_315 _) (of_nnreal_lem_300 tendsto_const_nhds (hE t))
  have h_step_32536 : ∀ t k, AuxNs415 (R.Q (u t k)) X := fun t k => R.aux_lem_30406 (uD t k) R.aux_sym_4771 (R.base _ (uD t k))
  have h_step_51833 : ∀ t m k, AuxNs415 (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.aux_lem_30406 (uD t m) (R.aux_lem_30406 (uD t k) (aux_sym_9629 _) (R.fld_1988 _ (uD t k))).symm
      (R.aux_lem_30406 (uD t k) (R.fld_1988 _ (uD t m)).symm (aux_sym_1945 t k m)).symm
  let R' : AuxNs451 X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      aux_sym_4771 := R.aux_sym_4771
      base := fun t _ => h_step_7328 t _ fun k => R.base _ (uD t k)
      fld_1988 := fun t _ => c₀ t
      compat := fun s _ t _ => aux_sym_9789 s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.aux_sym_169 _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (aux_sym_9789 s t)
      aux_sym_8686 := fun s _ t _ h => by
        have := (hE t).aux_sym_1324 (E s)
        simp only [aux_eq_lem_15095 _ (E s), h_step_29889 s _ (uD t _) (h.trans_lt (aux_sym_10534 t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (aux_sym_4739 _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (aux_sym_10534 t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => aux_lem_16033 _
      lower := fun t _ =>
        of_filter_lem_2 (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (aux_sym_9629 X).smul _ _)
          (fun _ k => of_nnreal_lem_451 (h_step_32536 t k).symm _) (h_step_51833 t)
          (of_nnreal_lem_300 ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (aux_lem_315 X)) (hQ t)
      upper := fun t _ h =>
        of_filter_lem_2 (.of_forall fun k => R.upper _ (uD t k) (h.trans (aux_sym_10534 t k).le)) (h_step_51833 t)
          (fun m _ => of_nnreal_lem_12 (h_step_32536 t m) _) (fun _ _ => (aux_sym_9629 X).smul _ _) (hQ t)
          (of_nnreal_lem_300 ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (aux_lem_315 X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.aux_le_lem_7088 trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).aux_lem_31733.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (aux_sym_10534 t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end AuxNs451

end aux_sym_4249.aux_sym_1256.AuxNs4545
