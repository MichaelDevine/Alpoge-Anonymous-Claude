import Proofs.Finset.ExpLogNnreal4
import Proofs.Metric.TraceDistLogLe
import Proofs.Metric.DistExpLogLe3
import Proofs.Metric.TraceDistLogLe2
import Proofs.Topology.PrimeFilterDistEqZero

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem aux_lem_21245 (hs : NnrealCardStruct K dep τ) :
    auxDef_2870 (fun β : aux_sym_788 dep => auxDef_11022 K dep τ (β, false))
      fun β => (.inr (β, true) : auxDef_689 K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (aux_injective_lem_316 hs e),
    fun β β' => aux_ne_lem_94 (K := K) β β' (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β))⟩

omit [DecidableEq ι] in
private theorem of_nnreal_lem_347 (hs : NnrealCardStruct K dep τ) (ω : ι → ℝ≥0) (β : aux_sym_788 dep)
    (hω : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)) :
    (fun j => (nnrealDef_115 K dep τ + nnrealDef_173 K dep τ ω) (auxDef_11022 K dep τ (β, false), j)) =
      fun j => (nnrealDef_115 K dep τ + nnrealDef_173 K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, aux_lem_12731 hs, (eq_zero_of_nnreal_lem_18 ω).1]
  simp [nnrealDef_115, nnrealDef_173, nnrealDef_117, hω]

namespace AuxNs2605
variable {R : aux_sym_4113 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem dist_log_le_of_nnreal_lem_3 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (hg : AuxNs2605 R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : aux_sym_4202) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : auxDef_8549 (auxDef_14037 g R.Z) (aux_sym_10771 (auxDef_7645 K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.nnrealDef_83 q m ω) (R.nnrealDef_83 q m ω) ≤
      K.auxDef_10380 10 * K.J := by
  have h_step_26710 := h.aux_le_lem_8925 (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.aux_le_lem_8804 (i := 0) (j := j + 1) j.succ_pos
  have hw := R.fld_1797.aux_sym_5842 h (R.fld_2411 ω) (le_trans (by norm_num) (hQ 59))
  have h_step_41195 := (hw.smul h g R.aux_sym_662.1).aux_lem_20695 (i := 99) h hoff
  have h_step_41478 := (AuxNs3387.iff_of_nnreal_lem_9 _ _ _ _ _ _ _
    (aux_lem_21245 hs) fun β => ?_).1 h_step_41195
  · have aux_sym_9871 := (AuxNs3387.of_card_lem_104 h (Z' := R.Z) g R.aux_sym_662 (fun x => (aux_le_lem_213 h x).2)
      (card_le_lem_233 h hs).1).2.1
    have hd := h_step_41478.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.auxDef_10380 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have h_step_2240 : dist (g • R.nnrealDef_83 q m ω) (R.nnrealDef_83 q m ω) ≤ m * (7 * K.auxDef_10380 60) := by
      unfold aux_sym_4113.nnrealDef_83
      rw [← (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 AuxNs423.o).1]
      refine ((A.pl q).dist_le_lem_381 _ _).trans ?_
      rw [AuxStruct53.eq_of_nnreal_lem_290, ← AuxStruct53.aux_eq_lem_22, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.auxDef_12364 := hg.hi.trans (sub_le_self _ h.aux_sym_2227.1)
    have h_step_43772 := h.aux_le_lem_731 (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.nnrealDef_83 q m ω) (R.nnrealDef_83 q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.auxDef_10380 60) := by
          nlinarith [mul_le_mul_of_nonneg_left h_step_2240 aux_sym_5417]
      _ ≤ K.auxDef_12364 * (7 * K.auxDef_10380 60) := by gcongr
      _ = 7 * (K.auxDef_10380 73 * K.J) := by rw [mul_left_comm, K.aux_eq_lem_12789]
      _ ≤ K.auxDef_10380 10 * K.J := by nlinarith [h.aux_lt_lem_956, h.aux_lt_lem_1327 73]
  · by_cases hω : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
    · exact .inr fun l => (congrArg (aux_sym_5807 · l) (of_nnreal_lem_347 hs ω β hω)).le
    · exact .inl (hz _ hω)

end AuxNs2605

theorem AuxNs3387.AuxNs1447.eq_zero_of_exp_nnreal_lem_3 (h : K.AuxNs1447) (hs : NnrealCardStruct K dep τ)
    (aux_sym_9663 : List (ι → ℝ≥0)) (M : ℤ) (h_step_54306 : aux_sym_9663.length ≤ K.Q) (hM : M ≠ 0)
    (h_step_35219 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : AuxNs97 K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ aux_sym_9663, (∀ l, ω l = τ l ∨ ω l = 0) → a.distLogNnrealDef_6 ω := by
  have hu := h.aux_sym_3841
  obtain ⟨R⟩ := h.aux_nonempty_lem_92 hs
  obtain ⟨q, m, hg, hdvd, h_step_33664⟩ := h.mem_of_exp_nnreal_lem hs R aux_sym_9663 M h_step_54306 hM h_step_35219
  obtain ⟨aux_sym_4200, move, aux_sym_4717, hoff⟩ := hg.aux_lem_10226 hu hs
  have aux_sym_10411 (β : aux_sym_788 dep) : auxDef_10393 K dep (auxDef_11022 K dep τ (β, true)) + K.aux_sym_6269 ≤
      auxDef_10393 K dep (auxDef_11022 K dep τ (β, false)) := by
    have htop := (aux_le_lem_6698 hs (G.aux_sym_788.aux_sym_73 β)).2.1
    have : 0 ≤ (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) * K.auxDef_12364 := by
      have := hu.aux_lt_lem_59; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.aux_lt_lem_956; positivity
    change K.aux_sym_6269 + K.aux_sym_6269 ≤ auxDef_10393 K dep (aux_decl_713 K dep β (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)))
    rw [aux_eq_lem_3610 β htop]
    linarith [hu.aux_sym_2227.2.2.2.1]
  refine ⟨⟨q, R.aux_decl_422 q m, R.aux_sym_288, auxDef_10393 K dep ∘ auxDef_11022 K dep τ,
    fun l => m * auxDef_2913 K τ l, move, hg.mem, ((A.pl q).dist_nnreal_eq_zero_lem _ 0).2.1, R.fld_1525,
    fun _ => aux_le_lem_213 hu _, aux_sym_10411, aux_sym_4200, aux_sym_4717, fun z hz => (hoff z hz).2, hg.aux_lem_22723 hu hs,
    hg.aux_lem_8162 hu hs, hg.aux_lem_5586 hu hs, hg.aux_lem_32892 hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.nnrealDef_83 q m ω, ((A.pl q).dist_nnreal_eq_zero_lem _ 0).2.1, hg.of_nnreal_lem_403 hu hs ω hτ (h_step_33664 ω hω),
      fun z hz h_step_26269 => hg.dist_log_le_of_nnreal_lem_3 hu hs ω z _ h_step_26269 (hoff z hz).1⟩⟩

end aux_sym_4781.AuxStruct286
