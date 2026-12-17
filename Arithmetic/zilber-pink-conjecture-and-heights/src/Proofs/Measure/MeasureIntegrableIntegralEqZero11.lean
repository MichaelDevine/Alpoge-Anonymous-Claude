module
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Measure.MeasurableMeasureIntegrableIff3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_eq_zero_lem_1468 {Λ : Type*} [aux_sym_7861 Λ] (x : aux_sym_6440 Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.aux_decl_3 {c} = 0 := by
  have aux_sym_8036 : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae aux_sym_8036
    (MeasureTheory.ae_restrict_of_ae (aux_sym_6440.AuxNs820.aux_eq_zero_lem_966 x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def auxDef_6264 (S : h.W.M.Sub Unit) : Prop := ∀ g : aux_sym_4202 aux_sym_247, (h.W.act.hom g).app Unit S = S

structure SumStruct4 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.auxDef_6264 (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, aux_sym_3844.aux_sym_6360 (T ⊓ A j) = aux_sym_3844.aux_sym_6360 T
  aux_sym_9193 : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.auxDef_6264 S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem aux_eq_lem_2353 (g : aux_sym_4202 aux_sym_247) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4690]
  have e0 := e 0
  have e1 := e 1
  rw [aux_sym_6440.aux_sym_8603, if_pos le_rfl] at e0
  rw [aux_sym_6440.aux_sym_8603, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem aux_eq_lem_9985 (g : aux_sym_4202 aux_sym_247) (S : h.W.M.Sub Unit) :
    g • (aux_sym_6440.aux_sym_294 S : h.W.M.F) = aux_sym_6440.aux_sym_294 ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.aux_eq_lem_2353 g
  apply aux_sym_6440.ext
  funext a
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406]
  by_cases h0 : a ≤ 0
  · rw [aux_sym_6440.aux_eq_lem_13615 _ h0, aux_sym_6440.aux_eq_lem_13615 _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [aux_sym_6440.aux_eq_lem_7326 _ (lt_of_not_ge h0) h1, aux_sym_6440.aux_eq_lem_7326 _ (lt_of_not_ge h0) h1]
    · rw [aux_sym_6440.aux_eq_lem_12890 _ (lt_of_not_ge h1), aux_sym_6440.aux_eq_lem_12890 _ (lt_of_not_ge h1), hb]

theorem aux_iff_lem_1046 (S : h.W.M.Sub Unit) : h.auxDef_6264 S ↔ aux_sym_6945 (aux_sym_6440.aux_sym_294 S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.aux_eq_lem_9985, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.aux_eq_lem_9985 g S).symm.trans (hS g))
    simpa only [aux_sym_6440.aux_eq_lem_7326 _ one_pos le_rfl] using e

theorem aux_sym_5017 (p : h.W.M.F) (hp : aux_sym_6945 p) (a : ℝ) : h.auxDef_6264 (p.step a) := fun g => by
  rw [← AuxStruct53.aux_sym_4406, ← AuxStruct53.aux_eq_lem_22, hp g]

theorem aux_lem_8902 {S T : h.W.M.Sub Unit} (hS : h.auxDef_6264 S) (hT : h.auxDef_6264 T) :
    h.auxDef_6264 (S ⊓ T) := fun g => by
  have k : aux_sym_3844.AuxNs2400 (h.W.act.hom g) := h.W.fld_1840 g
  have e := k.i_inf_eq_lem_2 (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem aux_eq_lem_8301 : aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_eq_lem_930, h.W.mass, Fintype.card_unit]; norm_num

theorem aux_le_lem_6546 (S : h.W.M.Sub Unit) : 0 ≤ aux_sym_3844.aux_sym_6360 S := by
  have := aux_sym_3844.aux_sym_4351.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [aux_sym_3844.aux_eq_zero_lem_1398] at this

theorem aux_lt_lem_802 (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < aux_sym_3844.aux_sym_6360 S := by
  have := aux_sym_3844.aux_sym_4351 (bot_lt_iff_ne_bot.2 h0)
  rwa [aux_sym_3844.aux_eq_zero_lem_1398] at this

theorem aux_le_lem_7551 (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) y := by
  rw [aux_sym_6440.integral_le_lem_47]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, aux_sym_3844.aux_eq_lem_4150]
    exact h.aux_le_lem_6546 _

theorem card_le_lem_98 (S : h.W.M.Sub Unit) (hS : h.auxDef_6264 S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ aux_sym_3844.aux_sym_6360 S := by
  have hp : aux_sym_6945 (aux_sym_6440.aux_sym_294 S : h.W.M.F) := (h.aux_iff_lem_1046 S).1 hS
  have e := h.alg_hom_card_eq_lem_3 (aux_sym_6440.aux_sym_294 S) hp (aux_sym_6440.aux_sym_294 S)
  rw [finsum_eq_sum_of_fintype, aux_sym_6440.aux_eq_lem_8348, aux_sym_3844.aux_eq_lem_4150] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (h.alg_hom_aux_3 σ (aux_sym_6440.aux_sym_294 S)) :=
    fun σ _ => h.aux_le_lem_7551 S _ fun a ha => by
      rw [alg_hom_aux_3, aux_sym_6440.aux_sym_824, aux_sym_6440.aux_eq_lem_13615 _ ha]; exact h.eq_of_alg_hom_lem_274 σ
  have h1 : aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (h.alg_hom_aux_3 1 (aux_sym_6440.aux_sym_294 S)) = aux_sym_3844.aux_sym_6360 S := by
    rw [(h.eq_of_alg_hom_lem_245 1 1 _).2, aux_sym_6440.aux_eq_lem_4130, inf_idem, aux_sym_3844.aux_eq_lem_4150]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.aux_lt_lem_802 S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem aux_eq_lem_14512 (S : h.W.M.Sub Unit) (hS : h.auxDef_6264 S) :
    ∃ S', h.auxDef_6264 S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : aux_sym_6945 (aux_sym_6440.aux_sym_294 S : h.W.M.F) := (h.aux_iff_lem_1046 S).1 hS
  obtain ⟨p', hp', h_step_19063, hsum⟩ := h.aux_eq_zero_lem_21 _ hp
  obtain ⟨a, ⟨ha0, aux_sym_4153⟩, hla⟩ := aux_eq_zero_lem_1468 (aux_sym_6440.aux_sym_294 S : h.W.M.F) 0 1 one_pos
  have aux_sym_5024 : (aux_sym_6440.aux_sym_294 S : h.W.M.F).step a = S := aux_sym_6440.aux_eq_lem_7326 _ ha0 aux_sym_4153.le
  refine ⟨p'.step (-a), h.aux_sym_5017 p' hp' _, ?_, fun T => ?_⟩
  · have hc := h_step_19063.aux_lem_330 hla
    rw [aux_sym_5024] at hc
    exact hc.inf_eq_bot
  · have hk : aux_sym_6440.AuxNs6352 (aux_sym_6440.aux_sym_294 S) p' T := hsum (aux_sym_6440.aux_sym_294 T)
    have e := (h_step_19063.aux_iff_lem_110 T).1 hk a hla
    rwa [aux_sym_5024] at e


def sumDef_217 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.auxDef_6264 (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, aux_sym_3844.aux_sym_6360 (T ⊓ A j) = aux_sym_3844.aux_sym_6360 T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem card_le_lem_79 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.sumDef_217 k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.aux_eq_lem_8301] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, aux_sym_3844.aux_sym_6360 (A j) :=
    Finset.sum_le_sum fun j _ => h.card_le_lem_98 _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem aux_exists_lem_10 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.sumDef_217 k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.auxDef_6264 S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.sumDef_217 (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', h_step_28015, hsplit⟩ := h.aux_eq_lem_14512 S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      aux_sym_3844.aux_sym_6360 (T ⊓ A j) = aux_sym_3844.aux_sym_6360 (T ⊓ (A j ⊓ S)) + aux_sym_3844.aux_sym_6360 (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) h_step_28015.le)
    have m := aux_sym_3844.aux_eq_lem_14465 (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, aux_sym_3844.aux_eq_zero_lem_1398, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact h_step_28015.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.aux_lem_8902 (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.aux_lem_8902 (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, aux_sym_3844.aux_sym_6360 (T ⊓ Function.update A j (A j ⊓ S) i) =
        aux_sym_3844.aux_sym_6360 (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, aux_sym_3844.aux_sym_6360 (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have aux_sym_8036 : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' aux_sym_8036).le)

theorem card_le_lem_26 : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.SumStruct4 k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.sumDef_217 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.aux_eq_lem_2353 g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.aux_eq_lem_8301
      rw [e0, aux_sym_3844.aux_eq_zero_lem_1398] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.sumDef_217 k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.aux_exists_lem_10 hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.sumDef_217 k A)
    (h.card_le_lem_79 hB) ⟨B, hB⟩
  omega

theorem aux_eq_lem_11579 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct4 k A) (q : h.W.M.F) (hq : aux_sym_6945 q)
    (h0 : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have h_step_31735 : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.aux_sym_5017 q hq a) j with e | e
    · exact e
    · exfalso
      have h_step_590 : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.aux_lt_lem_802 _ (hA.ne_bot j)
      have hint := aux_sym_6440.integrable_le_lem_2 (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => aux_sym_3844.aux_sym_6360 (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => aux_sym_3844.aux_sym_6360 (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (h_step_590.trans (q.anti hb))
          rw [hm]
          by_cases aux_sym_989 : b ≤ 0
          · rw [if_pos aux_sym_989, if_neg (fun hh => absurd hh.1 (not_lt.2 aux_sym_989)), sub_self]
          · rw [if_neg aux_sym_989, if_pos ⟨lt_of_not_ge aux_sym_989, hb⟩, sub_zero, aux_sym_3844.aux_eq_lem_4150]
        · have aux_sym_989 : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg aux_sym_989, sub_zero, aux_sym_3844.aux_eq_lem_4150]
          exact h.aux_le_lem_6546 _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← aux_sym_6440.integral_le_lem_47, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [h_step_31735, aux_sym_3844.aux_eq_zero_lem_1398, Finset.sum_const_zero] at e
  by_contra aux_sym_8036
  exact (h.aux_lt_lem_802 _ aux_sym_8036).ne e

theorem aux_eq_zero_lem_903 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct4 k A) (p : h.W.M.F) (hp : aux_sym_6945 p)
    (h0 : ∀ j, aux_sym_6129 p (aux_sym_6440.aux_sym_294 (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', h_step_19063, hsum⟩ := h.aux_eq_zero_lem_21 p hp
  have h_step_51736 : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) p = 0 := fun j => by rw [aux_sym_876]; exact h0 j
  have h1 : ∀ j, aux_sym_6129 (aux_sym_6440.aux_sym_294 (A j)) p' = 0 := fun j => by linarith [hsum (aux_sym_6440.aux_sym_294 (A j)), h_step_51736 j]
  have hpos := h.aux_eq_lem_11579 hA p hp h_step_51736
  have h_step_47541 := h.aux_eq_lem_11579 hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := aux_eq_zero_lem_1468 p a 0 ha
    have hc := h_step_19063.aux_lem_330 hlc
    rw [h_step_47541 (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem aux_iff_lem_667 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct4 k A) (x y : h.W.M.F) :
    (AuxNs3846 x ↔ ∀ j, aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A j)) = 0) ∧
      (∀ j, aux_sym_6129 (x ⊞₂ y) (aux_sym_6440.aux_sym_294 (A j)) = aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A j)) + aux_sym_6129 y (aux_sym_6440.aux_sym_294 (A j))) ∧
      ∀ j, |aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A j))| ≤ aux_sym_2804 (aux_sym_10645 x) := by
  have hfix : ∀ j, aux_sym_6945 (aux_sym_6440.aux_sym_294 (A j) : h.W.M.F) := fun j => (h.aux_iff_lem_1046 _).1 (hA.fixed j)
  have hpr : aux_sym_6945 (aux_sym_10645 x) := (h.eq_of_nnreal_lem_22 x x 0 1).1
  refine ⟨⟨fun hx j => (h.aux_iff_lem_2107 x).1 hx _ (hfix j), fun hx => (h.aux_iff_lem_2107 x).2 fun p hp => ?_⟩,
    fun j => (h.dist_eq_lem_15 _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : aux_sym_10645 x = 0 := h.aux_eq_zero_lem_903 hA (aux_sym_10645 x) hpr fun j => by
      rw [← h.aux_eq_lem_15013 x _ (hfix j)]; exact hx j
    rw [h.aux_eq_lem_15013 x p hp, hz, aux_sym_876, aux_eq_zero_lem_235]
  · rw [h.aux_eq_lem_15013 x _ (hfix j)]
    have hn : aux_sym_2804 (aux_sym_6440.aux_sym_294 (A j) : h.W.M.F) ≤ 1 := by
      have e : aux_sym_2804 (aux_sym_6440.aux_sym_294 (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← aux_sym_2604, aux_sym_6440.aux_eq_lem_4130, inf_idem, aux_sym_3844.aux_eq_lem_4150, ← h.aux_eq_lem_8301]
        exact aux_sym_3844.aux_sym_4351.monotone le_top
      nlinarith [aux_sym_6881 (aux_sym_6440.aux_sym_294 (A j) : h.W.M.F)]
    calc |aux_sym_6129 (aux_sym_10645 x) (aux_sym_6440.aux_sym_294 (A j))| ≤ aux_sym_2804 (aux_sym_10645 x) * aux_sym_2804 (aux_sym_6440.aux_sym_294 (A j) : h.W.M.F) := aux_le_lem_2748 _ _
      _ ≤ aux_sym_2804 (aux_sym_10645 x) * 1 := mul_le_mul_of_nonneg_left hn (aux_sym_6881 _)
      _ = aux_sym_2804 (aux_sym_10645 x) := mul_one _

end Ext

end aux_sym_9833.Field
