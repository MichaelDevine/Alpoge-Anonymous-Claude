module

public import Proofs.Measure.MeasureGaloisNumberFieldLe81
public import Proofs.Measure.MeasureZmodFinsetLe2
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasurableMeasureExp10
public import Proofs.Measure.MeasureGaloisNumberFieldEq42

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_218 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) :
    E.aux_sym_81 r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [AuxNs3964.aux_sym_81, aux_sym_9833.Field.zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175]
  rw [AuxNs305.AuxNs1686.aux_eq_lem_7382 E.w]

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

theorem aux_le_lem_6024 (E : AuxNs3964 L) {m r q : ℕ} (hq : E.auxDef_6628 m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem log_card_le_lem_91 (E : AuxNs3964 L) {m r q : ℕ} (h_step_12497 : aux_sym_7570 E.w E.sc m q) (hq : E.auxDef_6628 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast aux_le_lem_6024 E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h_step_12497.2

theorem log_le_lem_513 (E : AuxNs3964 L) {m r q j : ℕ} (hj : j < r) (h_step_12497 : aux_sym_7570 E.w E.sc m q)
    (hq : E.auxDef_6628 m (2 * r) q) : Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [aux_sym_9833.Field.aux_sym_8728, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (log_card_le_lem_91 E h_step_12497 hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem aux_le_lem_2934 (k : ℕ) (E : AuxNs3964 L) (hE : E.AuxNs149 (4 * k + 20)) {m r q : ℕ} (hq : E.auxDef_6628 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hW := E.aux_sym_7415.1.2
  have h_step_45884 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := hW.2.2.2.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_45884
  have h_step_19834 : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have h_step_11548 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ aux_sym_9572) h_step_19834
  have h_step_2954 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simp only [AuxNs3964.Υ]
    push_cast
    nlinarith
  have h_step_36643 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have h_step_50477 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have h_step_42166 : (1 : ℝ) ≤ E.Υ := h_step_11548.trans h_step_2954
  have h_step_22081 : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (h_step_19834.trans h_step_2954).trans (le_self_pow₀ h_step_42166 (by norm_num))
  have aux_sym_2439 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ aux_sym_2439]
  have h_step_18917 : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ h_step_18917]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have aux_sym_2708 : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ aux_sym_9572 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans h_step_36643
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left aux_sym_2708 (mul_pos h_step_50477 h_step_18917).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem aux_le_lem_8524 (k : ℕ) (E : AuxNs3964 L) (hE : E.AuxNs149 (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (aux_sym_6035 : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_36643 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) E.aux_sym_7415.1.2.2.2.1
  have h_step_10671 : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_step_37854 : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right aux_sym_9572 (sq_nonneg (E.A : ℝ))]
    · positivity
  have h_step_50908 : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have aux_sym_1012 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg h_step_37854 aux_sym_6035
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have h_step_35489 : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have h_step_45489 : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [h_step_10671]
  have h_step_15921 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) h_step_36643 _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h_step_45489]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have aux_sym_7858 : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [h_step_15921, mul_le_mul_of_nonneg_left h_step_15921 (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem aux_lem_2089 (E : AuxNs3964 L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (h_step_12497 : aux_sym_7570 E.w E.sc m q) (hq : E.auxDef_6628 m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h_step_17632 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ h_step_17632 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := log_card_le_lem_91 E h_step_12497 hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem log_finset_eq_zero_lem_2 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * r) q →
      AuxNs2909 X →
      aux_sym_2804 (E.finsetDef_11 σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 h_step_12497 hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have h_step_45997 : AuxNs2909 fun o (_ : Unit) => X o :=
    aux_sym_4366.aux_lem_29502 hX (Equiv.funUnique Unit (aux_sym_8728 E.w.D q)).symm.bijective
  obtain ⟨Ê, h_step_53101, hpr⟩ := MeasureZmodNs17.zmod_card_le_lem_4 (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) h_step_45997
  set V := Ê () with h_step_49860
  have hV : AuxNs2909 V := ((aux_iff_lem_1763 (E := Ê)).1 h_step_53101).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with h_step_20118
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with h_step_6619
  have h_step_31128 : 0 ≤ τ := by positivity
  have h_step_35642 : τ ≤ τ' := aux_le_lem_2934 k E hE hq
  have h_step_11154 : aux_sym_297 (fun o => E.aux_sym_81 r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [zmod_eq_lem_218 E r X, ne_comm, h_step_49860]
  have h_step_32216 : τ' ≤ 1 / 4 := by
    rw [h_step_6619]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * aux_sym_2300 (τ + τ') E.sc.T with h_step_52427
  have aux_sym_6822 := MeasurableMeasureNs49.aux_le_lem_9878 (c₁ := k + 3) h_step_49552 h_step_31128 h_step_35642 h_step_6619
  have aux_sym_6035 : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [h_step_52427]; linarith
  have hdist : ∀ j < r, dist (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) (aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := aux_eq_lem_5652 E (Nat.succ_le_of_lt hj) X
    have h_step_1964 : Loc (E.aux_sym_81 (j + 1) X) := by
      have e' : E.aux_sym_81 (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => zmod_eq_lem_218 E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have h_step_30044 : Loc (auxDef_7257 E (j + 1) V) := Loc.comp hV.1 (fun v c => aux_sym_27 E.P (j + 1) (v c))
    have h_step_56097 : aux_sym_297 (fun o => E.aux_sym_81 (j + 1) X o ≠ auxDef_7257 E (j + 1) V o) ≤ τ + τ' := by
      refine (aux_le_lem_857 fun o ho h => ho ?_).trans (h_step_11154.trans (by linarith))
      rw [e]
      unfold auxDef_7257
      rw [h]
    exact dist_le_of_log_card_lem_3 E.w.W h_step_1964 h_step_30044 h_step_56097 (by linarith) (log_le_lem_513 E hj h_step_12497 hq)
  have h_step_7688 := log_sqrt_le_of_dist_lem E σ X V hσ h0 hA hV aux_sym_6035 hdist
  refine h_step_7688.trans ((add_le_add_iff_left _).2 ?_)
  exact aux_le_lem_8524 k E hE (by positivity) (aux_lem_2089 E σ hσ hA h0 h_step_12497 hq) aux_sym_6035 hδ

end aux_sym_10207.AuxNs3964.AuxNs5495

end
