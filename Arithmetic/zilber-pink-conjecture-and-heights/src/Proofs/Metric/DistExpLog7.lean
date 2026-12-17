module
public import Proofs.General.AuxLeLemmas204
public import Proofs.Finset.ExpLogNnreal12
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.ZMod.ZmodFinset2
public import Proofs.Measure.MeasureZmodExpLe7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs1641
variable (L : AuxNs1641)

def optionDef_5 (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def nnrealOptionDef_2 {g : aux_sym_6503} {Lp : ℕ} (t : AuxStruct14 g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.optionDef_5 k α)).aux_sym_3831

def optionDef_89 (k : ℕ) (v : aux_sym_1797 → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → aux_sym_1797 → ℤ :=
  fun α => α.elim v fun β => L.auxDef_4538 k (L.optionDef_5 k (some β))

def optionDef_72 (c : ℤ) (k : ℕ) (v : aux_sym_1797 → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → aux_sym_1797 → ℤ :=
  fun α => α.elim v fun β => L.auxDef_2327 c k (L.optionDef_5 k (some β))


private theorem aux_eq_lem_6865 (k : ℕ) (hk : k < L.n) (v : aux_sym_1797 → ℤ) :
    L.optionDef_89 k v = fun α => α.elim v fun β => aux_sym_1850 (AuxNs4789.auxDef_832 L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (AuxNs4789.aux_eq_lem_15629 L k hk (.inl a)).symm
  · exact (AuxNs4789.aux_eq_lem_15629 L k hk (.inr b)).symm

private theorem aux_eq_lem_12869 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : aux_sym_1797 → ℤ) :
    L.optionDef_72 c k v = fun α => α.elim v fun β => aux_sym_1850 (AuxNs4789.auxDef_13575 L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (AuxNs4789.aux_eq_lem_15391 L hc k hk (.inl a)).symm
  · exact (AuxNs4789.aux_eq_lem_15391 L hc k hk (.inr b)).symm

theorem dist_eq_zero_lem_11 (hR : zmodDistExpDef) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (Lp : ℕ) (t : AuxStruct14 g Lp)
    (L : AuxNs1641) (G₀ e₀ ε₀ : ℝ), L.AuxNs1035 c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_89 k (aux_sym_1850 (L.X k))) x →
      w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_89 k (L.aux_sym_7269 k)) x' →
      dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • x')) ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_72 c' k (aux_sym_1850 (L.X k))) x →
      w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_72 c' k (L.small (L.aux_sym_6888 c') k)) x' →
      dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • x')) ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := AuxNs4789.aux_lem_25105 L
  have hτ := sc.aux_sym_3445
  have hT := sc.aux_sym_5686
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, aux_sym_2961, aux_sym_7560⟩ := t.aux_le_lem_416 (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.optionDef_5 k (some (.inr aux_sym_3336)) = L.n - k - 1 := by simp only [optionDef_5, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.optionDef_5 k none)).f i =
      (t.trunc (L.n - L.optionDef_5 k (some (.inr aux_sym_3336)))).f i + 1 := by
    rw [e1]
    exact aux_sym_2961
  have aux_sym_5848 : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.optionDef_5 k none)).f i =
      (t.trunc (L.n - L.optionDef_5 k (some (.inr aux_sym_3336)))).f i := by
    rw [e1]
    exact aux_sym_7560
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.optionDef_5 k α)).f i ≤ sc.n :=
    fun α i => (t.aux_le_lem_4793 _ i).trans ((Nat.sub_le _ _).trans hF.aux_sym_9024)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have aux_sym_8976 : (Fintype.card ((AuxNs4789.auxDef_7395 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (AuxNs4789.card_le_lem_41 L k)).trans (AuxNs4789.exp_le_lem_208 L hF (by nlinarith))
  have h_step_30432 : (Fintype.card ((AuxNs4789.auxDef_12692 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (AuxNs4789.card_le_lem_271 L k)).trans (AuxNs4789.exp_le_lem_208 L hF (by nlinarith))
  have hN : ((L.aux_sym_10933 k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (AuxNs4789.exp_le_lem_3 L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.fld_2715; omega)
      (by omega)).2
  have h_step_14865 : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.fld_1346
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have aux_sym_5010 : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have h_step_46413 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have h_step_54353 : ∀ Y : aux_sym_1797 → ℤ, aux_sym_297 (fun ω => aux_sym_1850 (L.X k) ω ≠ aux_sym_1850 (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [aux_sym_1069.aux_eq_zero_lem_86 fun ω h => h (by simp)]
    linarith
  have h_step_51751 : ∀ a : Fin k, auxDef_10189 (L.X a) ((AuxNs4789.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have h_step_54300 : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.aux_sym_10933 a : ℕ) : ℝ) ∧
      ((L.aux_sym_10933 a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact AuxNs4789.exp_le_lem_3 L hF (by have := L.fld_2715; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := AuxNs4789.aux_lem_30943 L k
    rw [dist_comm]
    refine H w sc g hF.aux_sym_7415 L.q₀ hF.fld_2985 (Fin k) (Fin (L.n - k)) aux_sym_3336 hcard
      (fun α => t.trunc (L.n - L.optionDef_5 k α)) (fun _ _ => rfl) hf l Lp hw1 aux_sym_5848 hF.aux_sym_6851
      (L.aux_sym_10933 k) ((AuxNs4789.auxDef_7395 L k)) ((AuxNs4789.auxDef_12692 L k)) (L.X k) ((AuxNs4789.low L k)) ((AuxNs4789.high L k)) aux_sym_8976 h_step_30432 ((AuxNs4789.aux_lem_2022 L k hk))
      ((AuxNs4789.auxDef_6721 L k)) ((AuxNs4789.auxDef_832 L k)) ?_ h_step_51751 ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ h_step_46413 ?_ (aux_sym_1850 (L.X k)) (L.aux_sym_7269 k)
      (AuxNs4789.of_zmod_lem_268 (AuxNs4789.aux_lem_26675 L hk)) ?_ (h_step_54353 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact AuxNs4789.aux_lem_26675 L (by have := a.2; omega)
      · exact L.aux_lem_26744 (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine AuxNs4789.aux_lem_24203 (L.aux_le_lem_1702 (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [AuxNs4789.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact h_step_54300 a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact AuxNs4789.exp_le_lem_3 L hF (by have := L.fld_2715; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.aux_le_lem_1849 hk.le ((P : ℕ) ^ sc.n)
      refine AuxNs4789.zmod_le_lem_16 L k hk ((AuxNs4789.auxDef_832 L k)) (L.auxDef_4538 k) ((AuxNs4789.aux_eq_lem_15629 L k hk)) _ E hE (hpr.trans ?_)
      have := AuxNs4789.aux_le_lem_10231 L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine AuxNs4789.aux_le_lem_8185 L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.aux_sym_8662; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.fld_459
        have := L.aux_sym_8662
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (AuxNs4789.exp_le_lem_208 L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.aux_eq_lem_1288 hk.le]
      exact AuxNs4789.of_zmod_lem_268 (L.aux_lem_26744 hk.le)
    · have e : aux_sym_1850 ((AuxNs4789.auxDef_832 L k) (.inr aux_sym_3336)) = L.aux_sym_7269 (k + 1) := by
        rw [AuxNs4789.aux_eq_lem_15629 L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.aux_le_lem_6784 hk).trans h_step_14865
    · rw [L.aux_eq_lem_6865 k hk] at hx
      exact hx
    · rw [L.aux_eq_lem_6865 k hk] at hx'
      exact hx'
  · have := AuxNs4789.aux_lem_7779 L k
    rw [dist_comm]
    refine H w sc g hF.aux_sym_7415 L.q₀ hF.fld_2985 (Fin k) (Fin (L.n - k)) aux_sym_3336 hcard
      (fun α => t.trunc (L.n - L.optionDef_5 k α)) (fun _ _ => rfl) hf l Lp hw1 aux_sym_5848 hF.aux_sym_6851
      (L.aux_sym_10933 k) ((AuxNs4789.auxDef_7395 L k)) ((AuxNs4789.auxDef_12692 L k)) (L.X k) ((AuxNs4789.low L k)) ((AuxNs4789.high L k)) aux_sym_8976 h_step_30432 ((AuxNs4789.aux_lem_2022 L k hk))
      ((AuxNs4789.auxDef_11316 L k)) ((AuxNs4789.auxDef_13575 L c' k)) ?_ h_step_51751 ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ h_step_46413 ?_ (aux_sym_1850 (L.X k))
      (L.small (L.aux_sym_6888 c') k) (AuxNs4789.of_zmod_lem_268 (AuxNs4789.aux_lem_26675 L hk)) ?_ (h_step_54353 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact AuxNs4789.aux_lem_26675 L (by have := a.2; omega)
      · have := b.2
        show AuxNs2909 (aux_sym_4713 _ (L.auxDef_2327 c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine AuxNs4789.aux_lem_11174 (m := L.aux_sym_10933 (k + 1 + b)) (by simp [AuxNs4789.auxDef_11316, h]) ?_
          rw [AuxNs4789.aux_eq_lem_15553 L c' (by omega) h]
          exact L.aux_lem_4717 hc' h
        · refine AuxNs4789.aux_lem_11174 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [AuxNs4789.auxDef_11316, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, AuxNs4789.aux_eq_lem_8045 L c' hk, AuxNs4789.aux_eq_lem_8994 L]
          exact AuxNs4789.aux_lem_23949 L
    · intro b ω ω' e
      have := b.2
      show aux_sym_4713 _ (L.auxDef_2327 c' k (k + 1 + b)) ω = aux_sym_4713 _ (L.auxDef_2327 c' k (k + 1 + b)) ω'
      simp only [AuxNs4789.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [AuxNs4789.aux_eq_lem_15553 L c' (by omega) h]
        refine AuxNs4789.aux_lem_24203 (L.aux_le_lem_1855 c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, AuxNs4789.aux_eq_lem_8045 L c' hk]
        simp only [aux_sym_4713, aux_sym_1850, e.2.2]
    · rintro (a | b)
      · exact h_step_54300 a
      · have := b.2
        simp only [AuxNs4789.auxDef_11316, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact AuxNs4789.exp_le_lem_3 L hF (by have := L.fld_2715; omega) (by omega)
        · exact AuxNs4789.exp_le_lem_3 L hF le_rfl (by have := L.fld_2715; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.aux_le_lem_3146 hc' hk.le ((P : ℕ) ^ sc.n)
      exact AuxNs4789.zmod_le_lem_16 L k hk ((AuxNs4789.auxDef_13575 L c' k)) (L.auxDef_2327 c' k) ((AuxNs4789.aux_eq_lem_15391 L hc' k hk)) _ E hE
        (hpr.trans (AuxNs4789.aux_le_lem_10231 L hF hP))
    · simp only [AuxNs4789.auxDef_11316, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine AuxNs4789.aux_le_lem_8185 L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine AuxNs4789.aux_le_lem_8185 L hF ?_
        have := L.fld_2715
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (AuxNs4789.exp_le_lem_208 L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.aux_sym_8662; omega))
    · rw [← L.aux_eq_lem_9434 hc' hk]
      exact AuxNs4789.of_zmod_lem_268 (L.aux_lem_4717 hc' hk)
    · have e : aux_sym_1850 ((AuxNs4789.auxDef_13575 L c' k) (.inr aux_sym_3336)) = L.auxDef_2327 c' k (k + 1) := by
        rw [AuxNs4789.aux_eq_lem_15391 L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (AuxNs4789.aux_le_lem_3312 fun ω h => ?_) ((L.aux_le_lem_5651 hc' hk).trans h_step_14865)
      split_ifs at h with h1
      · rwa [AuxNs4789.aux_eq_lem_15553 L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.aux_sym_6888 c') L.n = L.aux_sym_6888 c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, AuxNs4789.aux_eq_lem_8045      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [aux_sym_6888]
        ring
    · rw [L.aux_eq_lem_12869 hc' k hk] at hx
      exact hx
    · rw [L.aux_eq_lem_12869 hc' k hk] at hx'
      exact hx'

end AuxNs1641
end aux_sym_9833
