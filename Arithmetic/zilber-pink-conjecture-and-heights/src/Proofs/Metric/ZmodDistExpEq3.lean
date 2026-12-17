module
public import Proofs.Measure.MeasureZmodExp12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_eq_lem_11186 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : aux_sym_4518 s u = aux_sym_4518 s u' := by
  unfold aux_sym_4518
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace AuxNs1641
variable (L : AuxNs1641)

def auxDef_1363 (v : ℕ → aux_sym_1797 → ℤ) (h j : ℕ) : aux_sym_1797 → ℤ := if j < h then aux_sym_1850 (L.X j) else v j

def optionDef_64 (v : ℕ → aux_sym_1797 → ℤ) (r : ℕ) (x : aux_sym_1797 → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → aux_sym_1797 → ℤ :=
  fun α => α.elim x fun β => L.auxDef_1363 v r (L.optionDef_5 r (some β))

theorem aux_eq_lem_5450 (v : ℕ → aux_sym_1797 → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.optionDef_64 v r (L.auxDef_1363 v h r) (L.aux_sym_225 r hr j) = L.auxDef_1363 v h j := by
  unfold aux_sym_225
  split_ifs with a1 a2 a3
  · simp only [optionDef_64, Option.elim, optionDef_5, auxDef_1363, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.auxDef_1363 v r (r + 1 + (j - r - 1)) = L.auxDef_1363 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold auxDef_1363
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem dist_finset_le_lem_3 (w : AuxNs1686) {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} (t : AuxStruct14 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) (v : ℕ → aux_sym_1797 → ℤ) (aux_sym_9275 : ℕ → ℕ) [∀ j, NeZero (aux_sym_9275 j)]
    (aux_sym_6957 : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (aux_sym_10930 : ∀ r k, w.AuxStruct96 sc.ω (aux_sym_9275 k) sc.n (t.trunc r).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, AuxNs2909 (aux_sym_4713 (aux_sym_9275 j) (v j))) (hiv : ∀ j < L.n, aux_sym_1850 (aux_sym_4713 (aux_sym_9275 j) (v j)) = v j)
    (h_step_14993 : ∀ k < L.n, ∀ x x' : w.A.M.F, w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_64 v k (aux_sym_1850 (L.X k))) x →
      w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_64 v k (v k)) x' →
      dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • x')) ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_10930 (L.n - k) k).Y (aux_sym_4713 (aux_sym_9275 k) (v k))))
        ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with aux_sym_1930 | hnpos
  · simp [aux_sym_6969, aux_sym_1930, aux_sym_4518]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.aux_sym_10933 aux_sym_9275
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let aux_sym_1634 : ∀ i, w.AuxStruct96 sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => aux_sym_6957 (L.n - j) j
    | .inr j => aux_sym_10930 (L.n - j) j
  let aux_sym_6885 : ∀ i, aux_sym_1797 → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => aux_sym_4713 (aux_sym_9275 j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    aux_sym_4518 ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (aux_sym_1634 i).Y (aux_sym_6885 i)
  have h_step_55250 : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.AuxNs6522 sc (L.nnrealOptionDef_2 t r) (L.optionDef_64 v r (L.auxDef_1363 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.of_exp_log_lem_5 w t hr hF.aux_sym_9024 _ (Sum.elim id id) ?_ ?_ ?_ q aux_sym_1634 aux_sym_6885 ?_ _ ?_ hF.fld_2091 hF.share
      hF.fld_2645 hF.fld_5 hF.log_fld_12 hN hF.fld_440
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases h_step_52762 : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, h_step_52762], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.aux_lem_17867 (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.aux_eq_lem_5450 v hr h1 h2 (by omega)]
        simp only [auxDef_1363, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.aux_eq_lem_5450 v hr h1 h2 (by omega)]
        simp only [auxDef_1363, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have aux_sym_3920 : w.AuxNs6522 sc (L.nnrealOptionDef_2 t (L.n - 1)) (L.optionDef_64 v (L.n - 1) (L.auxDef_1363 v L.n (L.n - 1)))
      (L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.of_exp_log_lem_5 w t hr hF.aux_sym_9024 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.aux_sym_10933 (fun j => aux_sym_6957 (L.n - j) j) L.X
      (fun j hj => L.aux_lem_17867 (Finset.mem_range.1 hj)) (L.optionDef_64 v (L.n - 1) (L.auxDef_1363 v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.aux_eq_lem_5450 v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [auxDef_1363, if_pos (Finset.mem_range.1 hj)])
      hF.fld_2091 hF.share hF.fld_2645 hF.fld_5 hF.log_fld_12 hN hF.fld_440
  let B : w.A.M.F := aux_sym_4518 (Finset.range L.n) fun k => (aux_sym_10930 (L.n - k) k).Y (aux_sym_4713 (aux_sym_9275 k) (v k))
  have h_step_29259 : w.AuxNs6522 sc (L.nnrealOptionDef_2 t 0) (L.optionDef_64 v 0 (L.auxDef_1363 v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.of_exp_log_lem_5 w t hr hF.aux_sym_9024 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) aux_sym_9275 (fun j => aux_sym_10930 (L.n - j) j)
      (fun j => aux_sym_4713 (aux_sym_9275 j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.optionDef_64 v 0 (L.auxDef_1363 v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.aux_eq_lem_5450 v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [auxDef_1363, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.fld_2091 hF.share hF.fld_2645 hF.fld_5 hF.log_fld_12 hN hF.fld_440
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957 else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_64 v k (aux_sym_1850 (L.X k))) (P (k + 1)) := by
      have e1 : aux_sym_1850 (L.X k) = L.auxDef_1363 v (k + 1) k := by simp [auxDef_1363]
      rw [e1]
      by_cases aux_sym_11025 : k + 1 = L.n
      · have hP : P (k + 1) = L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957 := by
          simp [P, aux_sym_11025, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [aux_sym_11025]
        exact aux_sym_3920
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, aux_sym_11025]
        rw [hP]
        exact h_step_55250 k hk (k + 1) (by omega) le_rfl
    have hx' : w.AuxNs6522 sc (L.nnrealOptionDef_2 t k) (L.optionDef_64 v k (v k)) (P k) := by
      have e1 : v k = L.auxDef_1363 v k k := by simp [auxDef_1363]
      rw [e1]
      by_cases aux_sym_6142 : k = 0
      · subst aux_sym_6142
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_step_29259
      · have hP : P k = Q k := by simp [P, aux_sym_6142, show k ≠ L.n by omega]
        rw [hP]
        exact h_step_55250 k hk k le_rfl (by omega)
    exact h_step_14993 k hk (P (k + 1)) (P k) hx hx'
  have aux_sym_749 := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • L.aux_sym_6969 w (fun r => (t.trunc r).aux_sym_3831) aux_sym_6957) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).aux_sym_344 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact aux_sym_749.trans hsum

end AuxNs1641
end aux_sym_9833
