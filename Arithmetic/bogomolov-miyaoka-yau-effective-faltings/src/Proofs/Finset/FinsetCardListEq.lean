import Proofs.General.AuxLemmas866

open Equiv Equiv.Perm Function Finset aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

namespace aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.aux_sym_34.FinsetCardNs3

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem aux_eq_lem_11939 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε w (g * h) = auxDef_106 ε (auxDef_106 ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem aux_eq_lem_8606 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε w (g * h) = aux_sym_310 ε w g * aux_sym_310 ε (auxDef_106 ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem aux_eq_lem_448 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) : auxDef_106 ε w 1 = w := (hW d V ε w).2.1

theorem aux_eq_lem_6563 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) : aux_sym_310 ε w 1 = 1 := (hW d V ε w).2.2.1

theorem aux_eq_lem_13759 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε w (aux_sym_310 ε w g) = auxDef_106 ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def auxDef_1404 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) : Perm V where
  toFun w := auxDef_106 ε w g
  invFun w := auxDef_106 ε w g⁻¹
  left_inv w := by
    show auxDef_106 ε (auxDef_106 ε w g) g⁻¹ = w
    rw [← aux_eq_lem_11939 hW, mul_inv_cancel, aux_eq_lem_448 hW]
  right_inv w := by
    show auxDef_106 ε (auxDef_106 ε w g⁻¹) g = w
    rw [← aux_eq_lem_11939 hW, inv_mul_cancel, aux_eq_lem_448 hW]

theorem aux_eq_lem_8145 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) (w : V) :
    auxDef_1404 hW ε g w = auxDef_106 ε w g := rfl

theorem aux_eq_lem_2007 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) (n : ℕ) (w : V) :
    (auxDef_1404 hW ε g ^ n) w = auxDef_106 ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [aux_eq_lem_448 hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, aux_eq_lem_8145, ← aux_eq_lem_11939 hW, ← pow_succ']

theorem aux_eq_lem_2180 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) (n : ℕ)
    (w : V) : (auxDef_1404 hW ε g)^[n] w = auxDef_106 ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, aux_eq_lem_2007]

theorem aux_eq_lem_3836 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) (n : ℤ) (w : V) :
    (auxDef_1404 hW ε g ^ n) w = auxDef_106 ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, aux_eq_lem_2007]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, aux_eq_lem_2007, ← aux_eq_lem_11939 hW, inv_mul_cancel,
      aux_eq_lem_448 hW]

theorem aux_eq_lem_9251 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) (w : V)
    (h : auxDef_106 ε w g = w) (n : ℕ) : aux_sym_310 ε w (g ^ n) = aux_sym_310 ε w g ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_6563 hW]
  | succ n ih =>
    have hd : auxDef_106 ε w (g ^ n) = w := by
      rw [← aux_eq_lem_2007 hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, aux_eq_lem_8606 hW, ih, hd, pow_succ]

theorem finset_eq_lem_44 : aux_sym_160 (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [aux_sym_160, aux_sym_133]

theorem finset_list_le_lem_2 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have aux_sym_1561 : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := aux_sym_1561 b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem finset_lt_lem_11 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    aux_sym_160 ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2))) * aux_sym_160 ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold aux_sym_160
  rw [finset_list_le_lem_2 hcol t _ (List.pairwise_le_finRange _)]
  simp [aux_sym_133]

theorem finset_lt_lem_5 {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    aux_sym_160 ({j | col j < T} : Finset (Fin (d + 2))) = aux_sym_160 univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem card_le_lem_58 (hW : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hr : auxDef_2301 ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : auxDef_106 ε u (aux_sym_160 univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (auxDef_1404 hW ε (aux_sym_160 univ)) n u := by
    show _ = _
    rw [aux_eq_lem_2180]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (auxDef_1404 hW ε (aux_sym_160 univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, aux_eq_lem_2180, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem aux_sym_8908 (hW : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hr : auxDef_2301 ε) {v : V}
    (aux_sym_6589 : ¬aux_sym_223 ε univ v) (w : V) : ¬aux_sym_223 ε univ w := by
  rintro ⟨m, hm, h_step_25383⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.aux_sym_348 (d + 2) := aux_sym_160 univ
  set τ := auxDef_1404 hW ε δ
  have hw : auxDef_106 ε (auxDef_106 ε v (δ ^ n)) (δ ^ m) = auxDef_106 ε v (δ ^ n) := by
    rw [← aux_eq_lem_13759 hW, h_step_25383, aux_eq_lem_448 hW]
  have hv' : auxDef_106 ε v (δ ^ m) = v := by
    rw [← aux_eq_lem_2007 hW, ← aux_eq_lem_2007 hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← aux_eq_lem_2007 hW]
    exact (τ ^ n).injective hw
  have h1 : aux_sym_310 ε v (δ ^ (n + m)) = aux_sym_310 ε v (δ ^ n) := by
    rw [pow_add, aux_eq_lem_8606 hW, h_step_25383, mul_one]
  have h2 : aux_sym_310 ε v (δ ^ (n + m)) = aux_sym_310 ε v (δ ^ m) * aux_sym_310 ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, aux_eq_lem_8606 hW, hv']
  have h3 : aux_sym_310 ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact aux_sym_6589 ⟨m, hm, h3⟩

theorem aux_lem_3982 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : aux_sym_223 ε S w) : aux_sym_223 ε S (auxDef_106 ε w (aux_sym_160 S)) := by
  obtain ⟨n, hn, h_step_25383⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : auxDef_106 ε w (aux_sym_160 S ^ n) = w := by rw [← aux_eq_lem_13759 hW, h_step_25383, aux_eq_lem_448 hW]
  have h1 : aux_sym_310 ε w (aux_sym_160 S ^ (n + 1)) = aux_sym_310 ε w (aux_sym_160 S) := by
    rw [pow_succ, aux_eq_lem_8606 hW, h_step_25383, hd, one_mul]
  have h2 : aux_sym_310 ε w (aux_sym_160 S ^ (n + 1)) = aux_sym_310 ε w (aux_sym_160 S) * aux_sym_310 ε (auxDef_106 ε w (aux_sym_160 S)) (aux_sym_160 S ^ n) := by
    rw [pow_succ', aux_eq_lem_8606 hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.aux_sym_34.FinsetCardNs3
