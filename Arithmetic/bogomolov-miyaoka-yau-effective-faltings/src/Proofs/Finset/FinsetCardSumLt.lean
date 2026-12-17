import Proofs.General.AuxLemmas866
import Proofs.Finset.FinsetListSum
import Proofs.Finset.FinsetCardOption47
import Proofs.Finset.FinsetCardListEq

open Equiv Equiv.Perm Function Finset aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.aux_sym_34.FinsetCardNs3

namespace aux_sym_5167.aux_sym_7962.AuxNs102



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma finset_lt_lem_13 {col : Fin (d + 2) → ℕ} :
    aux_sym_160 ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, finset_eq_lem_44]

omit [Fintype V] in
private lemma finset_lt_lem_7 {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬aux_sym_10349 ε univ v (aux_sym_160 univ ^ n * aux_sym_160 ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, aux_sym_310 ε v (aux_sym_160 univ ^ n * aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2)))) =
      aux_sym_310 ε v (aux_sym_160 univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [finset_lt_lem_13, mul_one, zpow_natCast]
  · have h := hno n s
    unfold aux_sym_10349 at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma aux_lem_31066 (hW : cardDef_3) {ε : Fin (d + 2) → Sym2 V} (hr : auxDef_2301 ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬aux_sym_10349 ε univ v (aux_sym_160 univ ^ n * aux_sym_160 ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, aux_sym_310 ε w (aux_sym_160 ({j | col j = t} : Finset (Fin (d + 2)))) =
      aux_sym_310 ε w (aux_sym_160 univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (auxDef_106 ε w (aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := finset_lt_lem_7 hno n t
  obtain ⟨m₁, h₁⟩ := finset_lt_lem_7 hno n (t + 1)
  have hw : auxDef_106 ε v (aux_sym_160 univ ^ n * aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [aux_eq_lem_11939 hW, hn, ← aux_eq_lem_11939 hW, inv_mul_cancel, aux_eq_lem_448 hW]
  have hw₀ : auxDef_106 ε v (aux_sym_160 univ ^ m₀) = w := by
    rw [← aux_eq_lem_13759 hW, ← h₀, aux_eq_lem_13759 hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [finset_lt_lem_11 hcol, ← mul_assoc, aux_eq_lem_8606 hW, h₀, hw] at e1
  have e2 : aux_sym_310 ε v (aux_sym_160 univ ^ m₁) =
      aux_sym_310 ε v (aux_sym_160 univ ^ m₀) * aux_sym_310 ε w (aux_sym_160 univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← aux_eq_lem_8606 hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma card_sum_eq_of_finset_lem_5 (hW : cardDef_3) (hC : AuxNs423) {ε : Fin (d + 2) → Sym2 V} (hr : auxDef_2301 ε)
    {v : V} (aux_sym_6589 : ¬aux_sym_223 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, aux_sym_310 ε w (aux_sym_160 ({j | col j = t} : Finset (Fin (d + 2)))) = aux_sym_310 ε w (aux_sym_160 univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => aux_sym_310 ε w (aux_sym_160 univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (aux_sym_8908 hW hr aux_sym_6589 w)).1
  have h_step_24092 : ∀ w t, aux_sym_310 ε w (aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2)))) =
      aux_sym_310 ε w (aux_sym_160 univ ^ ∑ s ∈ range t, M (auxDef_106 ε w (aux_sym_160 ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [finset_lt_lem_13, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : auxDef_106 ε w (aux_sym_160 univ ^ ∑ s ∈ range t,
          M (auxDef_106 ε w (aux_sym_160 ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          auxDef_106 ε w (aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← aux_eq_lem_13759 hW, ← ih, aux_eq_lem_13759 hW]
      rw [finset_lt_lem_11 hcol, aux_eq_lem_8606 hW, ih, hM, sum_range_succ, zpow_add,
        aux_eq_lem_8606 hW _ w (aux_sym_160 univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (auxDef_106 ε w (aux_sym_160 ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← h_step_24092, finset_lt_lem_5 hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (auxDef_106 ε w (aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (auxDef_1404 hW ε (aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (auxDef_106 ε w (aux_sym_160 ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma sum_eq_of_finset_lem_145 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, aux_sym_310 ε w (aux_sym_160 S) = aux_sym_310 ε w (aux_sym_160 univ ^ M w)) (w : V) (n : ℕ) :
    aux_sym_310 ε w (aux_sym_160 S ^ n) = aux_sym_310 ε w (aux_sym_160 univ ^
      ∑ j ∈ range n, M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w)) := by
  induction n with
  | zero => simp [aux_eq_lem_6563 hW]
  | succ n ih =>
    have hx : auxDef_106 ε w (aux_sym_160 univ ^ ∑ j ∈ range n, M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w)) =
        (auxDef_1404 hW ε (aux_sym_160 S))^[n] w := by
      rw [← aux_eq_lem_13759 hW ε w (aux_sym_160 univ ^ _), ← ih, aux_eq_lem_13759 hW, aux_eq_lem_2180 hW]
    rw [pow_succ, aux_eq_lem_8606 hW, ih, ← aux_eq_lem_2180 hW ε (aux_sym_160 S) n w, hM, Finset.sum_range_succ,
      zpow_add, aux_eq_lem_8606 hW, hx]

private lemma of_finset_lem_125 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, aux_sym_310 ε w (aux_sym_160 S) = aux_sym_310 ε w (aux_sym_160 univ ^ M w)) (w : V) :
    aux_sym_310 ε w (aux_sym_160 S ^ minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w) = aux_sym_310 ε w (aux_sym_160 univ ^
      ∑ j ∈ range (minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w), M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w)) :=
  sum_eq_of_finset_lem_145 hW ε S M hM w _

omit [DecidableEq V] in
private lemma aux_lt_lem_1305 (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma eq_of_finset_lem_185 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : auxDef_106 ε w (aux_sym_160 S ^ minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w) = w := by
  rw [← aux_eq_lem_2180 hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma sum_iff_of_finset_lem (hW : cardDef_3) (hC : AuxNs423) {ε : Fin (d + 2) → Sym2 V} (hr : auxDef_2301 ε)
    {v : V} (aux_sym_6589 : ¬aux_sym_223 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, aux_sym_310 ε w (aux_sym_160 S) = aux_sym_310 ε w (aux_sym_160 univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w), M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w) = 0 ↔
      aux_sym_223 ε S w := by
  set ℓ := minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w
  set s := ∑ j ∈ range ℓ, M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w)
  have hℓ : 0 < ℓ := aux_lt_lem_1305 _ w
  have h_step_33586 := eq_of_finset_lem_185 hW ε S w
  have hγ : aux_sym_310 ε w (aux_sym_160 S ^ ℓ) = aux_sym_310 ε w (aux_sym_160 univ ^ s) := of_finset_lem_125 hW ε S M hM w
  have hds : auxDef_106 ε w (aux_sym_160 univ ^ s) = w := by
    rw [← aux_eq_lem_13759 hW ε w (aux_sym_160 univ ^ s), ← hγ, aux_eq_lem_13759 hW, h_step_33586]
  have hinj := ((hC d V ε univ w).1 (aux_sym_8908 hW hr aux_sym_6589 w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, aux_eq_lem_6563 hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : auxDef_106 ε w (aux_sym_160 S ^ n) = w := by rw [← aux_eq_lem_13759 hW, h1, aux_eq_lem_448 hW]
    have e1 : aux_sym_310 ε w (aux_sym_160 S ^ (ℓ * n)) = (aux_sym_310 ε w (aux_sym_160 univ ^ s)) ^ n := by
      rw [pow_mul, aux_eq_lem_9251 hW ε _ w h_step_33586, hγ]
    have e2 : aux_sym_310 ε w (aux_sym_160 S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, aux_eq_lem_9251 hW ε _ w hdn, h1, one_pow]
    have aux_sym_7858 : (aux_sym_310 ε w (aux_sym_160 univ ^ s)) ^ n = aux_sym_310 ε w (aux_sym_160 univ ^ (s * (n : ℤ))) := by
      rw [← aux_eq_lem_9251 hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : aux_sym_310 ε w (aux_sym_160 univ ^ (s * (n : ℤ))) = aux_sym_310 ε w (aux_sym_160 univ ^ (0 : ℤ)) := by
      rw [← aux_sym_7858, ← e1, e2, zpow_zero, aux_eq_lem_6563 hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma aux_sym_8189 (hB : AuxNs364) (hW : cardDef_3) (hC : AuxNs423) {ε : Fin (d + 2) → Sym2 V}
    (hr : auxDef_2301 ε) {v : V} (aux_sym_6589 : ¬aux_sym_223 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, aux_sym_310 ε w (aux_sym_160 S) = aux_sym_310 ε w (aux_sym_160 univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w), M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w),
        M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w) := by
  have hiff := sum_iff_of_finset_lem hW hC hr aux_sym_6589 S M hM w
  set ℓ := minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w
  set s := ∑ j ∈ range ℓ, M ((auxDef_1404 hW ε (aux_sym_160 S))^[j] w)
  have hℓ : 0 < ℓ := aux_lt_lem_1305 _ w
  have h_step_33586 := eq_of_finset_lem_185 hW ε S w
  have hγ : aux_sym_310 ε w (aux_sym_160 S ^ ℓ) = aux_sym_310 ε w (aux_sym_160 univ ^ s) := of_finset_lem_125 hW ε S M hM w
  have hds : auxDef_106 ε w (aux_sym_160 univ ^ s) = w := by
    rw [← aux_eq_lem_13759 hW ε w (aux_sym_160 univ ^ s), ← hγ, aux_eq_lem_13759 hW, h_step_33586]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬aux_sym_223 ε S w := fun h => hs.ne (hiff.2 h)
    set γ := aux_sym_310 ε w (aux_sym_160 univ ^ s) with h_step_12806
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : aux_sym_310 ε w (aux_sym_160 S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : aux_sym_310 ε w (aux_sym_160 S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, aux_eq_lem_9251 hW ε _ w h_step_33586, hγ]
    have hU := ((hC d V ε univ w).1 (aux_sym_8908 hW hr aux_sym_6589 w)).2 (2 * s) s (by omega) (Or.inr hs)
    have aux_sym_8407 : aux_sym_310 ε w (aux_sym_160 univ ^ (2 * s)) = γ ^ 2 := by
      have : (aux_sym_160 univ ^ (2 * s) : Order.aux_sym_348 (d + 2)) = (aux_sym_160 univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, aux_eq_lem_9251 hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [aux_sym_8407, ← h_step_12806] at hU
    unfold aux_decl_989 at hS2 hU
    have aux_sym_7635 : γ⁻¹ * γ ^ 2 = γ := by group
    have aux_sym_4725 : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [aux_sym_7635] at hS2
    rw [aux_sym_4725, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast card_le_lem_58 hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma aux_iff_lem_1227 (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (aux_lt_lem_1305 τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma sum_eq_lem_901 (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h_step_10179 : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (aux_iff_lem_1227 τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun aux_sym_6589 => aux_sym_6589.symm, fun aux_sym_6589 => aux_sym_6589.symm⟩
  rw [h_step_10179, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma finset_card_lt_lem_2 (hB : AuxNs364) (hW : cardDef_3) (hC : AuxNs423) {ε : Fin (d + 2) → Sym2 V}
    (hr : auxDef_2301 ε) {v : V} (aux_sym_6589 : ¬aux_sym_223 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, aux_sym_310 ε w (aux_sym_160 ({j | col j = t} : Finset (Fin (d + 2)))) = aux_sym_310 ε w (aux_sym_160 univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (auxDef_1404 hW ε (aux_sym_160 ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((auxDef_1404 hW ε (aux_sym_160 ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬aux_sym_223 ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (auxDef_1404 hW ε (aux_sym_160 ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => auxDef_1404 hW ε (aux_sym_160 ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set aux_sym_2308 : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ aux_sym_2308 t w := fun t w => by
    rcases aux_sym_8189 hB hW hC hr aux_sym_6589 _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have aux_sym_1561 : ∀ t w, aux_sym_2308 t w ≠ 0 → (Fintype.card V : ℤ) ≤ aux_sym_2308 t w := fun t w h0 =>
    (aux_sym_8189 hB hW hC hr aux_sym_6589 _ (M · t) (hM · t) w).resolve_left h0
  have aux_sym_6647 : ∀ t w, aux_sym_2308 t w = 0 ↔ aux_sym_223 ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    sum_iff_of_finset_lem hW hC hr aux_sym_6589 _ (M · t) (hM · t) w
  have hsum := card_sum_eq_of_finset_lem_5 hW hC hr aux_sym_6589 hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), aux_sym_2308 t q.out := fun t =>
    sum_eq_lem_901 (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), aux_sym_2308 t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), aux_sym_2308 t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have h_step_46585 := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have h_step_47009 := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have h_step_11828 := aux_sym_1561 t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), aux_sym_2308 t q.out = 0 := by linarith
  have aux_sym_4352 : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, aux_sym_2308 t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), aux_sym_223 ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → aux_sym_223 ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact aux_lem_3982 hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have aux_sym_8036 : aux_sym_2308 t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((aux_sym_6647 t _).1 h0))
  have h_step_36891 : t = t₀ := by
    by_contra h_step_36891
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨h_step_36891, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact aux_sym_8036 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst h_step_36891
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact aux_sym_8036 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 aux_sym_4352 _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma sum_mem_lem_24 (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (aux_lt_lem_1305 τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (aux_lt_lem_1305 τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma card_eq_of_finset_lem_8 (hN : AuxNs40) (hB : AuxNs364) (hW : cardDef_3) (hBC : finsetCardSumDef_19)
    {ε : Fin (d + 2) → Sym2 V} (hr : auxDef_2301 ε) {v : V} (aux_sym_6589 : ¬aux_sym_223 ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (h_step_22970 : aux_sym_310 ε u₀ (aux_sym_160 S ^ minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) u₀) =
      aux_sym_310 ε u₀ (aux_sym_160 univ ^ Fintype.card V))
    (hnc : ¬aux_sym_223 ε S u₀)
    (aux_sym_446 : ∀ w, ¬SameCycle (auxDef_1404 hW ε (aux_sym_160 S)) u₀ w →
      aux_sym_310 ε w (aux_sym_160 S ^ minimalPeriod (auxDef_1404 hW ε (aux_sym_160 S)) w) = 1) :
    S.card + finsetCardDef_55 ε S = d + 3 := by
  classical
  set τ := auxDef_1404 hW ε (aux_sym_160 S) with hτ
  set σ := auxDef_1404 hW ε (aux_sym_160 (univ : Finset (Fin (d + 2)))) with hσ
  set aux_sym_9174 : V → ℤ := fun w => ((aux_sym_1319 (aux_sym_310 ε w (aux_sym_160 S))).length : ℤ) with h_step_16911
  set h_step_24557 : V → ℤ := fun w => ((aux_sym_1319 (aux_sym_310 ε w (aux_sym_160 (univ : Finset (Fin (d + 2)))))).length : ℤ) with h_step_30725
  have aux_sym_8036 : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have h_step_11705 : ∑ w, aux_sym_9174 w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => aux_sym_8036 i
    rw [hf] at h
    simp only [h_step_16911]
    exact_mod_cast h
  have h_step_3739 : ∑ w, h_step_24557 w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact aux_sym_8036 i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [h_step_30725]
    exact_mod_cast h
  have h_step_26160 : 0 < minimalPeriod τ u₀ := aux_lt_lem_1305 τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have h_step_53232 := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have h_step_13830 := aux_sym_8908 hW hr aux_sym_6589 u₀
  have h_step_34755 := (hBC d V ε univ).1 u₀ m (fun j hj h1 => h_step_13830 ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, h_step_22970, hm] at h_step_53232
  rw [h_step_53232] at h_step_34755
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply card_le_lem_58 hW hr u₀ _ (aux_lt_lem_1305 σ u₀)
    rw [← aux_eq_lem_2180 hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have h_step_5657 : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), h_step_24557 (auxDef_106 ε u₀ (aux_sym_160 univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← h_step_3739, ← h_step_5657, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_eq_lem_2180 hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), aux_sym_9174 (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), aux_sym_9174 (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε u₀ (aux_sym_160 S ^ j)) (aux_sym_160 S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [h_step_16911, hτ, aux_eq_lem_2180 hW]
    rw [e, hn, hm]
    rw [hn] at h_step_34755
    simp only [h_step_30725] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), aux_sym_9174 (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have aux_sym_2099 : ∀ j, 0 < j → j < minimalPeriod τ w → aux_sym_310 ε w (aux_sym_160 S ^ j) ≠ 1 := by
      intro j hj h_step_29609 h
      have hd : τ^[j] w = w := by
        rw [hτ, aux_eq_lem_2180 hW, ← aux_eq_lem_13759 hW, h, aux_eq_lem_448 hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs3.finset_sum_eq_lem_143 hN hB hW hBC ε S w
      (minimalPeriod τ w) (aux_lt_lem_1305 τ w) (aux_sym_446 w hw) aux_sym_2099
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_step_16911, hτ, aux_eq_lem_2180 hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => aux_sym_9174 w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, sum_mem_lem_24]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have aux_sym_3753 : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [aux_sym_3753, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have h_step_25190 := aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetCardNs11.sum_eq_of_finset_lem_14 τ f (-2) hfc
  have hcc : finsetCardDef_55 ε S = aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetCardNs11.cardDef_126 τ :=
    aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetCardNs11.card_eq_lem_84 τ
  simp only [hf, Finset.sum_sub_distrib, h_step_11705, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at h_step_25190
  rw [hcc]
  have : (S.card : ℤ) + (aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetCardNs11.cardDef_126 τ : ℤ) = d + 3 := by
    rw [hc] at h_step_25190
    linarith
  exact_mod_cast this

private lemma eq_of_finset_lem_341 (hW : cardDef_3) (hC : AuxNs423) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (aux_sym_446 : ∀ w, ¬SameCycle (auxDef_1404 hW ε (aux_sym_160 S)) u₀ w → aux_sym_223 ε S w) (w : V)
    (g : Order.aux_sym_348 (d + 2)) (hg : g ∈ aux_sym_60 S) : ∃ n : ℕ, auxDef_106 ε w g = auxDef_106 ε w (aux_sym_160 S ^ n) := by
  have hA : ∀ x, aux_sym_223 ε S x → ∀ h ∈ aux_sym_60 S, SameCycle (auxDef_1404 hW ε (aux_sym_160 S)) x (auxDef_106 ε x h) := by
    intro x hx h hh
    have h_step_42185 : ¬aux_sym_10349 ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [aux_sym_10349, not_forall, not_not] at h_step_42185
    obtain ⟨n, hn⟩ := h_step_42185
    refine ⟨n, ?_⟩
    rw [aux_eq_lem_3836, ← aux_eq_lem_13759 hW ε x h, hn, aux_eq_lem_13759 hW]
  have aux_sym_9897 : SameCycle (auxDef_1404 hW ε (aux_sym_160 S)) w (auxDef_106 ε w g) := by
    by_cases hw : aux_sym_223 ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (auxDef_1404 hW ε (aux_sym_160 S)) u₀ w := by
      by_contra h
      exact hw (aux_sym_446 w h)
    by_cases hx : aux_sym_223 ε S (auxDef_106 ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← aux_eq_lem_11939 hW, mul_inv_cancel, aux_eq_lem_448 hW] at h
      exact h.symm
    · have hx' : SameCycle (auxDef_1404 hW ε (aux_sym_160 S)) u₀ (auxDef_106 ε w g) := by
        by_contra h
        exact hx (aux_sym_446 _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := aux_sym_9897.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, aux_eq_lem_2007]⟩

end Core

theorem aux_lem_16852 : auxDef_11967 := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol aux_sym_6589
  classical
  by_cases hoff : ∃ n t : ℕ, aux_sym_10349 ε univ v (aux_sym_160 univ ^ n * aux_sym_160 ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using aux_lem_31066 hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with h_step_53689
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, h_step_22970, huniq⟩ := finset_card_lt_lem_2 hB hW hC hr aux_sym_6589 hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with h_step_18648
  have aux_sym_9596 : ∀ w, aux_sym_310 ε w (aux_sym_160 B) = aux_sym_310 ε w (aux_sym_160 univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have h_step_8070 : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬aux_sym_223 ε B u₀ := by
    rw [← sum_iff_of_finset_lem hW hC hr aux_sym_6589 B (M · t₀) aux_sym_9596 u₀, h_step_22970]
    exact_mod_cast h_step_8070
  have aux_sym_446 : ∀ w, ¬SameCycle (auxDef_1404 hW ε (aux_sym_160 B)) u₀ w → aux_sym_223 ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [h_step_18648, h j]
    have : aux_sym_223 ε B u₀ := ⟨1, one_pos, by rw [hB0, finset_eq_lem_44, one_pow, aux_eq_lem_6563 hW]⟩
    exact hnc this
  have h_step_8435 : aux_sym_55 col i = B := by
    ext j
    simp [aux_sym_55, h_step_18648, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : aux_sym_55 col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [h_step_8435]
    refine card_eq_of_finset_lem_8 hN hB hW hBC hr aux_sym_6589 B u₀ ?_ hnc ?_
    · rw [of_finset_lem_125 hW ε B (M · t₀) aux_sym_9596 u₀, h_step_22970, zpow_natCast]
    · intro w hw
      have h0 := (sum_iff_of_finset_lem hW hC hr aux_sym_6589 B (M · t₀) aux_sym_9596 w).2 (aux_sym_446 w hw)
      rw [of_finset_lem_125 hW ε B (M · t₀) aux_sym_9596 w, h0, zpow_zero, aux_eq_lem_6563 hW]
  · rw [h_step_8435]
    exact eq_of_finset_lem_341 hW hC ε B u₀ aux_sym_446

end aux_sym_5167.aux_sym_7962.AuxNs102
