import Proofs.General.AuxLemmas866
import Proofs.General.SubgroupListEq2

open Function

namespace aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs
open aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem list_lem_3 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (aux_sym_7360 ε v l).2.Sublist l
  | _, [] => by simp [aux_sym_7360]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [aux_sym_7360, h, ↓reduceIte]
      exact (list_lem_3 ε _ l).cons_cons i
    · simp only [aux_sym_7360, h, ↓reduceIte]
      exact (list_lem_3 ε v l).cons i

private theorem eq_of_list_lem_131 (hN : AuxNs40) (k : List (Fin d)) (hk : aux_sym_22 k) : aux_sym_1319 (aux_sym_133 k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (aux_sym_133 k)
  have hs : aux_sym_22 (aux_sym_1319 (aux_sym_133 k)) ∧ aux_sym_133 (aux_sym_1319 (aux_sym_133 k)) = aux_sym_133 k :=
    Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = aux_sym_133 k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem list_lt_lem_5 : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → aux_sym_7863 k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [aux_sym_7863]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := list_lt_lem_5 (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [aux_sym_7863, ih]
    simp only [aux_sym_302, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : AuxNs40) (hB : AuxNs364) (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), aux_sym_310 ε w (aux_sym_160 S) = aux_sym_133 k ∧
      aux_sym_1319 (aux_sym_310 ε w (aux_sym_160 S)) = k ∧ (k ≠ [] → aux_decl_501 (aux_sym_310 ε w (aux_sym_160 S)) = k.length - 1) := by
  set h_step_43083 := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : aux_sym_160 S = aux_sym_133 h_step_43083 := rfl
  refine ⟨(aux_sym_7360 ε w h_step_43083).2, ?_⟩
  have h_step_25383 : aux_sym_310 ε w (aux_sym_160 S) = aux_sym_133 (aux_sym_7360 ε w h_step_43083).2 := by rw [hc]; exact ((hW d V ε w).1 h_step_43083).2
  have h_step_38512 : ((aux_sym_7360 ε w h_step_43083).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (list_lem_3 ε w h_step_43083)
  have h_step_23599 : aux_sym_22 (aux_sym_7360 ε w h_step_43083).2 := h_step_38512.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨h_step_25383, by rw [h_step_25383, eq_of_list_lem_131 hN _ h_step_23599], fun aux_sym_8036 => ?_⟩
  rw [h_step_25383, (hB (d + 2)).1 _ h_step_23599, list_lt_lem_5 _ h_step_38512 aux_sym_8036]

theorem finset_sum_mem_lem_36 (hN : AuxNs40) (hB : AuxNs364) (hW : cardDef_3) (hC : finsetCardSumDef_19)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (aux_sym_6589 : aux_sym_223 ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => auxDef_106 ε w (aux_sym_160 S)) v),
        ((aux_sym_1319 (aux_sym_310 ε ((fun w => auxDef_106 ε w (aux_sym_160 S))^[j] v) (aux_sym_160 S))).length : ℤ) =
      2 * (minimalPeriod (fun w => auxDef_106 ε w (aux_sym_160 S)) v : ℤ) - 2 := by
  classical
  set c := aux_sym_160 S with hc
  set f : V → V := fun w => auxDef_106 ε w c with hf
  have W := hW d V ε
  have aux_sym_5406 : ∀ j v, auxDef_106 ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((aux_sym_1319 (aux_sym_310 ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec aux_sym_6589
  set m := Nat.find aux_sym_6589 with h_step_20199
  have aux_sym_2099 : ∀ j, 0 < j → j < m → aux_sym_310 ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min aux_sym_6589 hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : aux_sym_310 ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, aux_sym_6672, -⟩ := pass hN hB hW ε S v
      have aux_sym_6142 : k = [] := by
        rw [← aux_sym_6672, h1, show (1 : Order.aux_sym_348 (d + 2)) = aux_sym_133 [] from rfl, eq_of_list_lem_131 hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S))).length : ℤ) = 2 * 1 - 2
      rw [aux_sym_6672, aux_sym_6142]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => aux_sym_2099 j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : aux_sym_310 ε v (c ^ (n + 1)) * aux_sym_310 ε u c = 1 := by
        rw [hu, ← aux_sym_5406, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : aux_sym_310 ε v (c ^ (n + 1)) = (aux_sym_310 ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, aux_sym_6672, hw⟩ := pass hN hB hW ε S u
      have h_step_50454 : k ≠ [] := by
        rintro rfl
        apply aux_sym_2099 (n + 1) (by omega) (by omega)
        rw [hinv]
        show (aux_sym_310 ε u (aux_sym_160 S))⁻¹ = 1
        rw [hk]
        simp [aux_sym_133]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw h_step_50454] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ j)) (aux_sym_160 S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, aux_sym_5406]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((aux_sym_1319 (aux_sym_310 ε u (aux_sym_160 S))).length : ℤ) = k.length
        rw [aux_sym_6672]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← aux_sym_5406, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with h_step_12248
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have aux_sym_2439 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have aux_sym_1714 : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with aux_sym_1386 | aux_sym_5010
  · have : q = 1 := by omega
    subst this
    rw [aux_sym_1714] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have h_step_45152 : (2 : ℤ) ≤ q := by exact_mod_cast aux_sym_5010
    have h_step_7688 : (q : ℤ) * (2 * p - L) = 2 := by rw [aux_sym_1714] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have h_step_12378 : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst h_step_12378
    set g := aux_sym_310 ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := aux_sym_2099 p hp (by omega)
    have h_step_29316 : auxDef_106 ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, aux_sym_5406]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, aux_sym_5406, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact SubgroupListNs.aux_ne_lem_168 hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) h_step_29316 hg1 hgg

end aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs
