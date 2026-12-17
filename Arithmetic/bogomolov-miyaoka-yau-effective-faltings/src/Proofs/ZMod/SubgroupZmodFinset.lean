import Proofs.General.AuxDefs44
import Proofs.Finset.FinsetCardListEq

open Equiv aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.aux_sym_34.FinsetCardNs3

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501

section Parity
variable {d : ℕ}

private def zmodDef_41 (p : Fin d) : Order.aux_sym_348 d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem aux_eq_lem_15732 (p i : Fin d) :
    zmodDef_41 p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem eq_of_finset_lem_320 {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.aux_sym_348 d}
    (hg : g ∈ aux_sym_60 S) : zmodDef_41 p g = 1 := by
  have hle : aux_sym_60 S ≤ (zmodDef_41 p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [aux_eq_lem_15732, hip]
  exact hle hg

private theorem aux_lem_4664 (l : List (Fin d)) : aux_sym_133 l ∈ aux_sym_60 l.toFinset := by
  unfold aux_sym_133
  apply Subgroup.list_prod_mem (K := aux_sym_60 l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem eq_of_list_lem_67 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : zmodDef_41 p (aux_sym_310 ε y (aux_sym_133 l)) = 1 :=
  eq_of_finset_lem_320 (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (aux_sym_133 l)).2.2.2.2.2 _ (aux_lem_4664 l)).1

private theorem finset_lem_68 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : aux_sym_310 ε w (aux_sym_160 Finset.univ ^ z) = 1) : aux_sym_223 ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : auxDef_106 ε w (aux_sym_160 Finset.univ ^ z) = w := by rw [← aux_eq_lem_13759 hW, h, aux_eq_lem_448 hW]
    have h1 := aux_eq_lem_8606 hW ε w (aux_sym_160 Finset.univ ^ z) (aux_sym_160 Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, aux_eq_lem_6563 hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem aux_eq_lem_10460 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.aux_sym_348 (d + 2))
    (h : ∀ x, ∃ m : ℤ, aux_sym_310 ε x g = aux_sym_310 ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, aux_sym_310 ε x (g ^ n) = aux_sym_310 ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (auxDef_106 ε x (g ^ n))
    have hd : auxDef_106 ε x (g ^ n) = auxDef_106 ε x (δ ^ M) := by
      rw [← aux_eq_lem_13759 hW ε x (g ^ n), hM, aux_eq_lem_13759 hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, aux_eq_lem_8606 hW, hM, hm, hd, zpow_add, aux_eq_lem_8606 hW ε x (δ ^ M)]

end Paths

theorem aux_lem_27105 : auxDef_14017 := by
  intro aux_sym_4681 erase d D V _ _ j ε ε' aux_sym_9549 col v hcyc hnc hcol H
  have hW := aux_sym_4681.aux_sym_7177
  obtain ⟨π, σ, -, -, aux_sym_446, aux_sym_6589⟩ := erase d D V j ε ε' aux_sym_9549
  have h_step_24398 : π (aux_sym_160 (Finset.univ : Finset (Fin (D + 2)))) = aux_sym_160 (Finset.univ : Finset (Fin (d + 2))) := by
    rw [aux_sym_446]; congr 1; ext; simp
  have h_step_29316 : ∀ x g, auxDef_106 ε' x g = auxDef_106 ε x (π g) := fun x g => ((aux_sym_6589 x).1 g).1.symm
  have h_step_25383 : ∀ x g, π (aux_sym_310 ε' x g) = aux_sym_310 ε x (π g) := fun x g => ((aux_sym_6589 x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, aux_sym_310 ε' v (aux_sym_160 Finset.univ ^ n * aux_sym_160 {q | col q ≤ t}) =
        aux_sym_310 ε' v (aux_sym_160 Finset.univ ^ z) := by
      have h := H n t
      simp only [aux_sym_10349, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (aux_sym_160 Finset.univ ^ n * aux_sym_160 {q | col q ≤ t}) =
        aux_sym_160 Finset.univ ^ n * aux_sym_160 {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, h_step_24398, aux_sym_446]; congr 2; ext; simp
    rw [← hπ, ← h_step_25383, hz, h_step_25383, map_zpow, h_step_24398]
  · by_contra aux_sym_3246
    push Not at aux_sym_3246
    have h_step_40623 : π (aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2)))) = aux_sym_160 {i | col (j i) = col p} := by
      rw [aux_sym_446]; congr 1; ext; simp
    have h_step_51110 : ∀ n t : ℕ, ∃ z : ℤ, aux_sym_310 ε' v (aux_sym_160 Finset.univ ^ n * aux_sym_160 {q | col q < t}) =
        aux_sym_310 ε' v (aux_sym_160 Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, finset_eq_lem_44, mul_one, zpow_natCast]
      | succ k =>
        have he : (aux_sym_160 {q | col q < k + 1} : Order.aux_sym_348 (D + 2)) = aux_sym_160 {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [aux_sym_10349, not_forall, not_not] at h
        rw [he]
        exact h
    have h_step_8435 : ∀ x, ∃ m : ℤ, aux_sym_310 ε' x (aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2)))) =
        aux_sym_310 ε' x (aux_sym_160 Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (auxDef_106 ε' x (aux_sym_160 ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : auxDef_106 ε' v (aux_sym_160 Finset.univ ^ n * aux_sym_160 ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [aux_eq_lem_11939 hW, h_step_29316 v (aux_sym_160 Finset.univ ^ n), map_pow, h_step_24398, hn, ← aux_eq_lem_11939 hW, inv_mul_cancel,
          aux_eq_lem_448 hW]
      obtain ⟨aux_sym_7014, h1⟩ := h_step_51110 n (col p)
      obtain ⟨aux_sym_619, h2⟩ := h_step_51110 n (col p + 1)
      rw [finset_lt_lem_11 hcol, ← mul_assoc, aux_eq_lem_8606 hW, hx, h1] at h2
      have aux_sym_1538 : auxDef_106 ε' v (aux_sym_160 Finset.univ ^ aux_sym_7014) = x := by
        rw [← aux_eq_lem_13759 hW, ← h1, aux_eq_lem_13759 hW, hx]
      refine ⟨aux_sym_619 - aux_sym_7014, mul_left_cancel (h2.trans ?_)⟩
      rw [← aux_sym_1538, ← aux_eq_lem_8606 hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (aux_sym_9549.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2))) = aux_sym_133 s * gen p * aux_sym_133 t := by
      unfold aux_sym_160
      rw [hst]
      simp [aux_sym_133, List.prod_append, mul_assoc]
    have aux_sym_5649 : ∀ y, zmodDef_41 p (aux_sym_310 ε' y (aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if auxDef_106 ε' y (aux_sym_133 s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, aux_eq_lem_8606 hW, aux_eq_lem_8606 hW, map_mul, map_mul, eq_of_list_lem_67 hW ε' hnd.1.1,
        eq_of_list_lem_67 hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : auxDef_106 ε' y (aux_sym_133 s) = u
      · simp [h, Sym2.diag, aux_eq_lem_15732]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, auxDef_106 ε' w₀ (aux_sym_133 s) = u :=
      ⟨auxDef_106 ε' u (aux_sym_133 s)⁻¹, by rw [← aux_eq_lem_11939 hW, inv_mul_cancel, aux_eq_lem_448 hW]⟩
    obtain ⟨K, hK, h_step_10340⟩ := aux_sym_3246 w₀
    have h_step_13652 : auxDef_106 ε w₀ (aux_sym_160 {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← aux_eq_lem_13759 hW, h_step_10340, aux_eq_lem_448 hW]
    classical
    have h_step_33586 : ∃ n, 0 < n ∧ auxDef_106 ε' w₀ (aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [h_step_29316, map_pow, h_step_40623, h_step_13652]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find h_step_33586 →
        zmodDef_41 p (aux_sym_310 ε' w₀ (aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, aux_sym_5649]
          simp [hw₀]
        · have aux_sym_8036 : auxDef_106 ε' (auxDef_106 ε' w₀ (aux_sym_160 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (aux_sym_133 s) ≠ u :=
            fun heq => Nat.find_min h_step_33586 (show n < Nat.find h_step_33586 by omega)
              ⟨hpos, (auxDef_1404 hW ε' (aux_sym_133 s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, aux_eq_lem_8606 hW, map_mul, ih hpos (by omega), aux_sym_5649]
          simp [aux_sym_8036]
    obtain ⟨hℓ, h_step_45010⟩ := Nat.find_spec h_step_33586
    obtain ⟨M, hM⟩ := aux_eq_lem_10460 hW ε' _ _ h_step_8435 w₀ (Nat.find h_step_33586)
    have hE : aux_sym_310 ε w₀ (aux_sym_160 {i | col (j i) = col p} ^ Nat.find h_step_33586) =
        aux_sym_310 ε w₀ (aux_sym_160 Finset.univ ^ M) := by
      rw [← h_step_40623, ← map_pow, ← h_step_25383, hM, h_step_25383, map_zpow, h_step_24398]
    have h_step_9963 : auxDef_106 ε w₀ (aux_sym_160 {i | col (j i) = col p} ^ Nat.find h_step_33586) = w₀ := by
      rw [← h_step_40623, ← map_pow, ← h_step_29316, h_step_45010]
    have hdU : auxDef_106 ε w₀ (aux_sym_160 Finset.univ ^ M) = w₀ := by
      rw [← aux_eq_lem_13759 hW, ← hE, aux_eq_lem_13759 hW, h_step_9963]
    have h_step_17673 : aux_sym_310 ε w₀ (aux_sym_160 Finset.univ ^ (M * K)) = 1 := by
      calc aux_sym_310 ε w₀ (aux_sym_160 Finset.univ ^ (M * K)) = aux_sym_310 ε w₀ ((aux_sym_160 Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = aux_sym_310 ε w₀ (aux_sym_160 {i | col (j i) = col p} ^ Nat.find h_step_33586) ^ K := by
            rw [aux_eq_lem_9251 hW ε _ w₀ hdU, hE]
        _ = aux_sym_310 ε w₀ ((aux_sym_160 {i | col (j i) = col p} ^ K) ^ Nat.find h_step_33586) := by
            rw [← aux_eq_lem_9251 hW ε _ w₀ h_step_9963, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [aux_eq_lem_9251 hW ε _ w₀ h_step_13652, h_step_10340, one_pow]
    have aux_sym_7333 : M = 0 := by
      by_contra aux_sym_7333
      exact aux_sym_8908 hW ⟨fun i => (aux_sym_9549.1 i).2, hcyc⟩ hnc w₀
        (finset_lem_68 hW ε w₀ (mul_ne_zero aux_sym_7333 (by exact_mod_cast hK.ne')) h_step_17673)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, aux_sym_7333, zpow_zero, aux_eq_lem_6563 hW, map_one] at h1
    exact absurd h1 (by decide)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
