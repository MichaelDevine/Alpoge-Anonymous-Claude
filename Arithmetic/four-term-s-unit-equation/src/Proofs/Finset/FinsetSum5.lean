module

public import Mathlib

@[expose] public section

open Finset
namespace aux_sym_4249.AuxNs278

variable {L : Type*} [Lattice L] [OrderBot L]

def aux_sym_249 (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem aux_le_lem_7014 {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ aux_sym_249 S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem aux_le_lem_3996 (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : aux_sym_249 S S' i ≤ t :=
  Finset.sup_le fun j hj => h j _ (by have := mem_range.1 hj; omega)

theorem aux_eq_lem_10636 : aux_sym_249 S S' 0 = S 0 ⊓ S' 0 := by simp [aux_sym_249]

theorem aux_le_lem_6734 (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    aux_sym_249 S S' i ≤ S j ⊔ S' j' :=
  aux_le_lem_3996 fun k k' hk => by
    rcases le_or_gt j k with hj | hj
    · exact le_sup_of_le_left (inf_le_of_left_le (hS hj))
    · exact le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))

theorem aux_le_lem_9657 (hS : Antitone S) : aux_sym_249 S S' i ≤ S 0 :=
  aux_le_lem_3996 fun j _ _ => inf_le_of_left_le (hS j.zero_le)

theorem aux_le_lem_1406 (hS' : Antitone S') : aux_sym_249 S S' i ≤ S' 0 :=
  aux_le_lem_3996 fun _ j' _ => inf_le_of_right_le (hS' j'.zero_le)

theorem aux_le_lem_5900 [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S') (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ aux_sym_249 S S' i := by
  induction i generalizing S t with
  | zero => exact aux_eq_lem_10636 (S := S) (S' := S') ▸ le_inf h₀ h₀'
  | succ i ih =>
    set c := S 0 ⊓ S' (i + 1) with hc
    have h_step_12352 : (t ⊔ c) ⊓ S 1 ≤ aux_sym_249 (fun j => S (j + 1)) S' i := by
      refine ih (fun a b hab => hS (Nat.succ_le_succ hab)) inf_le_right
        (inf_le_of_left_le (sup_le h₀' (inf_le_of_right_le (hS' (Nat.zero_le _))))) fun j j' hj => ?_
      exact inf_le_of_left_le (sup_le (h (j + 1) j' (by omega))
        (le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))))
    have ht : t ≤ S 1 ⊔ c := by
      rw [hc, inf_comm, ← sup_inf_assoc_of_le _ (hS (Nat.zero_le 1))]
      exact le_inf (h 0 i (by omega)) h₀
    calc t ≤ (c ⊔ S 1) ⊓ (t ⊔ c) := le_inf (sup_comm (S 1) c ▸ ht) le_sup_left
      _ = c ⊔ S 1 ⊓ (t ⊔ c) := sup_inf_assoc_of_le _ le_sup_right
      _ ≤ aux_sym_249 S S' (i + 1) := sup_le (aux_le_lem_7014 (by omega)) <| (inf_comm _ _).le.trans <| h_step_12352.trans <|
          aux_le_lem_3996 fun j j' hj => aux_le_lem_7014 (S := S) (by omega)

theorem aux_eq_lem_11237 {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) : aux_sym_249 S S' i = ⊥ :=
  le_bot_iff.1 <| aux_le_lem_3996 fun j j' hj => by
    rcases lt_or_ge m j with h | h
    · exact inf_le_of_left_le (hb j h).1.le
    · exact inf_le_of_right_le (hb j' (by omega)).2.le

theorem aux_lem_11539 {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) : P (aux_sym_249 S S' i) :=
  sup_induction hbot (fun a ha b hb => hsup a b ha hb) fun j _ => hinf _ _ (hP j).1 (hP _).2
end Out

def auxDef_5171 (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def auxDef_11340 (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section AuxNs4887
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem aux_lem_22152 : Antitone (auxDef_5171 S) := fun _ _ h => hS (by omega)
omit [OrderBot L] in
theorem aux_lem_10483 : Antitone (auxDef_11340 S) := fun _ _ h => hS (by omega)

include hS'

omit hS hS' in
theorem aux_eq_lem_13441 : aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') 1 = aux_sym_249 S S' 1 := by
  simp [aux_sym_249, auxDef_5171, range_add_one]

theorem aux_eq_lem_2186 (i : ℕ) :
    aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1) ⊔ aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') i = aux_sym_249 S S' (2 * i) := by
  refine le_antisymm (sup_le (aux_le_lem_3996 fun j j' h => ?_)
    (aux_le_lem_3996 fun j j' h => aux_le_lem_7014 (j := 2 * j) (j' := 2 * j') (by omega))) (aux_le_lem_3996 fun k k' h => ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine le_trans ?_ (aux_le_lem_7014 (j := 0) (j' := 2 * i) (by omega))
      exact inf_le_inf le_rfl (hS' (by omega))
    rcases Nat.eq_zero_or_pos j' with rfl | hj'
    · refine le_trans ?_ (aux_le_lem_7014 (j := 2 * i) (j' := 0) (by omega))
      exact inf_le_inf (hS (by omega)) le_rfl
    exact aux_le_lem_7014 (j := 2 * j - 1) (j' := 2 * j' - 1) (by omega)
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · obtain rfl : k' = 2 * (i - j) := by omega
      exact le_sup_of_le_right (aux_le_lem_7014 (S := auxDef_11340 S) (S' := auxDef_11340 S') (by omega))
    · refine le_sup_of_le_left (le_trans ?_ (aux_le_lem_7014 (j := j + 1) (j' := i - j) (by omega)))
      exact inf_le_inf (hS (by omega)) (hS' (by omega))

theorem aux_eq_lem_11868 [IsModularLattice L] (i : ℕ) :
    aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1) ⊓ aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') i = aux_sym_249 S S' (2 * i + 1) := by
  refine le_antisymm (aux_le_lem_5900 hS hS' ?_ ?_ fun k k' h => ?_) (aux_le_lem_3996 fun k k' h => le_inf ?_ ?_)
  · exact inf_le_of_right_le (aux_le_lem_9657 (aux_lem_10483 hS))
  · exact inf_le_of_right_le (aux_le_lem_1406 (aux_lem_10483 hS'))
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine inf_le_of_left_le ((aux_le_lem_6734 (aux_lem_22152 hS) (aux_lem_22152 hS') (j := j + 1) (j' := i + 1 - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · refine inf_le_of_right_le ((aux_le_lem_6734 (aux_lem_10483 hS) (aux_lem_10483 hS') (j := j + 1) (j' := i - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · refine le_trans ?_ (aux_le_lem_7014 (j := (k + 1) / 2) (j' := (k' + 1) / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
  · refine le_trans ?_ (aux_le_lem_7014 (j := k / 2) (j' := k' / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
end AuxNs4887

theorem sum_eq_lem_109 (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring

theorem sum_le_lem_352 [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1)) + χ (aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') i) - e ≤
      χ (aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1) ⊔ aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') i) +
        χ (aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1) ⊓ aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') i)) :
    ∑ i ∈ range (m + 1), χ (aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (aux_sym_249 S S' (i + 1)) := by
  have hlast : aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') (m + 1) = aux_sym_249 S S' (2 * m + 1 + 1) := by
    rw [← bot_sup_eq (aux_sym_249 (auxDef_11340 S) _ _), ← hb, aux_eq_lem_2186 hS hS']; rfl
  have hmid : ∑ i ∈ range m, (χ (aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1 + 1)) + χ (aux_sym_249 (auxDef_11340 S) (auxDef_11340 S') (i + 1)) - e) ≤
      ∑ i ∈ range m, (χ (aux_sym_249 S S' (2 * i + 1 + 1)) + χ (aux_sym_249 S S' (2 * (i + 1) + 1))) :=
    sum_le_sum fun i _ => by
      have := hχ (i + 1)
      rwa [aux_eq_lem_2186 hS hS', aux_eq_lem_11868 hS hS'] at this
  rw [sum_eq_lem_109, sum_range_succ' (fun i => χ (aux_sym_249 (auxDef_5171 S) (auxDef_5171 S') (i + 1))),
    sum_range_succ' (fun i => χ (aux_sym_249 S S' (2 * i + 1))), sum_range_succ, sum_range_succ, hlast, zero_add,
    aux_eq_lem_13441]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hmid
  simp only [mul_zero, zero_add]
  linarith

theorem sum_le_lem_295 [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S) (hS' : Antitone S')
    (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (aux_sym_249 S S' (i + 1)) := by
  have hbot : P ⊥ := (hb (2 ^ q + 1) (Nat.lt_succ_self _)).1 ▸ (hP _).1
  have he : 0 ≤ e := by
    have := hχ ⊥ ⊥ hbot hbot
    rw [sup_idem, inf_idem] at this
    linarith
  induction q generalizing S S' with
  | zero =>
    have h₁ : aux_sym_249 S S' 1 = S 1 ⊔ S' 1 := by
      refine le_antisymm (aux_le_lem_6734 hS hS' rfl) (sup_le ?_ ?_)
      · exact (le_inf le_rfl ((hS zero_le_one).trans h0.le)).trans (aux_le_lem_7014 (j := 1) (j' := 0) rfl)
      · exact (le_inf ((hS' zero_le_one).trans h0.ge) le_rfl).trans (aux_le_lem_7014 (j := 0) (j' := 1) rfl)
    have h₂ : aux_sym_249 S S' 2 = S 1 ⊓ S' 1 := by
      simp [aux_sym_249, range_add_one, (hb 2 (by norm_num)).1, (hb 2 (by norm_num)).2]
    simpa [sum_range_succ, h₁, h₂] using hχ _ _ (hP 1).1 (hP 1).2
  | succ q ih =>
    have hbo : ∀ j, 2 ^ q < j → auxDef_5171 S j = ⊥ ∧ auxDef_5171 S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have hbe : ∀ j, 2 ^ q < j → auxDef_11340 S j = ⊥ ∧ auxDef_11340 S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have h_step_24241 : ∀ j, P (auxDef_5171 S j) ∧ P (auxDef_5171 S' j) := fun j => hP _
    have hPe : ∀ j, P (auxDef_11340 S j) ∧ P (auxDef_11340 S' j) := fun j => hP _
    have ho := ih (auxDef_5171 S) (auxDef_5171 S') (aux_lem_22152 hS) (aux_lem_22152 hS') h0 hbo h_step_24241
    have aux_sym_398 := ih (auxDef_11340 S) (auxDef_11340 S') (aux_lem_10483 hS) (aux_lem_10483 hS') h0 hbe hPe
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (q + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    have h_step_25329 := sum_le_lem_352 hS hS' m (aux_eq_lem_11237 hbo (by rw [pow_succ] at hm; omega)) χ e fun i =>
      hχ _ _ (aux_lem_11539 hbot h_step_24241 hsup hinf _) (aux_lem_11539 hbot hPe hsup hinf _)
    have hm' : (m : ℝ) + 1 = 2 * 2 ^ q := by rw [← pow_succ']; exact_mod_cast hm.symm
    rw [← hm, ← pow_succ'] at h_step_25329
    have aux_sym_7472 : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (auxDef_5171 S (j + 1)) + χ (auxDef_5171 S' (j + 1))) +
          ∑ j ∈ range (2 ^ q), (χ (auxDef_11340 S (j + 1)) + χ (auxDef_11340 S' (j + 1))) := by
      rw [pow_succ', sum_eq_lem_109]; rfl
    rw [aux_sym_7472]
    push_cast
    have : (2 : ℝ) ^ (q + 1) * (q + 1 + 1) * e = 2 * (2 ^ q * (q + 1) * e) + m * e + e := by
      rw [pow_succ']; linear_combination (-e) * hm'
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure aux_decl_987 (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : aux_decl_987 r Y) (aux_sym_5944 : aux_decl_987 r Z)

include hY in
theorem aux_le_lem_2601 (aux_sym_5944 : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · exact inf_le_of_left_le ((hY.bot j h).le.trans bot_le)
  rcases le_total (-(r : ℤ)) j with h' | h'
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)
  · exact le_trans (inf_le_inf (hY.top j) (aux_sym_5944 (by omega)))
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))

include aux_sym_5944 in
theorem aux_eq_lem_10877 {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  le_bot_iff.1 <| Finset.sup_le fun j hj =>
    inf_le_of_right_le (aux_sym_5944.bot _ (by have := (mem_Icc.1 hj).2; omega)).le

include hY aux_sym_5944 in
theorem aux_eq_lem_3217 (i : ℕ) : aux_sym_249 (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  refine le_antisymm (aux_le_lem_3996 fun j j' h => ?_) (Finset.sup_le fun j hj => ?_)
  · exact le_trans (inf_le_inf le_rfl (aux_sym_5944.anti (by omega))) (aux_le_lem_2601 hY aux_sym_5944.anti _ (j - r))
  · have hj := mem_Icc.1 hj
    rcases le_total (j + r) i with h | h
    · refine le_trans ?_ (aux_le_lem_7014 (j := (j + r).toNat) (j' := (i - (j + r)).toNat) (by omega))
      exact inf_le_inf (hY.anti (by omega)) (aux_sym_5944.anti (by omega))
    · refine le_trans ?_ (aux_le_lem_7014 (j := i) (j' := 0) rfl)
      exact inf_le_inf (hY.anti (by omega)) (by simpa using aux_sym_5944.top _)

theorem sum_eq_lem_29 (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n) (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  rw [← sum_subset (range_mono hn) fun j _ hj => hf _ (by rw [mem_range] at hj; omega)]
  refine sum_bij (fun j _ => ((j + 1 : ℕ) : ℤ) - r) (fun j hj => ?_) (fun j _ k _ h => by omega) (fun i hi => ?_)
    fun _ _ => rfl
  · rw [mem_range] at hj
    rw [mem_Ioc]
    omega
  · rw [mem_Ioc] at hi
    exact ⟨(i + r - 1).toNat, mem_range.2 (by omega), by omega⟩

include hY aux_sym_5944 in
theorem sum_le_lem_271 [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have h := sum_le_lem_295 q (fun j => Y (j - r)) (fun j => Z (j - r)) (fun a b h => hY.anti (by omega))
    (fun a b h => aux_sym_5944.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), aux_sym_5944.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  simp only [aux_eq_lem_3217 hY aux_sym_5944] at h
  rw [sum_eq_lem_29 (fun i => χ (Y i) + χ (Z i)) hq fun j hj => by simp [hY.bot j hj, aux_sym_5944.bot j hj, h₀]] at h
  have h' := sum_eq_lem_29 (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [aux_eq_lem_10877 aux_sym_5944 (by omega), h₀]
  push_cast at h h'
  rwa [h'] at h
end Int

end aux_sym_4249.AuxNs278
