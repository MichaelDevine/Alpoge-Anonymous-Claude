module

public import Mathlib

@[expose] public section

open Finset
namespace PlacedTensorLiouville.WittSubspaceNs50

variable {L : Type*} [Lattice L] [OrderBot L]

def core_arithmetic_eq_zero_lem_8 (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

private def pre (S S' : ℕ → L) (i k : ℕ) : L := (range k).sup fun a => S a ⊓ S' (i - a)

private theorem core_arithmetic_eq_lem_11734 (S S' : ℕ → L) (i k : ℕ) :
    pre S S' i (k + 1) = S k ⊓ S' (i - k) ⊔ pre S S' i k := by
  simp only [pre, range_add_one, sup_insert]

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem core_arithmetic_le_lem_4528 {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ core_arithmetic_eq_zero_lem_8 S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem core_arithmetic_le_lem_2652 (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : core_arithmetic_eq_zero_lem_8 S S' i ≤ t :=
  Finset.sup_le fun j hj => h j (i - j) (by simp at hj; omega)

theorem core_arithmetic_le_lem_4432 : core_arithmetic_eq_zero_lem_8 S S' 0 = S 0 ⊓ S' 0 := by
  simp [core_arithmetic_eq_zero_lem_8]

theorem core_arithmetic_le_lem_4350 (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    core_arithmetic_eq_zero_lem_8 S S' i ≤ S j ⊔ S' j' :=
  core_arithmetic_le_lem_2652 fun k k' hk => by
    rcases le_or_gt j k with hjk | hjk
    · exact inf_le_left.trans ((hS hjk).trans le_sup_left)
    · exact inf_le_right.trans ((hS' (by omega : j' ≤ k')).trans le_sup_right)

theorem core_arithmetic_le_lem_6128 (hS : Antitone S) : core_arithmetic_eq_zero_lem_8 S S' i ≤ S 0 :=
  core_arithmetic_le_lem_2652 fun j _ _ => inf_le_left.trans (hS (Nat.zero_le j))

theorem core_arithmetic_le_lem_994 (hS' : Antitone S') : core_arithmetic_eq_zero_lem_8 S S' i ≤ S' 0 :=
  core_arithmetic_le_lem_2652 fun _ j' _ => inf_le_right.trans (hS' (Nat.zero_le j'))

theorem core_arithmetic_le_lem_3862 [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S')
    (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ core_arithmetic_eq_zero_lem_8 S S' i := by
  have hpre : ∀ k, pre S S' i k ≤ S' (i + 1 - k) := fun k =>
    Finset.sup_le fun a ha => inf_le_right.trans (hS' (by simp at ha; omega))
  have key : ∀ k ≤ i, t ≤ pre S S' i k ⊔ S k := by
    intro k hk
    induction k with
    | zero => simpa [pre] using h₀
    | succ k ih =>
      have h1 := le_inf (ih (by omega)) (h k (i - k - 1) (by omega))
      rw [show i - k - 1 + 1 = i - k by omega, sup_comm (S (k + 1)),
        sup_inf_assoc_of_le _ ((hpre k).trans ((hS' (show i - k ≤ i + 1 - k by omega)).trans
          le_sup_left)), ← inf_sup_assoc_of_le _ (hS k.le_succ)] at h1
      simpa only [core_arithmetic_eq_lem_11734, sup_comm, sup_left_comm, sup_assoc] using h1
  have h2 := le_inf (key i le_rfl) h₀'
  rw [sup_inf_assoc_of_le _ ((hpre i).trans (hS' (Nat.zero_le _)))] at h2
  rwa [show core_arithmetic_eq_zero_lem_8 S S' i = pre S S' i (i + 1) from rfl, core_arithmetic_eq_lem_11734, Nat.sub_self, sup_comm]

theorem abs_lt_lem_356 {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) :
    core_arithmetic_eq_zero_lem_8 S S' i = ⊥ :=
  eq_bot_iff.2 <| core_arithmetic_le_lem_2652 fun j j' h => by
    rcases lt_or_ge m j with hj | hj
    · simp [(hb j hj).1]
    · simp [(hb j' (by omega)).2]

theorem core_arithmetic_prop_lem_1352 {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) :
    P (core_arithmetic_eq_zero_lem_8 S S' i) :=
  Finset.sup_induction hbot (fun a ha b hb => hsup a b ha hb)
    fun j _ => hinf _ _ (hP j).1 (hP (i - j)).2
end Out

def coreArithmeticDef_1090 (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def coreArithmeticDef_2336 (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section CoreArithmeticNs2854
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem core_arithmetic_eq_lem_17104 : Antitone (coreArithmeticDef_1090 S) := fun a b h => hS (by omega)
omit [OrderBot L] in
theorem core_arithmetic_eq_lem_8116 : Antitone (coreArithmeticDef_2336 S) := fun a b h => hS (by omega)

include hS'

omit hS hS' in
theorem core_arithmetic_eq_lem_20864 : core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') 1 = core_arithmetic_eq_zero_lem_8 S S' 1 := by
  simp [core_arithmetic_eq_zero_lem_8, coreArithmeticDef_1090, range_add_one]

private theorem core_arithmetic_le_lem_3620 {p q i : ℕ} (h : (p + 1) / 2 + (q + 1) / 2 = i) :
    S p ⊓ S' q ≤ core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans (core_arithmetic_le_lem_4528 (S := coreArithmeticDef_1090 S) (S' := coreArithmeticDef_1090 S') h)

private theorem core_arithmetic_le_lem_670 {p q i : ℕ} (h : p / 2 + q / 2 = i) :
    S p ⊓ S' q ≤ core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans
    (core_arithmetic_le_lem_4528 (S := coreArithmeticDef_2336 S) (S' := coreArithmeticDef_2336 S') h)

theorem core_arithmetic_eq_lem_3194 (i : ℕ) :
    core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1) ⊔ core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') i = core_arithmetic_eq_zero_lem_8 S S' (2 * i) := by
  apply le_antisymm
  · refine sup_le (core_arithmetic_le_lem_2652 fun a b h => ?_) (core_arithmetic_le_lem_2652 fun a b h => core_arithmetic_le_lem_4528 (S := S) (S' := S')
      (by omega))
    exact (inf_le_inf (hS (min_le_left (2 * a - 1) (2 * i)))
      (hS' (show 2 * i - min (2 * a - 1) (2 * i) ≤ 2 * b - 1 by omega))).trans (core_arithmetic_le_lem_4528 (by omega))
  · refine core_arithmetic_le_lem_2652 fun p q h => ?_
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · exact le_sup_of_le_right (core_arithmetic_le_lem_670 hS hS' (by omega))
    · exact le_sup_of_le_left (core_arithmetic_le_lem_3620 hS hS' (by omega))

theorem core_arithmetic_eq_lem_18350 [IsModularLattice L] (i : ℕ) :
    core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1) ⊓ core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') i = core_arithmetic_eq_zero_lem_8 S S' (2 * i + 1) := by
  apply le_antisymm
  · refine core_arithmetic_le_lem_3862 hS hS' (inf_le_right.trans (core_arithmetic_le_lem_6128 (core_arithmetic_eq_lem_8116 hS)))
      (inf_le_right.trans (core_arithmetic_le_lem_994 (core_arithmetic_eq_lem_8116 hS'))) fun j j' h => ?_
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · exact inf_le_left.trans ((core_arithmetic_le_lem_4350 (core_arithmetic_eq_lem_17104 hS) (core_arithmetic_eq_lem_17104 hS')
        (by omega : j / 2 + 1 + (j' / 2 + 1) = i + 1 + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · exact inf_le_right.trans ((core_arithmetic_le_lem_4350 (core_arithmetic_eq_lem_8116 hS) (core_arithmetic_eq_lem_8116 hS')
        (by omega : (j + 1) / 2 + (j' + 1) / 2 = i + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · exact le_inf (core_arithmetic_le_lem_2652 fun p q h => core_arithmetic_le_lem_3620 hS hS' (by omega))
      (core_arithmetic_le_lem_2652 fun p q h => core_arithmetic_le_lem_670 hS hS' (by omega))
end CoreArithmeticNs2854

theorem sum_mem_lem_312 (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.mul_succ, sum_range_succ, ih]; ring

theorem sum_mem_lem_1666 [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1)) + χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') i) - e ≤
      χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1) ⊔ core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') i) +
        χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1) ⊓ core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') i)) :
    ∑ i ∈ range (m + 1), χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (core_arithmetic_eq_zero_lem_8 S S' (i + 1)) := by
  have key : ∑ j ∈ range m, (χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (j + 1 + 1)) +
      χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') (j + 1)) - e) ≤
      ∑ j ∈ range m, (χ (core_arithmetic_eq_zero_lem_8 S S' (2 * j + 1 + 1)) + χ (core_arithmetic_eq_zero_lem_8 S S' (2 * (j + 1) + 1))) :=
    sum_le_sum fun j _ => by
      simpa only [core_arithmetic_eq_lem_3194 hS hS', core_arithmetic_eq_lem_18350 hS hS', Nat.mul_succ] using hχ (j + 1)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at key
  have hd : core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') (m + 1) = core_arithmetic_eq_zero_lem_8 S S' (2 * m + 1 + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ← core_arithmetic_eq_lem_3194 hS hS', hb, bot_sup_eq]
  linarith [congrArg χ hd, sum_mem_lem_312 (fun k => χ (core_arithmetic_eq_zero_lem_8 S S' (k + 1))) (m + 1),
    congrArg χ (core_arithmetic_eq_lem_20864 : core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (0 + 1) = core_arithmetic_eq_zero_lem_8 S S' (2 * 0 + 1)),
    sum_range_succ' (fun j => χ (core_arithmetic_eq_zero_lem_8 S S' (2 * j + 1))) m,
    sum_range_succ (fun j => χ (core_arithmetic_eq_zero_lem_8 S S' (2 * j + 1 + 1))) m,
    sum_range_succ' (fun i => χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (i + 1))) m,
    sum_range_succ (fun i => χ (core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') (i + 1))) m]

theorem sum_le_lem_1004 [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S)
    (hS' : Antitone S') (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (core_arithmetic_eq_zero_lem_8 S S' (i + 1)) := by
  have he : 0 ≤ e := by simpa using hχ _ _ (hP 0).1 (hP 0).1
  induction q generalizing S S' with
  | zero =>
    have h1 : core_arithmetic_eq_zero_lem_8 S S' 1 = S 1 ⊔ S' 1 := by
      simp [core_arithmetic_eq_zero_lem_8, range_add_one, inf_eq_left.2 ((hS zero_le_one).trans h0.le),
        inf_eq_right.2 ((hS' zero_le_one).trans h0.ge)]
    have h2 : core_arithmetic_eq_zero_lem_8 S S' 2 = S 1 ⊓ S' 1 := by simp [core_arithmetic_eq_zero_lem_8, range_add_one, hb 2 (by norm_num)]
    norm_num [sum_range_succ, h1, h2]
    linarith [hχ _ _ (hP 1).1 (hP 1).2]
  | succ q ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (n := 2 ^ (q + 1)) (by positivity)
    have hbot : P ⊥ := (hb _ (Nat.lt_succ_self _)).1 ▸ (hP (2 ^ (q + 1) + 1)).1
    have h_step_hyp_61396 := ih (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (core_arithmetic_eq_lem_17104 hS) (core_arithmetic_eq_lem_17104 hS') (by simp [coreArithmeticDef_1090, h0])
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have h_step_hyp_39592 := ih (coreArithmeticDef_2336 S) (coreArithmeticDef_2336 S') (core_arithmetic_eq_lem_8116 hS) (core_arithmetic_eq_lem_8116 hS') (by simp [coreArithmeticDef_2336, h0])
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have hbc : core_arithmetic_eq_zero_lem_8 (coreArithmeticDef_1090 S) (coreArithmeticDef_1090 S') (m + 2) = ⊥ :=
      abs_lt_lem_356 (m := 2 ^ q) (fun j hj => hb _ (by omega)) (by omega)
    have hL := sum_mem_lem_1666 hS hS' m hbc χ e fun i => hχ _ _
      (core_arithmetic_prop_lem_1352 hbot (fun j => hP _) hsup hinf _)
      (core_arithmetic_prop_lem_1352 hbot (fun j => hP _) hsup hinf _)
    have hA : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (coreArithmeticDef_1090 S (j + 1)) + χ (coreArithmeticDef_1090 S' (j + 1))) +
        ∑ j ∈ range (2 ^ q), (χ (coreArithmeticDef_2336 S (j + 1)) + χ (coreArithmeticDef_2336 S' (j + 1))) := by
      rw [pow_succ', sum_mem_lem_312]
      rfl
    have h_abs_hyp_162 : (m : ℝ) = 2 * 2 ^ q - 1 :=
      eq_sub_of_add_eq (by rw [← pow_succ']; exact_mod_cast hm.symm)
    rw [hm] at h_step_hyp_61396 h_step_hyp_39592
    rw [hA, pow_succ' _ (q + 1), hm]
    rw [h_abs_hyp_162] at hL
    push_cast
    rw [pow_succ]
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure CoreArithmeticStruct494 (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : CoreArithmeticStruct494 r Y) (IsConvexMeasureExistsPred82 : CoreArithmeticStruct494 r Z)

include hY in
theorem abs_le_lem_564 (IsConvexMeasureExistsPred82 : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · simp [hY.bot j h]
  rcases lt_or_ge j (-(r : ℤ)) with h' | h'
  · exact (inf_le_inf (hY.top j) (IsConvexMeasureExistsPred82 (by omega : i - -(r : ℤ) ≤ i - j))).trans
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)

include IsConvexMeasureExistsPred82 in
theorem abs_lt_lem_342 {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  eq_bot_iff.2 <| Finset.sup_le fun j hj => by
    have := mem_Icc.1 hj
    simp [IsConvexMeasureExistsPred82.bot (i - j) (by omega)]

include hY IsConvexMeasureExistsPred82 in
theorem core_arithmetic_eq_lem_4768 (i : ℕ) :
    core_arithmetic_eq_zero_lem_8 (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  apply le_antisymm
  · refine core_arithmetic_le_lem_2652 fun j j' h => ?_
    convert abs_le_lem_564 hY IsConvexMeasureExistsPred82.anti (i - 2 * r : ℤ) (j - r) using 3
    omega
  · refine Finset.sup_le fun k hk => ?_
    have hk := mem_Icc.1 hk
    rcases le_or_gt (k + r) i with hki | hki
    · convert core_arithmetic_le_lem_4528 (S := fun j : ℕ => Y (j - r)) (S' := fun j : ℕ => Z (j - r)) (i := i)
        (j := (k + r).toNat) (j' := i - (k + r).toNat) (by omega) using 3 <;> omega
    · refine (inf_le_inf (hY.anti (by omega : (i : ℤ) - r ≤ k)) ((IsConvexMeasureExistsPred82.top _).trans ?_)).trans
        (core_arithmetic_le_lem_4528 (S := fun j : ℕ => Y (j - r)) (S' := fun j : ℕ => Z (j - r)) (i := i) (j := i)
          (j' := 0) (by omega))
      simp

theorem sum_mem_lem_68 (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n)
    (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  have hz : ∑ j ∈ Ico (2 * r) n, f (((j + 1 : ℕ) : ℤ) - r) = 0 :=
    sum_eq_zero fun j hj => hf _ (by simp at hj; omega)
  rw [← sum_range_add_sum_Ico _ hn, hz, add_zero]
  refine sum_nbij' (fun j : ℕ => ((j + 1 : ℕ) : ℤ) - r) (fun i => (i + r - 1).toNat) ?_ ?_ ?_ ?_
    fun _ _ => rfl <;> intro a ha <;> simp at ha ⊢ <;> omega

include hY IsConvexMeasureExistsPred82 in
theorem sum_le_lem_928 [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ)
    (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have h_eq_hyp_1326 := sum_le_lem_1004 q (fun j : ℕ => Y (j - r)) (fun j : ℕ => Z (j - r))
    (fun a b hab => hY.anti (by omega))
    (fun a b hab => IsConvexMeasureExistsPred82.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), IsConvexMeasureExistsPred82.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  have hL := sum_mem_lem_68 (fun i => χ (Y i) + χ (Z i)) hq
    fun j hj => by simp [hY.bot j hj, IsConvexMeasureExistsPred82.bot j hj, h₀]
  have hR := sum_mem_lem_68 (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [abs_lt_lem_342 IsConvexMeasureExistsPred82 (by push_cast at hj; omega), h₀]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← core_arithmetic_eq_lem_4768 hY IsConvexMeasureExistsPred82] at hR
  linarith
end Int

end PlacedTensorLiouville.WittSubspaceNs50
