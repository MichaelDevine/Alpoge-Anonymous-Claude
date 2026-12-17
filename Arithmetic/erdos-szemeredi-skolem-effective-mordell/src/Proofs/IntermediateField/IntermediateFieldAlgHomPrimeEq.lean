module
public import Proofs.IntermediateField.IntermediateFieldDerivationLinearMapEqZero
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq2

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem sum_eq_lem_822 (hx : auxDef_12956 k x) (h : F) :
    h = ∑ i : Fin p, sumDef_230 p x h i ^ p * x ^ (i : ℕ) := by
  have hu := sum_eq_lem_833 p hx h
  rw [sumDef_230, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem aux_iff_lem_1752 {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have aux_sym_8999 : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [aux_sym_6047 k F] [CharP F p] in
private theorem le_of_sum_lem_19 (P : aux_sym_360 k F) {u : F} (hu : P.aux_sym_61 u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.aux_sym_61 g ≤ p * P.aux_sym_61 (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [aux_sym_360.aux_sym_61] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have h_step_42840 : ∀ i, c i ≠ 0 → P.aux_sym_61 (a i) = p * P.aux_sym_61 (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.aux_lem_136 (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.aux_eq_lem_11419, P.aux_eq_lem_11419, hu, mul_one]
  have aux_sym_10138 : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (aux_sym_10138 j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have aux_sym_8036 : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => aux_sym_8036 ?_
    have e' : P.aux_sym_61 (a i) = P.aux_sym_61 (a i₀) := by rw [aux_sym_360.aux_sym_61, aux_sym_360.aux_sym_61, e]
    rw [h_step_42840 i hci, h_step_42840 i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.aux_sym_61 (c i₀) - P.aux_sym_61 (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.aux_sym_61 (c i₀) - P.aux_sym_61 (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.aux_sym_61 (c i₀) - P.aux_sym_61 (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.aux_sym_61 (c i₀) - P.aux_sym_61 (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.aux_eq_lem_12141 (aux_sym_10138 j hj), P.aux_eq_lem_12141 hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.aux_sym_61 g = P.aux_sym_61 (a i₀) := by rw [aux_sym_360.aux_sym_61, aux_sym_360.aux_sym_61, hg']
  rw [this, ← h_step_42840 j hj]
  exact hle

private theorem aux_le_lem_1063 (P : aux_sym_360 k F) {g : F} (hc : primeDef_79 p P.u g ≠ 0) :
    P.aux_sym_61 g ≤ p * P.aux_sym_61 (primeDef_79 p P.u g) + (p - 1 : ℕ) :=
  le_of_sum_lem_19 p P P.exp_ne_zero_lem_2.2.1 _ (sum_eq_lem_822 p (aux_lem_28459 P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem aux_le_lem_10112 (hx : auxDef_12956 k x) (P : aux_sym_360 k F) {h : F} (hh : h ≠ 0)
    (hc : primeDef_79 p x h ≠ 0) :
    (P.aux_sym_61 h + auxDef_1521 k x P) / (p : ℤ) ≤ P.aux_sym_61 (primeDef_79 p x h) + auxDef_1521 k x P := by
  have hu := aux_lem_28459 (k := k) P
  have hd : aux_sym_1376 k P.u x ≠ 0 := (aux_iff_lem_1412 hu).1 hx
  have h_step_49534 := aux_eq_lem_2572 p hu hx h
  have hc' : primeDef_79 p P.u (h * aux_sym_1376 k P.u x) ≠ 0 := by
    rw [h_step_49534]
    exact mul_ne_zero hc hd
  have key := aux_le_lem_1063 p P hc'
  rw [h_step_49534, P.aux_lem_136 hc hd, P.aux_lem_136 hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [auxDef_1521, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem sum_eq_of_finset_lem_114 (P : aux_sym_360 k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    aux_sym_269 k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_269 k P.u P (f i) := by
  classical
  have hu := aux_lem_28459 (k := k) P
  refine Finset.induction_on s (by simpa using aux_eq_lem_9274 hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, aux_eq_lem_8275 hu P, ih, Finset.sum_insert ha]

private theorem alg_hom_sum_eq_of_finset_lem (P : aux_sym_360 k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    aux_sym_269 k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := aux_lem_28459 (k := k) P
  rw [aux_eq_lem_8275 hu P, sum_eq_of_finset_lem_114 P,
    aux_eq_zero_lem_1551 hu P (by rwa [aux_eq_lem_14274 hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_eq_lem_9274 hu P, aux_eq_lem_1886]

private theorem aux_lem_1574 (P : aux_sym_360 k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, h_step_47391⟩ := alg_hom_le_lem_32 P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, h_step_47391]
    ring

private theorem alg_hom_finset_le_lem_10 (P : aux_sym_360 k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.exp_ne_zero_lem_2.2.2
  have hf : P.1 (c * P.u ^ (-P.aux_sym_61 c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.aux_lem_29087, P.aux_lem_136 hc (pow_ne_zero _ u0), ← zpow_natCast, P.aux_eq_lem_11419,
      P.exp_ne_zero_lem_2.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := aux_lem_1574 P hf (-P.aux_sym_61 c).toNat
  refine ⟨(-P.aux_sym_61 c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.aux_sym_61 c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.aux_sym_61 c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem aux_eq_lem_16478 (P : aux_sym_360 k F) (c : F) {i : ℕ} (hi : i < p) :
    aux_sym_269 k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then aux_sym_269 k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := alg_hom_finset_le_lem_10 P c
  have u0 := P.exp_ne_zero_lem_2.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.aux_lem_29087 _).1 (by rw [P.exp_ne_zero_lem_2.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have aux_sym_4200 : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [aux_sym_4200, alg_hom_sum_eq_of_finset_lem P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    alg_hom_sum_eq_of_finset_lem P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := aux_iff_lem_1752 p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((aux_iff_lem_1752 p hi).1 h).2, mul_zero]

private theorem aux_eq_lem_9827 (P : aux_sym_360 k F) (g : F) :
    aux_sym_269 k P.u P (primeDef_79 p P.u g) ^ p = aux_sym_269 k P.u P g := by
  have hu := aux_lem_28459 (k := k) P
  have e := sum_eq_lem_822 p hu g
  conv_rhs => rw [e]
  rw [sum_eq_of_finset_lem_114 P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [aux_eq_lem_16478 p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [aux_eq_lem_16478 p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aux_eq_lem_13127 (hx : auxDef_12956 k x) (P : aux_sym_360 k F) (h : F) :
    aux_sym_269 k x P (primeDef_79 p x h) ^ p = aux_sym_269 k x P h := by
  have hu := aux_lem_28459 (k := k) P
  have aux_sym_6294 : ∀ y, aux_sym_269 k P.u P y = auxDef_6788 P y := fun y => by
    rw [aux_sym_269, aux_eq_lem_14274 hu, mul_one]
  have := aux_eq_lem_9827 p P (h * aux_sym_1376 k P.u x)
  rw [aux_eq_lem_2572 p hu hx h, aux_sym_6294, aux_sym_6294] at this
  exact this

end AuxNs4718
