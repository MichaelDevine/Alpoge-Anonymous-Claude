import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly130

section

noncomputable section

namespace aux_sym_4781.aux_sym_8528.AuxNs6562
open aux_sym_4781.aux_sym_8528 MvPolynomial

section House

variable {X s : ℕ}

private theorem aux_le_lem_1327 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem aux_lem_13898 (hX : 2 ≤ X) (b : ℕ) : AuxNs211 X b (0 : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [aux_le_lem_1327 hX hr]) b

theorem aux_lem_4770 (hX : 2 ≤ X) (b : ℕ) : AuxNs211 X b (1 : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [aux_le_lem_1327 hX hr])

theorem aux_lem_18637 (hX : 2 ≤ X) (n : ℕ) : AuxNs211 X n (n : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (aux_le_lem_1327 hX hr) n

theorem aux_lem_342 {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : AuxNs211 X b (c : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have aux_sym_1661 : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using aux_sym_1661
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : auxDef_4380) (hX : 2 ≤ X)
include hH hX

theorem aux_lem_21221 {a b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X a y) (hab : a ≤ b) : AuxNs211 X b y :=
  (hH s X a b y y hX).1 h hab

theorem aux_lem_17714 {b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X b y) : AuxNs211 X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem aux_lem_25441 {a b : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X b y') :
    AuxNs211 X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem aux_lem_9339 {a b : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X b y') :
    AuxNs211 X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem aux_lem_26649 {b : ℕ} {P : mvpolyDef_89 s} (h : aux_sym_270 X b P) : AuxNs211 X b (ringHomDef P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem aux_lem_144 {b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X b y) (k : ℕ) : AuxNs211 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using aux_lem_4770 (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_9339 hH hX ih h

theorem sum_lem_210 {ι : Type*} (t : Finset ι) (g : ι → auxDef_9537 s) {a : ℕ}
    (h : ∀ i ∈ t, AuxNs211 X a (g i)) : AuxNs211 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_13898 (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine aux_lem_21221 hH hX (aux_lem_25441 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : intermediateFieldDef_17 s}

theorem aux_lem_12207 (hX : 2 ≤ X) {b : ℕ} (y : auxDef_9537 s) (hy : (y : auxDef_5737 s) ∈ K)
    (h : AuxNs211 X b y) :
    aux_sym_907 X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, aux_lem_4770 hX b, one_ne_zero, by simp⟩

theorem aux_lem_4932 (hX : 2 ≤ X) (b : ℕ) : aux_sym_907 X b (0 : K) :=
  ⟨0, 1, by simp, by simp, aux_lem_13898 hX b, aux_lem_4770 hX b, one_ne_zero, by simp⟩

theorem aux_lem_24765 (hX : 2 ≤ X) (b : ℕ) : aux_sym_907 X b (1 : K) :=
  ⟨1, 1, by simp, by simp, aux_lem_4770 hX b, aux_lem_4770 hX b, one_ne_zero, by simp⟩

theorem aux_lem_30684 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : aux_sym_907 X b (c : K) :=
  ⟨c, 1, by simp, by simp, aux_lem_342 c hc, aux_lem_4770 hX b, one_ne_zero, by simp⟩

variable (hH : auxDef_4380) (hX : 2 ≤ X)
include hH hX

theorem aux_lem_26520 {a b : ℕ} {f : K} (h : aux_sym_907 X a f) (hab : a ≤ b) : aux_sym_907 X b f :=
  let ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  ⟨y, z, hy, hz, aux_lem_21221 hH hX h_step_8828 hab, aux_lem_21221 hH hX h_step_44395 hab, h_step_18726, he⟩

theorem aux_lem_14512 {b : ℕ} {f : K} (h : aux_sym_907 X b f) : aux_sym_907 X b (-f) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, aux_lem_17714 hH hX h_step_8828, h_step_44395, h_step_18726, ?_⟩
  push_cast
  linear_combination -he

theorem aux_lem_21047 {a c : ℕ} {f g : K} (h : aux_sym_907 X a f) (h' : aux_sym_907 X c g) :
    aux_sym_907 X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  obtain ⟨y', z', hy', hz', h_step_4772, h_step_12074, h_step_19906, aux_sym_7719⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    aux_lem_9339 hH hX h_step_8828 h_step_4772, aux_lem_9339 hH hX h_step_44395 h_step_12074, mul_ne_zero h_step_18726 h_step_19906, ?_⟩
  push_cast
  linear_combination ((g : auxDef_5737 s) * z') * he + (y : auxDef_5737 s) * aux_sym_7719

theorem aux_lem_26949 {a c : ℕ} {f g : K} (h : aux_sym_907 X a f) (h' : aux_sym_907 X c g) :
    aux_sym_907 X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  obtain ⟨y', z', hy', hz', h_step_4772, h_step_12074, h_step_19906, aux_sym_7719⟩ := h'
  have hnum := aux_lem_25441 hH hX (aux_lem_9339 hH hX h_step_8828 h_step_12074) (aux_lem_9339 hH hX h_step_44395 h_step_4772)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, aux_lem_21221 hH hX (aux_lem_9339 hH hX h_step_44395 h_step_12074) (by omega),
    mul_ne_zero h_step_18726 h_step_19906, ?_⟩
  push_cast
  linear_combination (z' : auxDef_5737 s) * he + (z : auxDef_5737 s) * aux_sym_7719

omit hH in
theorem aux_lem_25119 {b : ℕ} {f : K} (h : aux_sym_907 X b f) : aux_sym_907 X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using aux_lem_4932 hX b
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  have hf' : (f : auxDef_5737 s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, h_step_18726] at he
  refine ⟨z, y, hz, hy, h_step_44395, h_step_8828, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem card_sum_mem_of_finset_lem_6 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, aux_sym_907 X a (g i)) :
    aux_sym_907 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_4932 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact aux_lem_26520 hH hX (aux_lem_26949 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem card_prod_mem_of_finset_lem_5 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, aux_sym_907 X a (g i)) :
    aux_sym_907 X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_24765 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact aux_lem_21047 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_lem_15588 {a : ℕ} {f : K} (h : aux_sym_907 X a f) (k : ℕ) : aux_sym_907 X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using aux_lem_24765 (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_21047 hH hX ih h

theorem aux_lem_24606 {a : ℕ} {f : K} (h : aux_sym_907 X a f) (u : ℤˣ) : aux_sym_907 X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using aux_lem_14512 hH hX h

end Fraction

end aux_sym_4781.aux_sym_8528.AuxNs6562
