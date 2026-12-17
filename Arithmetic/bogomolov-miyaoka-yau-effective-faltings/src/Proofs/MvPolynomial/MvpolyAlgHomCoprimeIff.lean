import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5852

open aux_sym_5167.AuxNs6291 aux_sym_5167.AuxNs6291.AuxNs4657

theorem aux_iff_lem_332 {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ aux_sym_277 a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [aux_sym_277, Finset.mem_filter, Finset.mem_product]

theorem aux_mem_lem_305 {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ aux_sym_277 a b := by
  rw [aux_iff_lem_332]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem lt_of_coprime_lem_4 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ aux_sym_277 a b) (aux_sym_8036 : p ≠ (b, 0)) {v w : ℤ} (aux_sym_6589 : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := aux_iff_lem_332.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact aux_sym_8036 (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) aux_sym_6589
  have aux_sym_7333 : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have aux_sym_7858 : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' aux_sym_7333
  have h_step_6154 : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have h_step_30065 := not_lt.mp hcon
  nlinarith

theorem aux_lt_lem_469 {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ aux_sym_277 a b) {v w : ℤ}
    (aux_sym_6589 : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (aux_iff_lem_332.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) aux_sym_6589
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_eq_lem_14914 (hM : auxDef_6758) (P : aux_sym_9762 k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.aux_sym_61 (y ^ j) = j * P.aux_sym_61 y := by
  rcases h with h | h
  · exact P.aux_lem_108 hM h j
  · subst h
    simp [P.aux_lem_603 hM]

theorem alg_hom_lem_95 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.aux_sym_61 x + j * P.aux_sym_61 y) :
    P.aux_decl_218 n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have h_step_52459 : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.alg_hom_eq_lem_51 hM hC hc, hM k F P _ _ (pow_ne_zero i hx) h_step_52459,
    P.aux_lem_108 hM hx, aux_eq_lem_14914 hM P h']
  exact hn h'

theorem aux_ne_zero_lem_963 (hM : auxDef_6758) (P : aux_sym_9762 k F) {u s : F} (hu : u ≠ 0)
    (hs : P.aux_decl_218 (P.aux_sym_61 u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.aux_sym_7075 hM hs
  rw [← hus] at this
  have := (P.aux_iff_lem_967 hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [AuxNs699 k F] in
theorem mvpoly_alg_hom_mem_lem_4 (x y : F) :
    MvPolynomial.aeval ![x, y] (aux_sym_3472 a b c) =
      y ^ a + ∑ p ∈ aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [aux_sym_3472, map_sum]

theorem eq_of_alg_hom_coprime_lem (h : AuxNs2638) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : aux_sym_9762 k F) (hP : P.aux_sym_61 x < 0) : (a : ℤ) * P.aux_sym_61 y = b * P.aux_sym_61 x := by
  have hM := h.aux_sym_7194
  have hC := h.fld_124
  have hA := h.aux_sym_3120
  by_contra aux_sym_8036
  rw [← Finset.add_sum_erase _ _ (aux_mem_lem_305 ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (aux_sym_277 a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have h_step_17854 : P.aux_decl_218 (min ((a : ℤ) * P.aux_sym_61 y) ((b : ℤ) * P.aux_sym_61 x) + 1) T := by
    refine P.sum_mem_of_finset_lem_38 hA _ _ _ fun p hp => alg_hom_lem_95 hM hC P hx _ _ _ fun _ => ?_
    exact lt_of_coprime_lem_4 ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have h_step_51762 : P.aux_sym_61 (algebraMap k F (c (b, 0)) * x ^ b) = b * P.aux_sym_61 x := by
    rw [P.alg_hom_eq_lem_51 hM hC hc, P.aux_lem_108 hM hx]
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.aux_sym_210
      rw [this] at hlt
      have : (b : ℤ) * P.aux_sym_61 x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.aux_sym_61 (y ^ a) = a * P.aux_sym_61 y := P.aux_lem_108 hM hy a
    refine aux_ne_zero_lem_963 hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [h_step_51762]; omega)) ?_
    rwa [min_eq_left hlt.le] at h_step_17854
  ·
    refine aux_ne_zero_lem_963 hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [h_step_51762]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.aux_lem_108 hM hy]; omega)
    · rwa [min_eq_right hlt.le] at h_step_17854

theorem of_alg_hom_sum_lem_6 (h : AuxNs2638) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ aux_sym_277 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : aux_sym_9762 k F) (hP : 0 ≤ P.aux_sym_61 x) : P.aux_decl_218 0 y := by
  have hM := h.aux_sym_7194
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => aux_ne_zero_lem_963 hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.aux_lem_108 hM hy]
  refine P.sum_mem_of_finset_lem_38 h.aux_sym_3120 _ _ _ fun p hp => alg_hom_lem_95 hM h.fld_124 P hx _ _ _ fun _ => ?_
  have := aux_lt_lem_469 hp hP hw
  omega

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5852
