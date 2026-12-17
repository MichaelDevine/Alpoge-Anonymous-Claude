module
public import Proofs.MvPolynomial.MvpolyPolySubmodule18
public import Proofs.MvPolynomial.MvpolySubmoduleFinsetDefs2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_lt_lem_18 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem aux_lt_lem_633 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem aux_lem_11979 (w : aux_sym_384 dep → ℝ) (s : aux_sym_87 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_3350 (ω : ι → ℝ) (s s' : aux_sym_87 dep) : aux_sym_10383 p ω (s + s') = aux_sym_10383 p ω s + aux_sym_10383 p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_7500 (s s' : aux_sym_87 dep) : aux_decl_372 p (s + s') = aux_decl_372 p s + aux_decl_372 p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsupp_eq_lem_75 (ω : ι → ℝ) (β : aux_sym_384 dep) (e : ℕ) :
    aux_sym_10383 p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [aux_sym_10383, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_12472 (l l' : ι) : aux_sym_5845 {l} l' = if l' = l then 1 else 0 := by
  unfold aux_sym_5845; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_le_lem_303 (l l' : ι) : 0 ≤ aux_sym_5845 {l} l' := by
  unfold aux_sym_5845; split_ifs <;> norm_num

theorem aux_le_lem_4357 {s : aux_sym_87 dep} {β : aux_sym_384 dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ aux_sym_10383 p (aux_sym_5845 {β.1.1}) s := by
  have hp := aux_lt_lem_18 (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (aux_sym_5845 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [aux_eq_lem_12472, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ aux_sym_10383 p (aux_sym_5845 {β.1.1}) s := by
        rw [aux_sym_10383, aux_lem_11979]
        exact Finset.single_le_sum
          (f := fun γ : aux_sym_384 dep => (s γ : ℝ) * (aux_sym_5845 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (aux_le_lem_303 _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def AuxNs1472 (u : ι → ℕ) (s : aux_sym_87 dep) : Prop :=
  ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def AuxNs6119 (u : ι → ℕ) (s : aux_sym_87 dep) : Prop := AuxNs1472 p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_29437 : AuxStruct45 (AuxNs1472 p (dep := dep)) :=
  ⟨fun l => by rw [aux_sym_10383, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [aux_eq_lem_3350, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem AuxNs1472.aux_le_lem_3728 {u : ι → ℕ} {s : aux_sym_87 dep} (h : AuxNs1472 p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := aux_lt_lem_18 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, aux_sym_10383, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem aux_lem_824 (u u' : ι → ℕ) (s s' : aux_sym_87 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : AuxNs1472 p u s)
    (h' : AuxNs1472 p u' s') : AuxNs6119 p (u + u') (s + s') := by
  have h1 := h.aux_le_lem_3728 hu
  have h2 := h'.aux_le_lem_3728 hu'
  exact ⟨aux_lem_29437.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem finsupp_lem_20 (β : aux_sym_384 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    AuxNs1472 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := aux_lt_lem_18 (p := p)
  intro l
  rw [finsupp_eq_lem_75, aux_eq_lem_12472]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def aux_sym_5268 (a s : aux_sym_87 dep) : Prop :=
  (∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) a) ∧ aux_decl_372 p a ≤ aux_decl_372 p s

variable (p) in
def auxDef_9519 (a s : aux_sym_87 dep) : Prop :=
  (∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) a) ∧ aux_decl_372 p a < aux_decl_372 p s

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_31566 : AuxStruct45 (aux_sym_5268 p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [aux_eq_lem_3350, h.1 l, h'.1 l],
      by simpa only [aux_eq_lem_7500] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_12879 (a b s s' : aux_sym_87 dep) (h : auxDef_9519 p a s) (h' : aux_sym_5268 p b s') : auxDef_9519 p (a + b) (s + s') :=
  ⟨fun l => by simp only [aux_eq_lem_3350, h.1 l, h'.1 l],
    by simpa only [aux_eq_lem_7500] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem AuxNs6119.aux_sym_9902 {β : aux_sym_384 dep} {s : aux_sym_87 dep}
    (h : AuxNs6119 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    auxDef_9519 p (Finsupp.single β 1) s := by
  have hp := aux_lt_lem_18 (p := p)
  have aux_sym_8921 : ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) (Finsupp.single β 1) := fun l => by
    have h1 := finsupp_lem_20 (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : aux_sym_10383 p (aux_sym_5845 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [aux_sym_8921, finsupp_eq_lem_75, aux_eq_lem_12472, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : aux_sym_384 dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := aux_le_lem_4357 (p := p) hγ
    have h_step_5677 : γ.1.1 = β.1.1 := by
      by_contra aux_sym_8036
      rw [aux_sym_8921, finsupp_eq_lem_75, aux_eq_lem_12472, if_neg (Ne.symm aux_sym_8036), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨h_step_5677, not_lt.1 fun hlt => ?_⟩
    rw [h_step_5677, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ aux_lt_lem_633 hlt)]
  have h_step_12338 : ∀ γ : aux_sym_384 dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (aux_sym_5845 {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [aux_eq_lem_12472, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, h_step_41139, aux_sym_10764⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : aux_sym_10383 p (aux_sym_5845 {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [aux_sym_10383, aux_lem_11979, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [aux_eq_lem_12472, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨aux_sym_8921, ?_⟩
  have aux_sym_8976 : aux_decl_372 p (Finsupp.single β 1) = β.1.2 * aux_sym_10383 p (aux_sym_5845 {β.1.1}) s := by
    rw [hβ, aux_decl_372, Finsupp.weight_single, one_smul, mul_one_div]
  rw [aux_sym_8976, aux_sym_10383, aux_decl_372, aux_lem_11979, aux_lem_11979, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [h_step_12338 γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero h_step_41139
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast aux_sym_10764
    rw [h_step_12338 γ₀ h_step_41139]; gcongr

theorem AuxNs1472.aux_le_lem_93 {l : ι} {n : ℕ} {s : aux_sym_87 dep} (h : AuxNs1472 p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := aux_lt_lem_18 (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ aux_sym_10383 p (aux_sym_5845 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [aux_sym_10383, aux_lem_11979]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : aux_sym_5845 {l} β.1.1 ≤ 1 := by rw [aux_eq_lem_12472]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem finset_sum_le_lem_119 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
