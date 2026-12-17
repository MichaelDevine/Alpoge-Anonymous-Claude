module
public import Proofs.MvPolynomial.MvpolyPolySubmodule18
public import Proofs.MvPolynomial.MvpolySubmoduleFinsetDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_lt_lem_18 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem aux_lt_lem_633 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem aux_lem_11979 (w : aux_sym_384 dep → ℝ) (s : aux_sym_87 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_3350 (ω : ι → ℝ) (s s' : aux_sym_87 dep) : aux_sym_10383 p ω (s + s') = aux_sym_10383 p ω s + aux_sym_10383 p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_7500 (s s' : aux_sym_87 dep) : aux_decl_372 p (s + s') = aux_decl_372 p s + aux_decl_372 p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsupp_eq_lem_75 (ω : ι → ℝ) (β : aux_sym_384 dep) (e : ℕ) :
    aux_sym_10383 p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [aux_sym_10383, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_eq_lem_12472 (l l' : ι) : aux_sym_5845 {l} l' = if l' = l then 1 else 0 := by simp [aux_sym_5845]

omit [Fact p.Prime] [Fintype ι] in
theorem aux_le_lem_303 (l l' : ι) : 0 ≤ aux_sym_5845 {l} l' := by
  rw [aux_eq_lem_12472]
  split_ifs <;> norm_num

theorem aux_le_lem_4357 {s : aux_sym_87 dep} {β : aux_sym_384 dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ aux_sym_10383 p (aux_sym_5845 {β.1.1}) s := by
  have hp := aux_lt_lem_18 (p := p)
  rw [aux_sym_10383, aux_lem_11979]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : aux_sym_384 dep => s γ * (aux_sym_5845 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (aux_le_lem_303 _ _) (by positivity))) (Finset.mem_univ β))
  rw [aux_eq_lem_12472, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def AuxNs1472 (u : ι → ℕ) (s : aux_sym_87 dep) : Prop := ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def AuxNs6119 (u : ι → ℕ) (s : aux_sym_87 dep) : Prop := AuxNs1472 p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_29437 : AuxStruct45 (AuxNs1472 p (dep := dep)) where
  zero l := by simp [aux_sym_10383]
  add u u' s s' h h' l := by
    rw [aux_eq_lem_3350, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem AuxNs1472.aux_le_lem_3728 {u : ι → ℕ} {s : aux_sym_87 dep} (h : AuxNs1472 p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := aux_lt_lem_18 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [aux_sym_10383] at h1

omit [Fintype ι] in
theorem aux_lem_824 (u u' : ι → ℕ) (s s' : aux_sym_87 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : AuxNs1472 p u s) (h' : AuxNs1472 p u' s') :
    AuxNs6119 p (u + u') (s + s') :=
  ⟨aux_lem_29437.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.aux_le_lem_3728 hu) (h'.aux_le_lem_3728 hu')⟩

omit [Fintype ι] in
theorem finsupp_lem_20 (β : aux_sym_384 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    AuxNs1472 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := aux_lt_lem_18 (p := p)
  intro l
  rw [finsupp_eq_lem_75, aux_eq_lem_12472]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def aux_sym_5268 (a s : aux_sym_87 dep) : Prop := (∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) a) ∧ aux_decl_372 p a ≤ aux_decl_372 p s

variable (p) in
def auxDef_9519 (a s : aux_sym_87 dep) : Prop := (∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) a) ∧ aux_decl_372 p a < aux_decl_372 p s

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_31566 : AuxStruct45 (aux_sym_5268 p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [aux_eq_lem_3350, aux_eq_lem_3350, h.1, h'.1], by
    rw [aux_eq_lem_7500, aux_eq_lem_7500]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_12879 (a b s s' : aux_sym_87 dep) (h : auxDef_9519 p a s) (h' : aux_sym_5268 p b s') : auxDef_9519 p (a + b) (s + s') :=
  ⟨fun l => by rw [aux_eq_lem_3350, aux_eq_lem_3350, h.1, h'.1], by
    rw [aux_eq_lem_7500, aux_eq_lem_7500]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem AuxNs6119.aux_sym_9902 {β : aux_sym_384 dep} {s : aux_sym_87 dep} (h : AuxNs6119 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    auxDef_9519 p (Finsupp.single β 1) s := by
  have hp := aux_lt_lem_18 (p := p)
  have aux_sym_8921 : ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) (Finsupp.single β 1) := fun l => by
    have := finsupp_lem_20 (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : aux_sym_10383 p (aux_sym_5845 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [aux_sym_8921, finsupp_eq_lem_75, aux_eq_lem_12472, ite_eq_left rfl, Nat.cast_one, one_mul]
  have h_step_18955 : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := aux_le_lem_4357 (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra aux_sym_8036
      rw [aux_sym_8921, finsupp_eq_lem_75, aux_eq_lem_12472, ite_eq_right (Ne.symm aux_sym_8036), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ aux_lt_lem_633] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (h_step_18955 γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (h_step_18955 γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, finsupp_eq_lem_75, aux_eq_lem_12472, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨aux_sym_8921, ?_⟩
  have e : aux_decl_372 p (Finsupp.single β 1) = β.1.2 * aux_sym_10383 p (aux_sym_5845 {β.1.1}) s := by
    rw [hβ, aux_decl_372, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : aux_sym_384 dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (aux_sym_5845 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [aux_eq_lem_12472, ite_eq_left (h_step_18955 γ hγ).1]
    ring
  rw [e, aux_sym_10383, aux_decl_372, aux_lem_11979, aux_lem_11979, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (h_step_18955 γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem AuxNs1472.aux_le_lem_93 {l : ι} {n : ℕ} {s : aux_sym_87 dep} (h : AuxNs1472 p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := aux_lt_lem_18 (p := p)
  have h1 : (p : ℝ) ≤ aux_sym_10383 p (aux_sym_5845 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [aux_sym_10383, aux_lem_11979] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, aux_eq_lem_12472]
  gcongr
  split_ifs <;> norm_num

theorem finset_sum_le_lem_119 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
