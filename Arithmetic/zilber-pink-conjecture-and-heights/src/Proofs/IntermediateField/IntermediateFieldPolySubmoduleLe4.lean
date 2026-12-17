import Mathlib
import Proofs.IntermediateField.IntermediateFieldPolyMatrixDefs2
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Polynomial
section
variable {p : ℕ} (e : Loc p)

theorem le_of_complex_lem_40 (x y : ℂ) : e.v.ν (x - y) ≤ max (e.v.ν x) (e.v.ν y) := by
  have h := e.v.aux_sym_2268 x (-y)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

theorem eq_of_complex_lem_375 {x y : ℂ} (h : e.v.ν y < e.v.ν x) : e.v.ν (x + y) = e.v.ν x := by
  apply le_antisymm
  · exact (e.v.aux_sym_2268 x y).trans (max_le le_rfl h.le)
  · have h2 : e.v.ν x ≤ max (e.v.ν (x + y)) (e.v.ν y) := by
      have := le_of_complex_lem_40 e (x + y) y
      rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem eq_of_complex_lem_953 {x y : ℂ} (h : e.v.ν x ≠ e.v.ν y) :
    e.v.ν (x + y) = max (e.v.ν x) (e.v.ν y) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [add_comm, eq_of_complex_lem_375 e h1, max_eq_right h1.le]
  · rw [eq_of_complex_lem_375 e h1, max_eq_left h1.le]

theorem finset_sum_le_of_complex_lem {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) ≤ B) → e.v.ν (∑ i ∈ s, t i) ≤ B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (e.v.aux_sym_2268 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem complex_le_lem_17 (n : ℕ) : e.v.ν (n : ℂ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (e.v.aux_sym_2268 _ _).trans (max_le ih (by simp))

theorem complex_le_lem_40 (n : ℤ) : e.v.ν (n : ℂ) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast complex_le_lem_17 e m
  · push_cast; rw [AbsoluteValue.map_neg]; exact complex_le_lem_17 e m

theorem complex_eq_lem_601 : e.v.ν (p : ℂ) = (p : ℝ)⁻¹ := e.v.hp.2

theorem complex_lt_lem_13 : 0 < e.v.ν (p : ℂ) := by
  rw [complex_eq_lem_601 e]; exact inv_pos.2 (by exact_mod_cast e.v.hp.1.pos)

theorem complex_lt_lem_3 : e.v.ν (p : ℂ) < 1 := by
  rw [complex_eq_lem_601 e]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)

theorem complex_eq_of_coprime_lem (n : ℕ) (h : n.Coprime p) : e.v.ν (n : ℂ) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((u : ℂ) * n + (w : ℂ) * p) = 1 := by exact_mod_cast huw
  apply le_antisymm (complex_le_lem_17 e n)
  have h2 := e.v.aux_sym_2268 ((u : ℂ) * n) ((w : ℂ) * p)
  rw [h1, AbsoluteValue.map_one, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at h2
  have h3 : e.v.ν (w : ℂ) * e.v.ν (p : ℂ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (e.v.ν.nonneg _) (complex_le_lem_40 e w)) (complex_lt_lem_3 e)
  rcases le_max_iff.1 h2 with h4 | h4
  · exact le_trans h4 (mul_le_of_le_one_left (e.v.ν.nonneg _) (complex_le_lem_40 e u))
  · exact absurd h4 (not_le.2 h3)

theorem complex_iff_lem_50 (a : e.K) : a ∈ e.W ↔ e.v.ν (a : ℂ) ≤ 1 := by
  unfold Loc.W; rw [ValuationSubring.mem_comap]; exact e.aux_sym_3482 _

theorem complex_eq_lem_23 (b : e.W) (hb : IsUnit b) : e.v.ν ((b : e.K) : ℂ) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h0 : ((b : e.K) : ℂ) * ((c : e.K) : ℂ) = 1 := by
    have := congrArg (fun x : e.W => ((x : e.K) : ℂ)) hc
    simpa using this
  have h1 : e.v.ν ((b : e.K) : ℂ) * e.v.ν ((c : e.K) : ℂ) = 1 := by
    rw [← AbsoluteValue.map_mul, h0, AbsoluteValue.map_one]
  have hb1 := (complex_iff_lem_50 e b).1 b.2
  have hc1 := (complex_iff_lem_50 e c).1 c.2
  have aux_sym_989 := e.v.ν.nonneg ((b : e.K) : ℂ)
  have hc0 := e.v.ν.nonneg ((c : e.K) : ℂ)
  apply le_antisymm hb1
  nlinarith

theorem aux_eq_lem_4724 : ((p : e.W) : e.K) = (p : e.K) := by simp

theorem complex_eq_lem_122 (hW : auxDef_6781) (a : e.W) (ha : a ≠ 0) :
    ∃ n : ℕ, e.v.ν ((a : e.K) : ℂ) = e.v.ν (p : ℂ) ^ n := by
  classical
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have h_step_43901 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext; rw [aux_eq_lem_4724 e]; exact e.hϖ
  rw [h_step_43901] at hmax
  have hmem : ∀ n : ℕ, ∀ x : e.W, x ∈ ((Ideal.span {(p : e.W)}) ^ n • ⊤ : Submodule e.W e.W) ↔
      ∃ b : e.W, b * (p : e.W) ^ n = x := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hex : ∃ n : ℕ, ¬ ∃ b : e.W, b * (p : e.W) ^ n = a := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    apply ha
    apply hc.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, hmem]
    exact aux_sym_8036 n
  have aux_sym_5024 : ∃ m, (∃ b : e.W, b * (p : e.W) ^ m = a) ∧ ¬ ∃ b : e.W, b * (p : e.W) ^ (m + 1) = a := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨n, hn⟩ := hex
    have aux_sym_3246 : ∀ n : ℕ, ∃ b : e.W, b * (p : e.W) ^ n = a := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih => exact aux_sym_8036 n ih
    exact hn (aux_sym_3246 n)
  obtain ⟨m, ⟨b, hb⟩, hnot⟩ := aux_sym_5024
  have hbu : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, hmax, Ideal.mem_span_singleton']
    rintro ⟨c, hc'⟩
    apply hnot
    refine ⟨c, ?_⟩
    rw [← hb, ← hc', mul_assoc, ← pow_succ']
  subst hb
  refine ⟨m, ?_⟩
  have := complex_eq_lem_23 e b hbu
  push_cast
  rw [AbsoluteValue.map_mul, this, one_mul, AbsoluteValue.map_pow]

theorem complex_eq_lem_324 (hW : auxDef_6781) (a : e.K) (ha : a ≠ 0) :
    ∃ k : ℤ, e.v.ν (a : ℂ) = e.v.ν (p : ℂ) ^ k := by
  rcases e.W.mem_or_inv_mem a with h | h
  · have h0 : (⟨a, h⟩ : e.W) ≠ 0 := fun h0 => ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := complex_eq_lem_122 e hW ⟨a, h⟩ h0
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h0 : (⟨a⁻¹, h⟩ : e.W) ≠ 0 := fun h0 => inv_ne_zero ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := complex_eq_lem_122 e hW ⟨a⁻¹, h⟩ h0
    refine ⟨-(n : ℤ), ?_⟩
    have h1 : e.v.ν ((a⁻¹ : e.K) : ℂ) = (e.v.ν (a : ℂ))⁻¹ := by
      rw [Subfield.coe_inv, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← hn]
    change _ = (e.v.ν ((a⁻¹ : e.K) : ℂ))⁻¹
    rw [h1, inv_inv]

theorem lt_of_complex_lem_2 (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ)) :
    0 < e.v.ν w ∧ e.v.ν w < 1 := by
  have hp1 := complex_lt_lem_3 e
  have hp0 := complex_lt_lem_13 e
  refine ⟨?_, ?_⟩
  · rcases (e.v.ν.nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hε.ne'] at hw; linarith
  · by_contra h
    push Not at h
    have : 1 ≤ e.v.ν w ^ ε := one_le_pow₀ h
    linarith

theorem eq_of_complex_lem_1011 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    (a b : ℂ) (ha : a ∈ e.K) (hb : b ∈ e.K) (ha0 : a ≠ 0) (aux_sym_989 : b ≠ 0) (i j : ℕ) (hi : i < ε)
    (hj : j < ε) (h : e.v.ν (a * w ^ i) = e.v.ν (b * w ^ j)) : i = j := by
  obtain ⟨k, hk⟩ := complex_eq_lem_324 e hW ⟨a, ha⟩ (fun h0 => ha0 (by simpa using congrArg Subtype.val h0))
  obtain ⟨l, hl⟩ := complex_eq_lem_324 e hW ⟨b, hb⟩ (fun h0 => aux_sym_989 (by simpa using congrArg Subtype.val h0))
  obtain ⟨h0, h1⟩ := lt_of_complex_lem_2 e ε hε w hw
  change e.v.ν a = _ at hk
  change e.v.ν b = _ at hl
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    hk, hl, ← hw] at h
  have key : ∀ (m : ℤ) (n : ℕ), (e.v.ν w ^ ε) ^ m * e.v.ν w ^ n = e.v.ν w ^ ((ε : ℤ) * m + n) := by
    intro m n
    rw [zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [key, key] at h
  have h2 := zpow_right_injective₀ h0 h1.ne h
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hj' : (j : ℤ) < ε := by exact_mod_cast hj
  have aux_sym_8999 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have aux_sym_8910 : k = l := by
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exfalso
      have : (ε : ℤ) * k ≤ ε * l - ε := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (ε : ℤ) * l ≤ ε * k - ε := by nlinarith
      linarith
  subst aux_sym_8910
  have : (i : ℤ) = j := by linarith
  exact_mod_cast this

theorem finset_sum_ne_zero_of_complex_lem {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → e.v.ν (t i) ≠ e.v.ν (t j)) →
      (∀ j ∈ s, e.v.ν (t j) ≤ e.v.ν (∑ i ∈ s, t i)) ∧
        ((∑ i ∈ s, t i) = 0 ∨ ∃ j ∈ s, e.v.ν (∑ i ∈ s, t i) = e.v.ν (t j)) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hd
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    by_cases aux_sym_7163 : t a = 0
    · rw [aux_sym_7163, zero_add]
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [aux_sym_7163, AbsoluteValue.map_zero]; exact e.v.ν.nonneg _
        · exact ih'.1 j hj
      · rcases ih'.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · by_cases hS : (∑ i ∈ s, t i) = 0
      · rw [hS, add_zero]
        refine ⟨?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := ih'.1 j hj
          rw [hS, AbsoluteValue.map_zero] at this
          exact this.trans (e.v.ν.nonneg _)
      · obtain ⟨j, hj, h_step_47315⟩ := ih'.2.resolve_left hS
        have hj0 : t j ≠ 0 := by
          intro h0
          apply hS
          have : e.v.ν (∑ i ∈ s, t i) = 0 := by rw [h_step_47315, h0, AbsoluteValue.map_zero]
          exact e.v.ν.eq_zero.1 this
        have h_step_6138 : a ≠ j := fun h => ha (h ▸ hj)
        have aux_sym_8036 : e.v.ν (t a) ≠ e.v.ν (∑ i ∈ s, t i) := by
          rw [h_step_47315]
          exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) h_step_6138 aux_sym_7163 hj0
        have hmax := eq_of_complex_lem_953 e aux_sym_8036
        refine ⟨?_, Or.inr ?_⟩
        · intro i hi
          rw [hmax]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_max_left _ _
          · exact (ih'.1 i hi).trans (le_max_right _ _)
        · rcases le_total (e.v.ν (t a)) (e.v.ν (∑ i ∈ s, t i)) with h | h
          · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [hmax, max_eq_right h, h_step_47315]⟩
          · exact ⟨a, Finset.mem_insert_self a s, by rw [hmax, max_eq_left h]⟩

theorem sum_eq_zero_of_complex_finset_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (hfl : ∀ i ∈ s, f i < ε) (hc : ∀ i ∈ s, c i ∈ e.K) :
    (∀ j ∈ s, e.v.ν (c j * w ^ f j) ≤ e.v.ν (∑ i ∈ s, c i * w ^ f i)) ∧
      ((∑ i ∈ s, c i * w ^ f i) = 0 ∨
        ∃ j ∈ s, e.v.ν (∑ i ∈ s, c i * w ^ f i) = e.v.ν (c j * w ^ f j)) := by
  apply finset_sum_ne_zero_of_complex_lem e (fun i => c i * w ^ f i) s
  intro i hi j hj hij hti aux_sym_3332 heq
  have hci : c i ≠ 0 := fun h0 => hti (by simp [h0])
  have hcj : c j ≠ 0 := fun h0 => aux_sym_3332 (by simp [h0])
  exact hij (hf i hi j hj (eq_of_complex_lem_1011 e hW ε hε w hw (c i) (c j) (hc i hi) (hc j hj) hci hcj (f i) (f j)
    (hfl i hi) (hfl j hj) heq))

theorem eq_of_alg_hom_complex_lem_14 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (A : Type) [Field A] [Algebra A ℂ]
    (hA : ∀ a : A, algebraMap A ℂ a ∈ e.K) (w : ℂ) (hw : w ^ ε = p) :
    minpoly A w = X ^ ε - C (p : A) := by
  have h_step_25197 : e.v.ν w ^ ε = e.v.ν (p : ℂ) := by rw [← AbsoluteValue.map_pow, hw]
  have aux_sym_398 : aeval w (X ^ ε - C (p : A)) = 0 := by simp [hw]
  have hmo : (X ^ ε - C (p : A)).Monic := monic_X_pow_sub_C _ hε.ne'
  have hint : IsIntegral A w := ⟨_, hmo, by rw [← aeval_def]; exact aux_sym_398⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmo (minpoly.dvd A w aux_sym_398) ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  have h0 : aeval w (minpoly A w) = 0 := minpoly.aeval A w
  rw [aeval_eq_sum_range] at h0
  simp_rw [Algebra.smul_def] at h0
  have h3 := (sum_eq_zero_of_complex_finset_lem e hW ε hε w h_step_25197 (Finset.range ((minpoly A w).natDegree + 1)) id
    (fun i => algebraMap A ℂ ((minpoly A w).coeff i)) (fun i _ j _ h => h)
    (fun i hi => by rw [Finset.mem_range] at hi; show i < ε; omega) (fun i _ => hA _)).1
    (minpoly A w).natDegree (by simp)
  simp only [id_eq] at h3
  rw [h0] at h3
  have hc : (minpoly A w).coeff (minpoly A w).natDegree = 1 := minpoly.monic hint
  rw [hc, map_one, one_mul, AbsoluteValue.map_zero, AbsoluteValue.map_pow] at h3
  exact absurd h3 (not_le.2 (pow_pos (lt_of_complex_lem_2 e ε hε w h_step_25197).1 _))

theorem mem_of_complex_lem_57 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) {ζ : ℂ} (hζ : ζ ^ ε = 1) : ζ ∈ e.K := by
  rw [e.hK.2]
  intro δ hδ
  refine ⟨ζ, Subfield.subset_closure ⟨ε, ?_, hζ⟩, by simpa using hδ⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp))

end

theorem lt_of_complex_lem_5 (ε : ℕ) (hε : 0 < ε) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ε) {v0 c : ℂ}
    (aux_sym_10642 : v0 ^ ε = c) (hp0 : c ≠ 0) (y : ℂ) (hy : y ^ ε = c) : ∃ i < ε, y = ζ ^ i * v0 := by
  have aux_sym_6589 : v0 ≠ 0 := by rintro rfl; rw [zero_pow hε.ne'] at aux_sym_10642; exact hp0 aux_sym_10642.symm
  have : NeZero ε := ⟨hε.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / v0) (by rw [div_pow, hy, aux_sym_10642, div_self hp0])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ aux_sym_6589]⟩


section
variable {p : ℕ} (e : Loc p)

theorem mem_of_intermediate_field_ring_hom_lem_3 (hG : AuxNs6879) (F' : IntermediateField e.K ℂ) [Algebra.IsAlgebraic e.K F'] (x : ℂ)
    (hx : IsAlgebraic F' x) (h : ∀ τ : ℂ ≃+* ℂ, e.AuxNs199 τ → (∀ a ∈ F', τ a = a) → τ x = x) : x ∈ F' := by
  classical
  by_contra hn
  have hi : IsIntegral F' x := hx.isIntegral
  have hsep : (minpoly F' x).Separable := (minpoly.irreducible hi).separable
  have aux_sym_8921 : (minpoly F' x).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hn
    rw [← ha]
    exact a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard : Fintype.card ((minpoly F' x).rootSet ℂ) = (minpoly F' x).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hx' : x ∈ (minpoly F' x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F' x⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F' x).rootSet ℂ) (by omega) ⟨x, hx'⟩
  have hy' := y.2
  rw [mem_rootSet] at hy'
  obtain ⟨τ, hτ, h_step_15022, h_step_2274⟩ := hG p e F' x y.1 inferInstance hx hy'.2
  apply hy
  apply Subtype.ext
  show y.1 = x
  rw [← h_step_2274]
  exact h τ hτ h_step_15022

theorem mem_of_ring_hom_complex_lem (hG : AuxNs6879) (x : ℂ) (hx : IsAlgebraic e.K x)
    (h : ∀ τ : ℂ ≃+* ℂ, e.AuxNs199 τ → (∀ a : e.K, τ a = a) → τ x = x) : x ∈ e.K := by
  have := mem_of_intermediate_field_ring_hom_lem_3 e hG ⊥ x (hx.tower_top (L := (⊥ : IntermediateField e.K ℂ)))
    (fun τ hτ hF => h τ hτ (fun a => hF _ (IntermediateField.algebraMap_mem _ a)))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  rw [← ha]
  exact a.2

theorem intermediate_field_alg_hom_mem_lem_2 (a : (⊥ : IntermediateField e.K ℂ)) :
    algebraMap (⊥ : IntermediateField e.K ℂ) ℂ a ∈ e.K := by
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
  show (a : ℂ) ∈ e.K
  rw [← hb]
  exact b.2

theorem ring_hom_complex_eq_lem_34 (hW : auxDef_6781) (hG : AuxNs6879) (ε : ℕ) (hε : 0 < ε) (x y : ℂ) (hx : x ^ ε = p)
    (hy : y ^ ε = p) : ∃ τ : ℂ ≃+* ℂ, e.AuxNs199 τ ∧ (∀ a : e.K, τ a = a) ∧ τ x = y := by
  have hm := eq_of_alg_hom_complex_lem_14 e hW ε hε (⊥ : IntermediateField e.K ℂ) (intermediate_field_alg_hom_mem_lem_2 e) x hx
  have hxi : IsAlgebraic (⊥ : IntermediateField e.K ℂ) x := by
    refine ⟨X ^ ε - C (p : (⊥ : IntermediateField e.K ℂ)), (monic_X_pow_sub_C _ hε.ne').ne_zero, ?_⟩
    simp [hx]
  obtain ⟨τ, hτ, h_step_15022, h_step_2274⟩ := hG p e ⊥ x y inferInstance hxi (by rw [hm]; simp [hy])
  exact ⟨τ, hτ, fun a => h_step_15022 _ (IntermediateField.algebraMap_mem _ a), h_step_2274⟩

theorem of_complex_lem_339 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) : IsIntegral e.K v0 := by
  refine ⟨X ^ ε - C (p : e.K), monic_X_pow_sub_C _ hε.ne', ?_⟩
  rw [← aeval_def]
  simp [aux_sym_10642]

theorem intermediate_field_eq_of_complex_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) :
    (IntermediateField.adjoin.powerBasis (of_complex_lem_339 e ε hε v0 aux_sym_10642)).dim = ε := by
  show (minpoly e.K v0).natDegree = ε
  rw [eq_of_alg_hom_complex_lem_14 e hW ε hε e.K (fun a => a.2) v0 aux_sym_10642, natDegree_X_pow_sub_C]

theorem intermediate_field_complex_eq_lem {v0 : ℂ} (hx : IsIntegral e.K v0) (y : IntermediateField.adjoin e.K {v0}) :
    (y : ℂ) = ∑ i : Fin (IntermediateField.adjoin.powerBasis hx).dim,
      (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ) := by
  conv_lhs => rw [← (IntermediateField.adjoin.powerBasis hx).basis.sum_repr y]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen, Algebra.smul_def]
  rfl

theorem intermediate_field_mem_of_complex_lem (v0 b : ℂ) (hb : b ∈ e.K) : b ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.algebraMap_mem _ (⟨b, hb⟩ : e.K)

theorem intermediate_field_mem_of_complex_lem_2 (v0 : ℂ) : v0 ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.mem_adjoin_simple_self (F := e.K) (α := v0)

theorem intermediate_field_complex_eq_zero_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_step_15461 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : IntermediateField.adjoin e.K {v0}) :
    (∀ i, e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))
        ≤ e.v.ν (y : ℂ)) ∧
      ((y : ℂ) = 0 ∨ ∃ i, e.v.ν (y : ℂ) =
        e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))) := by
  classical
  have h := sum_eq_zero_of_complex_finset_lem e hW ε hε v0 h_step_15461 Finset.univ
    (fun i : Fin (IntermediateField.adjoin.powerBasis hx).dim => (i : ℕ))
    (fun i => (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ))
    (fun i _ j _ h => Fin.ext h) (fun i _ => by rw [← hdim]; exact i.2)
    (fun i _ => ((IntermediateField.adjoin.powerBasis hx).basis.repr y i).2)
  rw [intermediate_field_complex_eq_lem e hx y]
  refine ⟨fun i => h.1 i (Finset.mem_univ i), ?_⟩
  rcases h.2 with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj⟩

theorem eq_of_intermediate_field_complex_lem_3 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_step_15461 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hy0 : y ≠ 0) :
    ∃ k : ℤ, e.v.ν y = e.v.ν v0 ^ k := by
  obtain ⟨-, h2⟩ := intermediate_field_complex_eq_zero_lem e hW ε hε v0 h_step_15461 hx hdim ⟨y, hy⟩
  rcases h2 with h0 | ⟨i, hi⟩
  · exact absurd h0 hy0
  · have hc0 : ((IntermediateField.adjoin.powerBasis hx).basis.repr ⟨y, hy⟩ i : e.K) ≠ 0 := by
      intro h0
      apply hy0
      have : e.v.ν y = 0 := by
        change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = 0
        rw [hi, h0]
        simp
      exact e.v.ν.eq_zero.1 this
    obtain ⟨k, hk⟩ := complex_eq_lem_324 e hW _ hc0
    refine ⟨(ε : ℤ) * k + ((i : ℕ) : ℤ), ?_⟩
    have h0 := (lt_of_complex_lem_2 e ε hε v0 h_step_15461).1
    change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = _
    rw [hi, AbsoluteValue.map_mul, AbsoluteValue.map_pow, hk, ← h_step_15461, zpow_add₀ h0.ne', zpow_mul,
      zpow_natCast, zpow_natCast]

theorem le_of_intermediate_field_complex_lem_8 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_step_15461 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 := by
  by_cases hy0 : y = 0
  · rw [hy0, AbsoluteValue.map_zero]
    exact e.v.ν.nonneg _
  obtain ⟨k, hk⟩ := eq_of_intermediate_field_complex_lem_3 e hW ε hε v0 h_step_15461 hx hdim y hy hy0
  obtain ⟨h0, h_step_48525⟩ := lt_of_complex_lem_2 e ε hε v0 h_step_15461
  rw [hk] at h1 ⊢
  have aux_sym_6640 : 1 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) ≤ e.v.ν v0 ^ k := one_le_zpow_of_nonpos₀ h0 h_step_48525.le (by omega)
    linarith
  calc e.v.ν v0 ^ k ≤ e.v.ν v0 ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 h_step_48525.le aux_sym_6640
    _ = e.v.ν v0 := zpow_one _

theorem lt_of_ring_hom_complex_lem_2 (hW : auxDef_6781) (τ : ℂ ≃+* ℂ) (hτ : e.AuxNs199 τ) (h_step_48269 : ∀ a : e.K, τ a = a) (y : ℂ)
    (hy : e.v.ν y ≤ 1) : e.v.ν (τ y - y) < 1 := by
  obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨y, (e.aux_sym_3482 y).2 hy⟩
  have h1 : e.v.ν (y - ((a : e.K) : ℂ)) < 1 := ha
  have h2 : τ y - y = τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)) := by
    rw [map_sub, h_step_48269]
    ring
  rw [h2]
  calc e.v.ν (τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)))
      ≤ max (e.v.ν (τ (y - ((a : e.K) : ℂ)))) (e.v.ν (y - ((a : e.K) : ℂ))) := le_of_complex_lem_40 e _ _
    _ < 1 := by rw [hτ]; simpa using h1

theorem intermediate_field_mem_of_ring_hom_complex_lem (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p)
    (hx : IsIntegral e.K v0) (g : ℂ →+* ℂ) (hg : ∀ a : e.K, g a ∈ e.K) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) : g y ∈ IntermediateField.adjoin e.K {v0} := by
  have hζ := Complex.isPrimitiveRoot_exp ε hε.ne'
  have h_step_13826 : (g v0) ^ ε = p := by rw [← map_pow, aux_sym_10642, map_natCast]
  obtain ⟨i, -, hi⟩ := lt_of_complex_lem_5 ε hε hζ aux_sym_10642 (by exact_mod_cast e.v.hp.1.ne_zero) (g v0) h_step_13826
  have h_step_43403 := mem_of_complex_lem_57 e ε hε hεp hζ.pow_eq_one
  have hy' := intermediate_field_complex_eq_lem e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_pow, hi]
  exact mul_mem (intermediate_field_mem_of_complex_lem e v0 _ (hg _))
    (pow_mem (mul_mem (pow_mem (intermediate_field_mem_of_complex_lem e v0 _ h_step_43403) _) (intermediate_field_mem_of_complex_lem_2 e v0)) _)

theorem eq_of_intermediate_field_ring_hom_lem_6 {v0 : ℂ} (hx : IsIntegral e.K v0) (g1 g2 : ℂ →+* ℂ) (h1 : ∀ a : e.K, g1 a = a)
    (h2 : ∀ a : e.K, g2 a = a) (aux_sym_6589 : g1 v0 = g2 v0) (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) :
    g1 y = g2 y := by
  have hy' := intermediate_field_complex_eq_lem e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2, aux_sym_6589]

theorem mem_of_intermediate_field_ring_hom_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (h_step_15461 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ)) (hx : IsIntegral e.K v0)
    (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ ε)
    (τ : ℂ →+* ℂ) (h_step_48269 : ∀ a : e.K, τ a = a) (h_step_28715 : τ v0 = ζ * v0) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h_step_41015 : τ y = y) : y ∈ e.K := by
  classical
  have hy' := intermediate_field_complex_eq_lem e hx ⟨y, hy⟩
  change y = _ at hy'
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  set c : Fin pb.dim → e.K := fun i => pb.basis.repr ⟨y, hy⟩ i with hc
  have h_step_43403 := mem_of_complex_lem_57 e ε hε hεp hζ.pow_eq_one
  have h_step_49535 : τ y = ∑ i : Fin pb.dim, (c i : ℂ) * ζ ^ (i : ℕ) * v0 ^ (i : ℕ) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, h_step_48269, h_step_28715, mul_pow]
    ring
  have hdiff : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = 0 := by
    have e1 : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = τ y - y := by
      rw [h_step_49535]
      conv_rhs => rw [hy']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, h_step_41015, sub_self]
  have aux_sym_10642 : v0 ≠ 0 := by
    intro h0
    have := (lt_of_complex_lem_2 e ε hε v0 h_step_15461).1
    rw [h0, AbsoluteValue.map_zero] at this
    exact lt_irrefl _ this
  have h_step_12338 : ∀ j : Fin pb.dim, (j : ℕ) ≠ 0 → (c j : ℂ) = 0 := by
    intro j hj
    have hm := (sum_eq_zero_of_complex_finset_lem e hW ε hε v0 h_step_15461 Finset.univ (fun i : Fin pb.dim => (i : ℕ))
      (fun i => (c i : ℂ) * (ζ ^ (i : ℕ) - 1)) (fun i _ j _ h => Fin.ext h)
      (fun i _ => by rw [← hdim]; exact i.2)
      (fun i _ => mul_mem (c i).2 (sub_mem (pow_mem h_step_43403 _) (one_mem _)))).1 j (Finset.mem_univ _)
    beta_reduce at hm
    rw [hdiff, AbsoluteValue.map_zero] at hm
    have h0 : (c j : ℂ) * (ζ ^ (j : ℕ) - 1) * v0 ^ (j : ℕ) = 0 :=
      e.v.ν.eq_zero.1 (le_antisymm hm (e.v.ν.nonneg _))
    have hz : ζ ^ (j : ℕ) - 1 ≠ 0 :=
      sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hj (by rw [← hdim]; exact j.2))
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hz
    · exact absurd h (pow_ne_zero _ aux_sym_10642)
  have h0d : 0 < pb.dim := by rw [hdim]; exact hε
  rw [hy', Finset.sum_eq_single ⟨0, h0d⟩]
  · simp only [pow_zero, mul_one]
    exact (c _).2
  · intro j _ hj
    rw [h_step_12338 j (fun h => hj (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {p : ℕ} (e : Loc p)

theorem complex_eq_lem_215 (ε : ℕ) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) : e.v.ν v0 ^ ε = e.v.ν (p : ℂ) := by
  rw [← AbsoluteValue.map_pow, aux_sym_10642]

include e in
theorem ne_zero_of_complex_lem_7 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) : v0 ≠ 0 := by
  rintro rfl
  rw [zero_pow hε.ne'] at aux_sym_10642
  exact (by exact_mod_cast e.v.hp.1.ne_zero : (p : ℂ) ≠ 0) aux_sym_10642.symm

theorem le_of_intermediate_field_complex_lem_4 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 :=
  le_of_intermediate_field_complex_lem_8 e hW ε hε v0 (complex_eq_lem_215 e ε v0 aux_sym_10642) (of_complex_lem_339 e ε hε v0 aux_sym_10642)
    (intermediate_field_eq_of_complex_lem e hW ε hε v0 aux_sym_10642) y hy h1

abbrev intermediateFieldSubfieldComplexDef_2 (v0 : ℂ) : Subfield ℂ := (IntermediateField.adjoin e.K {v0}).toSubfield

abbrev complexComapDef_2 (v0 : ℂ) : ValuationSubring (intermediateFieldSubfieldComplexDef_2 e v0) := e.w.V.comap (intermediateFieldSubfieldComplexDef_2 e v0).subtype

theorem complex_iff_lem_85 (v0 : ℂ) (x : intermediateFieldSubfieldComplexDef_2 e v0) : x ∈ complexComapDef_2 e v0 ↔ e.v.ν (x : ℂ) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact e.aux_sym_3482 _

theorem complex_iff_lem_76 (v0 : ℂ) (x z : complexComapDef_2 e v0) (hz : ((z : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≠ 0) :
    (∃ a : complexComapDef_2 e v0, a * z = x) ↔
      e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≤ e.v.ν ((z : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha := (complex_iff_lem_85 e v0 a).1 a.2
    show e.v.ν (((a : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) * ((z : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) ≤ _
    rw [AbsoluteValue.map_mul]
    exact mul_le_of_le_one_left (e.v.ν.nonneg _) ha
  · intro h
    have hz' : (z : intermediateFieldSubfieldComplexDef_2 e v0) ≠ 0 := fun h0 => hz (by rw [h0]; rfl)
    refine ⟨⟨(x : intermediateFieldSubfieldComplexDef_2 e v0) / z, ?_⟩, ?_⟩
    · rw [complex_iff_lem_85]
      show e.v.ν (((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) / ((z : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (e.v.ν.nonneg _)
    · apply Subtype.ext
      show (x : intermediateFieldSubfieldComplexDef_2 e v0) / z * z = x
      exact div_mul_cancel₀ _ hz'

theorem local_ring_complex_iff_lem (v0 : ℂ) (x : complexComapDef_2 e v0) :
    x ∈ IsLocalRing.maximalIdeal (complexComapDef_2 e v0) ↔ e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx1 := (complex_iff_lem_85 e v0 x).1 x.2
  constructor
  · intro h_step_13830
    rcases hx1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h_step_13830
      have hx0 : (x : intermediateFieldSubfieldComplexDef_2 e v0) ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hinv : (x : intermediateFieldSubfieldComplexDef_2 e v0)⁻¹ ∈ complexComapDef_2 e v0 := by
        rw [complex_iff_lem_85]
        show e.v.ν (((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ))⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) * ((y : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = 1 :=
      congrArg (fun t : complexComapDef_2 e v0 => ((t : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) hy
    have h3 := congrArg e.v.ν h2
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_one] at h3
    have hy1 := (complex_iff_lem_85 e v0 y).1 y.2
    have := mul_le_of_le_one_right (e.v.ν.nonneg ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) hy1
    linarith

theorem local_ring_complex_iff_lem_2 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p)
    (x : complexComapDef_2 e v0) :
    x ∈ IsLocalRing.maximalIdeal (complexComapDef_2 e v0) ↔ e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≤ e.v.ν v0 := by
  rw [local_ring_complex_iff_lem]
  constructor
  · intro h
    exact le_of_intermediate_field_complex_lem_4 e hW ε hε v0 aux_sym_10642 _ (x : intermediateFieldSubfieldComplexDef_2 e v0).2 h
  · intro h
    exact lt_of_le_of_lt h (lt_of_complex_lem_2 e ε hε v0 (complex_eq_lem_215 e ε v0 aux_sym_10642)).2

theorem ideal_local_ring_eq_of_complex_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p)
    (aux_sym_4387 : complexComapDef_2 e v0) (h_step_43541 : ((aux_sym_4387 : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = v0) :
    IsLocalRing.maximalIdeal (complexComapDef_2 e v0) = Ideal.span {aux_sym_4387} := by
  ext x
  rw [local_ring_complex_iff_lem_2 e hW ε hε v0 aux_sym_10642, Ideal.mem_span_singleton',
    complex_iff_lem_76 e v0 x aux_sym_4387 (by rw [h_step_43541]; exact ne_zero_of_complex_lem_7 e ε hε v0 aux_sym_10642), h_step_43541]

theorem submodule_ideal_iff_lem_4 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) (aux_sym_4387 : complexComapDef_2 e v0)
    (h_step_43541 : ((aux_sym_4387 : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = v0) (n : ℕ) (x : complexComapDef_2 e v0) :
    x ∈ (Ideal.span {aux_sym_4387} ^ n • ⊤ : Submodule (complexComapDef_2 e v0) (complexComapDef_2 e v0)) ↔
      e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≤ e.v.ν v0 ^ n := by
  have hc : (((aux_sym_4387 ^ n : complexComapDef_2 e v0) : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = v0 ^ n := by
    rw [show (((aux_sym_4387 ^ n : complexComapDef_2 e v0) : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = (((aux_sym_4387 : complexComapDef_2 e v0) : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ^ n from rfl, h_step_43541]
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
    complex_iff_lem_76 e v0 x (aux_sym_4387 ^ n) (by rw [hc]; exact pow_ne_zero _ (ne_zero_of_complex_lem_7 e ε hε v0 aux_sym_10642)), hc,
    AbsoluteValue.map_pow]

theorem of_complex_lem_515 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) :
    IsPrincipalIdealRing (complexComapDef_2 e v0) := by
  classical
  have h_step_15461 := complex_eq_lem_215 e ε v0 aux_sym_10642
  obtain ⟨h0, h1⟩ := lt_of_complex_lem_2 e ε hε v0 h_step_15461
  have aux_sym_1515 : ∀ x : complexComapDef_2 e v0, ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≠ 0 →
      ∃ n : ℕ, e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = e.v.ν v0 ^ n := by
    intro x hx0
    obtain ⟨k, hk⟩ := eq_of_intermediate_field_complex_lem_3 e hW ε hε v0 h_step_15461 (of_complex_lem_339 e ε hε v0 aux_sym_10642)
      (intermediate_field_eq_of_complex_lem e hW ε hε v0 aux_sym_10642) _ (x : intermediateFieldSubfieldComplexDef_2 e v0).2 hx0
    have aux_sym_6142 : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hx1 := (complex_iff_lem_85 e v0 x).1 x.2
      rw [hk] at hx1
      have := one_lt_zpow_of_neg₀ h0 h1 hlt
      linarith
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg aux_sym_6142]⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ x ∈ I, ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≠ 0 ∧
        e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = e.v.ν v0 ^ n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      obtain ⟨n, hn⟩ := aux_sym_1515 x hx0
      exact ⟨n, x, hxI, hx0, hn⟩
    obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
    refine ⟨⟨x, ?_⟩⟩
    apply le_antisymm
    · intro y hyI
      show y ∈ Ideal.span {x}
      rw [Ideal.mem_span_singleton', complex_iff_lem_76 e v0 y x hx0, hxn]
      by_cases hy0 : ((y : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = 0
      · rw [hy0, AbsoluteValue.map_zero]
        exact pow_nonneg h0.le _
      · obtain ⟨m, hm⟩ := aux_sym_1515 y hy0
        rw [hm]
        exact pow_le_pow_of_le_one h0.le h1.le (Nat.find_min' hex ⟨y, hyI, hy0, hm⟩)
    · show Ideal.span {x} ≤ I
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  · push Not at hI
    refine ⟨⟨0, ?_⟩⟩
    show I = Ideal.span {0}
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    exact Subtype.ext (Subtype.ext (hI y hy))

theorem of_complex_lem_724 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) :
    IsNoetherianRing (complexComapDef_2 e v0) := by
  have := of_complex_lem_515 e hW ε hε v0 aux_sym_10642
  infer_instance

theorem local_ring_lem_18 (hW : auxDef_6781) : IsAdicComplete (IsLocalRing.maximalIdeal e.W) e.W := by
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have h_step_43901 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [aux_eq_lem_4724 e]
    exact e.hϖ
  rw [hmax, h_step_43901]
  exact hc

def ringHomComplexDef_45 (v0 : ℂ) : e.K →+* intermediateFieldSubfieldComplexDef_2 e v0 :=
  e.K.subtype.codRestrict (intermediateFieldSubfieldComplexDef_2 e v0) (fun a => intermediate_field_mem_of_complex_lem e v0 _ a.2)

def ringHomComplexDef_63 (v0 : ℂ) : e.W →+* complexComapDef_2 e v0 :=
  ((ringHomComplexDef_45 e v0).comp e.W.subtype).codRestrict (complexComapDef_2 e v0)
    (fun a => (complex_iff_lem_85 e v0 _).2 ((complex_iff_lem_50 e a).1 a.2))

theorem complex_eq_lem_118 (v0 : ℂ) (x : complexComapDef_2 e v0) (hx : IsUnit x) :
    e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = 1 := by
  have h1 := (complex_iff_lem_85 e v0 x).1 x.2
  have h2 : ¬ e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) < 1 := by
    rw [← local_ring_complex_iff_lem]
    exact IsLocalRing.notMem_maximalIdeal.2 hx
  linarith [not_lt.1 h2]

instance h_step_29441 (v0 : ℂ) : IsLocalHom (ringHomComplexDef_63 e v0) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : e.v.ν ((a : e.K) : ℂ) = 1 := complex_eq_lem_118 e v0 _ ha
  have ha0 : (a : e.K) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hinv : (a : e.K)⁻¹ ∈ e.W := by
    rw [complex_iff_lem_50]
    show e.v.ν (((a : e.K) : ℂ))⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one (a := a) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem local_ring_of_complex_lem_2 (hW : auxDef_6781) (v0 : ℂ) : IsAlgClosed (IsLocalRing.ResidueField (complexComapDef_2 e v0)) := by
  have := (hW.2 p e).2.2.2.2.2.1
  have hsurj : Function.Surjective (IsLocalRing.ResidueField.map (ringHomComplexDef_63 e v0)) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx1 := (complex_iff_lem_85 e v0 x).1 x.2
    obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ), (e.aux_sym_3482 _).2 hx1⟩
    refine ⟨IsLocalRing.residue e.W a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    apply Ideal.Quotient.eq.2
    rw [local_ring_complex_iff_lem]
    have h : e.v.ν (((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - ((a : e.K) : ℂ)) < 1 := ha
    have h' : e.v.ν ((((ringHomComplexDef_63 e v0 a - x : complexComapDef_2 e v0)) : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) =
        e.v.ν (((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - ((a : e.K) : ℂ)) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      show -(((a : e.K) : ℂ) - ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) = ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - ((a : e.K) : ℂ)
      ring
    rw [h']
    exact h
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨RingHom.injective _, hsurj⟩)

end

section
variable {p : ℕ} (e : Loc p)

theorem complex_le_lem_49 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (h_step_15461 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (c : ℂ) (hc : c ∈ e.K) (i : ℕ) (hi : i < ε) (k : ℤ)
    (h : e.v.ν c * e.v.ν v0 ^ i ≤ e.v.ν (p : ℂ) ^ k) : e.v.ν c ≤ e.v.ν (p : ℂ) ^ k := by
  by_cases hc0 : c = 0
  · rw [hc0, AbsoluteValue.map_zero]
    exact (zpow_pos (complex_lt_lem_13 e) _).le
  obtain ⟨j, hj⟩ := complex_eq_lem_324 e hW ⟨c, hc⟩ (fun h0 => hc0 (by simpa using congrArg Subtype.val h0))
  change e.v.ν c = _ at hj
  obtain ⟨h0, h1⟩ := lt_of_complex_lem_2 e ε hε v0 h_step_15461
  rw [hj] at h ⊢
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← h_step_15461, zpow_mul, zpow_natCast]
  rw [key j, key k, ← zpow_natCast (e.v.ν v0) i, ← zpow_add₀ h0.ne'] at h
  rw [key j, key k]
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have : (ε : ℤ) * (j + 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

abbrev intermediateFieldComplexDef_5 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p) :=
  IntermediateField.adjoin.powerBasis (of_complex_lem_339 e ε hε v0 aux_sym_10642)

theorem complex_le_of_intermediate_field_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p)
    (y : IntermediateField.adjoin e.K {v0}) (k : ℤ) (hy : e.v.ν (y : ℂ) ≤ e.v.ν (p : ℂ) ^ k)
    (i : Fin (intermediateFieldComplexDef_5 e ε hε v0 aux_sym_10642).dim) :
    e.v.ν (((intermediateFieldComplexDef_5 e ε hε v0 aux_sym_10642).basis.repr y i : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ k := by
  have h_step_15461 := complex_eq_lem_215 e ε v0 aux_sym_10642
  have hdim := intermediate_field_eq_of_complex_lem e hW ε hε v0 aux_sym_10642
  have h := (intermediate_field_complex_eq_zero_lem e hW ε hε v0 h_step_15461 (of_complex_lem_339 e ε hε v0 aux_sym_10642) hdim y).1 i
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h
  exact complex_le_lem_49 e hW ε hε v0 h_step_15461 _ (Subtype.prop _) i (lt_of_lt_of_eq i.2 hdim) k (h.trans hy)

theorem submodule_local_ring_iff_lem (hW : auxDef_6781) (n : ℕ) (a : e.W) :
    a ∈ (IsLocalRing.maximalIdeal e.W ^ n • ⊤ : Submodule e.W e.W) ↔
      e.v.ν ((a : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ n := by
  obtain ⟨⟨_, hϖ, hmax⟩, -⟩ := hW.2 p e
  have h_step_43901 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [aux_eq_lem_4724 e]
    exact e.hϖ
  rw [hmax, h_step_43901, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have h_step_48447 : (p : e.K) ≠ 0 := by exact_mod_cast e.v.hp.1.ne_zero
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (complex_iff_lem_50 e b).1 b.2
    have hc : (((b * (p : e.W) ^ n : e.W) : e.K) : ℂ) = ((b : e.K) : ℂ) * (p : ℂ) ^ n := by
      push_cast
      rfl
    rw [hc, AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (e.v.ν.nonneg _) _) hb
  · intro h
    refine ⟨⟨(a : e.K) / (p : e.K) ^ n, ?_⟩, ?_⟩
    · rw [complex_iff_lem_50]
      have hc : (((a : e.K) / (p : e.K) ^ n : e.K) : ℂ) = ((a : e.K) : ℂ) / (p : ℂ) ^ n := by
        push_cast
        rfl
      rw [hc, map_div₀, AbsoluteValue.map_pow]
      exact div_le_one_of_le₀ h (pow_nonneg (e.v.ν.nonneg _) _)
    · apply Subtype.ext
      show (a : e.K) / (p : e.K) ^ n * (((p : e.W) ^ n : e.W) : e.K) = a
      rw [show (((p : e.W) ^ n : e.W) : e.K) = (p : e.K) ^ n by push_cast; rfl]
      exact div_mul_cancel₀ _ (pow_ne_zero _ h_step_48447)

theorem local_ring_of_complex_lem (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p)
    (aux_sym_4387 : complexComapDef_2 e v0) (h_step_43541 : ((aux_sym_4387 : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = v0) :
    IsAdicComplete (IsLocalRing.maximalIdeal (complexComapDef_2 e v0)) (complexComapDef_2 e v0) := by
  classical
  have h_step_15461 := complex_eq_lem_215 e ε v0 aux_sym_10642
  obtain ⟨h0, h1⟩ := lt_of_complex_lem_2 e ε hε v0 h_step_15461
  have hmem := submodule_ideal_iff_lem_4 e ε hε v0 aux_sym_10642 aux_sym_4387 h_step_43541
  rw [ideal_local_ring_eq_of_complex_lem e hW ε hε v0 aux_sym_10642 aux_sym_4387 h_step_43541]
  have hH : IsHausdorff (Ideal.span {aux_sym_4387}) (complexComapDef_2 e v0) := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n : ℕ, e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) ≤ e.v.ν v0 ^ n := fun n =>
      (hmem n x).1 (SModEq.zero.1 (hx n))
    by_contra hx0
    have hpos : 0 < e.v.ν ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) := by
      rcases (e.v.ν.nonneg ((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        exact Subtype.ext (Subtype.ext (e.v.ν.eq_zero.1 h.symm))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
    exact absurd (hx' n) (not_le.2 hn)
  have h_step_50477 : IsPrecomplete (Ideal.span {aux_sym_4387}) (complexComapDef_2 e v0) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n : ℕ, m ≤ n →
        e.v.ν (((f m : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - ((f n : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) ≤ e.v.ν v0 ^ m :=
      fun m n hmn => (hmem m _).1 (SModEq.sub_mem.1 (hf hmn))
    have aux_sym_6094 : ∀ m : ℕ, e.v.ν v0 ^ (ε * m) = e.v.ν (p : ℂ) ^ (m : ℤ) := by
      intro m
      rw [pow_mul, h_step_15461, zpow_natCast]
    let pb := intermediateFieldComplexDef_5 e ε hε v0 aux_sym_10642
    let y : complexComapDef_2 e v0 → IntermediateField.adjoin e.K {v0} :=
      fun x => ⟨((x : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ), (x : intermediateFieldSubfieldComplexDef_2 e v0).2⟩
    have aux_sym_6200 : ∀ (x : complexComapDef_2 e v0) (i : Fin pb.dim), (pb.basis.repr (y x) i : e.K) ∈ e.W := by
      intro x i
      rw [complex_iff_lem_50]
      have := complex_le_of_intermediate_field_lem e hW ε hε v0 aux_sym_10642 (y x) 0
        (by rw [zpow_zero]; exact (complex_iff_lem_85 e v0 x).1 x.2) i
      rwa [zpow_zero] at this
    let g : Fin pb.dim → ℕ → e.W := fun i k => ⟨pb.basis.repr (y (f (ε * k))) i, aux_sym_6200 _ i⟩
    have h_step_38345 : ∀ (i : Fin pb.dim) {m n : ℕ}, m ≤ n →
        g i m ≡ g i n [SMOD (IsLocalRing.maximalIdeal e.W ^ m • ⊤ : Submodule e.W e.W)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, submodule_local_ring_iff_lem e hW]
      have hsub : (((g i m - g i n : e.W) : e.K) : ℂ) =
          ((pb.basis.repr (y (f (ε * m)) - y (f (ε * n))) i : e.K) : ℂ) := by
        rw [map_sub, Finsupp.sub_apply]
        rfl
      rw [hsub]
      have hb := complex_le_of_intermediate_field_lem e hW ε hε v0 aux_sym_10642 (y (f (ε * m)) - y (f (ε * n))) m ?_ i
      · rwa [zpow_natCast] at hb
      · rw [← aux_sym_6094]
        exact hf' _ _ (Nat.mul_le_mul_left ε hmn)
    choose L hL using fun i => (local_ring_lem_18 e hW).toIsPrecomplete.prec' (g i) (fun {m n} hmn => h_step_38345 i hmn)
    have hL' : ∀ i n, e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) ≤ e.v.ν (p : ℂ) ^ n := by
      intro i n
      exact (submodule_local_ring_iff_lem e hW n _).1 (SModEq.sub_mem.1 (hL i n))
    set aux_sym_9593 : ℂ := ∑ i : Fin pb.dim, ((L i : e.K) : ℂ) * v0 ^ (i : ℕ) with hLc
    have h_step_48901 : aux_sym_9593 ∈ IntermediateField.adjoin e.K {v0} :=
      sum_mem fun i _ => mul_mem (intermediate_field_mem_of_complex_lem e v0 _ (L i : e.K).2) (pow_mem (intermediate_field_mem_of_complex_lem_2 e v0) _)
    have h_step_30285 : e.v.ν aux_sym_9593 ≤ 1 := by
      apply finset_sum_le_of_complex_lem e _ 1 zero_le_one
      intro i _
      rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
      exact mul_le_one₀ ((complex_iff_lem_50 e _).1 (L i).2) (pow_nonneg (e.v.ν.nonneg _) _)
        (pow_le_one₀ (e.v.ν.nonneg _) h1.le)
    refine ⟨⟨⟨aux_sym_9593, h_step_48901⟩, (complex_iff_lem_85 e v0 _).2 h_step_30285⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    show e.v.ν (((f n : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - aux_sym_9593) ≤ e.v.ν v0 ^ n
    have aux_sym_4200 : ((f (ε * n) : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) = ∑ i : Fin pb.dim, ((g i n : e.K) : ℂ) * v0 ^ (i : ℕ) :=
      intermediate_field_complex_eq_lem e (of_complex_lem_339 e ε hε v0 aux_sym_10642) (y (f (ε * n)))
    have hsplit : ((f n : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - aux_sym_9593 =
        (((f n : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ) - ((f (ε * n) : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ)) +
          ∑ i : Fin pb.dim, (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * v0 ^ (i : ℕ) := by
      rw [hLc]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← aux_sym_4200]
      ring
    rw [hsplit]
    refine (e.v.aux_sym_2268 _ _).trans (max_le (hf' _ _ (Nat.le_mul_of_pos_left n hε)) ?_)
    apply finset_sum_le_of_complex_lem e _ _ (pow_nonneg h0.le _)
    intro i _
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    calc e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * e.v.ν v0 ^ (i : ℕ)
        ≤ e.v.ν (p : ℂ) ^ n * 1 :=
          mul_le_mul (hL' i n) (pow_le_one₀ h0.le h1.le) (pow_nonneg h0.le _)
            (pow_nonneg (complex_lt_lem_13 e).le _)
      _ = e.v.ν v0 ^ (ε * n) := by rw [mul_one, pow_mul, h_step_15461]
      _ ≤ e.v.ν v0 ^ n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left n hε)
  exact IsAdicComplete.mk

theorem poly_eval_eq_of_complex_lem_2 (hW : auxDef_6781) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (aux_sym_10642 : v0 ^ ε = p)
    (x : intermediateFieldSubfieldComplexDef_2 e v0) (h_step_30374 : x ∈ complexComapDef_2 e v0) :
    ∃ P : Polynomial e.W, P.eval₂ ((ringHomComplexDef_45 e v0).comp e.W.subtype)
      (⟨v0, intermediate_field_mem_of_complex_lem_2 e v0⟩ : intermediateFieldSubfieldComplexDef_2 e v0) = x := by
  classical
  let pb := intermediateFieldComplexDef_5 e ε hε v0 aux_sym_10642
  let y : IntermediateField.adjoin e.K {v0} := ⟨(x : ℂ), x.2⟩
  have aux_sym_6200 : ∀ i : Fin pb.dim, (pb.basis.repr y i : e.K) ∈ e.W := by
    intro i
    rw [complex_iff_lem_50]
    have := complex_le_of_intermediate_field_lem e hW ε hε v0 aux_sym_10642 y 0
      (by rw [zpow_zero]; exact (complex_iff_lem_85 e v0 x).1 h_step_30374) i
    rwa [zpow_zero] at this
  refine ⟨∑ i : Fin pb.dim, C (⟨pb.basis.repr y i, aux_sym_6200 i⟩ : e.W) * X ^ (i : ℕ), ?_⟩
  apply Subtype.ext
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have aux_sym_4200 := intermediate_field_complex_eq_lem e (of_complex_lem_339 e ε hε v0 aux_sym_10642) y
  change _ = (y : ℂ)
  rw [aux_sym_4200]
  push_cast
  rfl

end

section
variable {p : ℕ} (e : Loc p)

theorem finset_prod_eq_of_complex_lem_3 {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, e.v.ν (∏ i ∈ s, t i) = ∏ i ∈ s, e.v.ν (t i) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, AbsoluteValue.map_mul, ih]

theorem finset_sum_lt_of_complex_lem {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 < B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) < B) → e.v.ν (∑ i ∈ s, t i) < B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (e.v.aux_sym_2268 _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def ringHomAlgHomComplexDef_15 (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) : ℂ →ₐ[e.K] ℂ :=
  { τ.toRingHom with commutes' := fun a => hτ a }

theorem of_ring_hom_complex_lem_75 (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) (z : ℂ) (hz : IsAlgebraic e.K z) :
    IsAlgebraic e.K (τ z) := by
  have h := (hz.isIntegral.map (ringHomAlgHomComplexDef_15 e τ hτ)).isAlgebraic
  exact h

theorem complex_card_eq_of_ring_hom_lem (hW : auxDef_6781) (hG : AuxNs6879) (Γ : Subgroup (ℂ ≃+* ℂ))
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.AuxNs199 τ ∧ ∀ a ∈ e.K, τ a = a) (Q : Type) [Group Q] [Finite Q] (φ : Γ →* Q)
    (z : ℂ) (hz : IsAlgebraic e.K z) (hfix : ∀ κ : Γ, φ κ = 1 → κ.1 z = z) (h_step_18726 : z ≠ 0) :
    ∃ k : ℤ, e.v.ν z ^ Nat.card φ.range = e.v.ν (p : ℂ) ^ k := by
  classical
  have : Fintype φ.range := Fintype.ofFinite _
  choose g hg using fun q : φ.range => MonoidHom.mem_range.1 q.2
  have h_step_18697 : ∀ q, ∀ a : e.K, (g q).1 a = a := fun q a => ((hΓ _).1 (g q).2).2 a a.2
  have h_step_13974 : ∀ q a, e.v.ν ((g q).1 a) = e.v.ν a := fun q => ((hΓ _).1 (g q).2).1
  set P := ∏ q : φ.range, (g q).1 z with hP
  have hPK : P ∈ e.K := by
    apply mem_of_ring_hom_complex_lem e hG
    · have hint : IsIntegral e.K P := by
        rw [hP]
        exact Finset.prod_induction _ (IsIntegral e.K) (fun a b ha hb => ha.mul hb) isIntegral_one
          (fun q _ => (of_ring_hom_complex_lem_75 e _ (h_step_18697 q) z hz).isIntegral)
      exact hint.isAlgebraic
    · intro τ hτ h_step_48269
      let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => h_step_48269 ⟨a, ha⟩⟩⟩
      have ht : ∀ q : φ.range, τ ((g q).1 z) =
          (g (⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q)).1 z := by
        intro q
        set q' : φ.range := ⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q with hq'
        have hκ : φ ((g q')⁻¹ * (t * g q)) = 1 := by
          rw [map_mul, map_inv, map_mul, hg, hg]
          show (φ t * (q : Q))⁻¹ * (φ t * q) = 1
          exact inv_mul_cancel _
        have h1 := hfix _ hκ
        have h2 : t * g q = g q' * ((g q')⁻¹ * (t * g q)) := (mul_inv_cancel_left _ _).symm
        calc τ ((g q).1 z) = (t * g q).1 z := rfl
          _ = (g q' * ((g q')⁻¹ * (t * g q))).1 z := by rw [← h2]
          _ = (g q').1 (((g q')⁻¹ * (t * g q)).1 z) := rfl
          _ = (g q').1 z := by rw [h1]
      rw [hP, map_prod]
      simp_rw [ht]
      exact Fintype.prod_equiv (Equiv.mulLeft _) _ _ (fun q => rfl)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ h =>
    h_step_18726 ((g q).1.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := complex_eq_lem_324 e hW ⟨P, hPK⟩ (fun h0 => hP0 (by simpa using congrArg Subtype.val h0))
  refine ⟨k, ?_⟩
  change e.v.ν P = _ at hk
  rw [← hk, hP, finset_prod_eq_of_complex_lem_3]
  simp only [h_step_13974]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem intermediate_field_ne_zero_of_ring_hom_subgroup_lem (hW : auxDef_6781) (hG : AuxNs6879) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (aux_sym_10642 : v0 ^ ε = p) (d : ℕ) (hd : d ∣ ε) (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q)
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.AuxNs199 τ ∧ ∀ a ∈ e.K, τ a = a) (hQ : Nat.card Q ∣ d) (x : ℂ)
    (hx : IsAlgebraic e.K x) (hxf : ∀ τ, φ τ = 1 → τ.1 x = x) :
    x ∈ IntermediateField.adjoin e.K {v0} ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν v0 ^ ((ε / d : ℕ) * r)) := by
  classical
  have h_step_15461 := complex_eq_lem_215 e ε v0 aux_sym_10642
  obtain ⟨h0, h1⟩ := lt_of_complex_lem_2 e ε hε v0 h_step_15461
  have aux_sym_6653 : 0 < d := Nat.pos_of_dvd_of_pos hd hε
  have h_step_17208 : Nat.card Q ≠ 0 := by
    intro h
    rw [h] at hQ
    exact aux_sym_6653.ne' (Nat.eq_zero_of_zero_dvd hQ)
  have : Finite Q := Nat.finite_of_card_ne_zero h_step_17208
  have h_step_36346 : Nat.card φ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card _
  have hcd : Nat.card φ.range ∣ d := h_step_36346.trans hQ
  have h_step_37971 : Nat.card φ.range ∣ ε := hcd.trans hd
  have hc0 : 0 < Nat.card φ.range := Nat.pos_of_dvd_of_pos h_step_37971 hε
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← h_step_15461, zpow_mul, zpow_natCast]
  have h_step_39130 : ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 →
      ∃ m : ℤ, e.v.ν z = e.v.ν v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
    intro z hz hzf h_step_18726
    obtain ⟨k, hk⟩ := complex_card_eq_of_ring_hom_lem e hW hG Γ hΓ Q φ z hz hzf h_step_18726
    refine ⟨k, ?_⟩
    apply (pow_left_inj₀ (e.v.ν.nonneg _) (zpow_pos h0 _).le hc0.ne').1
    rw [hk, key, ← zpow_natCast (e.v.ν v0 ^ (k * (ε / Nat.card φ.range : ℕ) : ℤ)), ← zpow_mul]
    congr 1
    have hε' : (ε : ℤ) = (Nat.card φ.range : ℤ) * ((ε / Nat.card φ.range : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h_step_37971).symm
    rw [hε']
    ring
  have hres : ∀ τ : ℂ ≃+* ℂ, e.AuxNs199 τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 → e.v.ν (τ z - z) < e.v.ν z := by
    intro τ hτ h_step_15022 z hz hzf h_step_18726
    obtain ⟨m, hm⟩ := h_step_39130 z hz hzf h_step_18726
    have h_step_28753 := ne_zero_of_complex_lem_7 e ε hε v0 aux_sym_10642
    have aux_sym_706 : v0 ^ (m * (ε / Nat.card φ.range : ℕ)) ≠ 0 := zpow_ne_zero _ h_step_28753
    have hνf : e.v.ν (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = e.v.ν z := by rw [map_zpow₀, hm]
    have h_step_26793 : τ (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
      rw [map_zpow₀, h_step_15022 _ (intermediate_field_mem_of_complex_lem_2 e v0)]
    have h_step_48269 : ∀ a : e.K, τ a = a := fun a => h_step_15022 _ (intermediate_field_mem_of_complex_lem e v0 _ a.2)
    have hzpos : 0 < e.v.ν z := e.v.ν.pos h_step_18726
    have hu : e.v.ν (z / v0 ^ (m * (ε / Nat.card φ.range : ℕ))) ≤ 1 := by
      rw [map_div₀, hνf, div_self hzpos.ne']
    have hr := lt_of_ring_hom_complex_lem_2 e hW τ hτ h_step_48269 _ hu
    rw [map_div₀, h_step_26793, ← sub_div, map_div₀, hνf] at hr
    exact (div_lt_one hzpos).1 hr
  have h_step_15492 : ∀ t : Γ, ∀ z, (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → ∀ κ : Γ, φ κ = 1 → κ.1 (t.1 z) = t.1 z := by
    intro t z hz κ hκ
    have h2 : φ (t⁻¹ * κ * t) = 1 := by rw [map_mul, map_mul, hκ, mul_one, map_inv, inv_mul_cancel]
    have h3 := hz _ h2
    calc κ.1 (t.1 z) = (t * (t⁻¹ * κ * t)).1 z := by rw [show t * (t⁻¹ * κ * t) = κ * t by group]; rfl
      _ = t.1 ((t⁻¹ * κ * t).1 z) := rfl
      _ = t.1 z := by rw [h3]
  have h_step_20612 : ∀ τ : ℂ ≃+* ℂ, e.AuxNs199 τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      τ x = x := by
    intro τ hτ h_step_15022
    have h_step_48269 : ∀ a : e.K, τ a = a := fun a => h_step_15022 _ (intermediate_field_mem_of_complex_lem e v0 _ a.2)
    let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => h_step_48269 ⟨a, ha⟩⟩⟩
    have h_step_17269 : φ t ^ d = 1 := by
      obtain ⟨r, hr⟩ := hQ
      rw [hr, pow_mul, pow_card_eq_one', one_pow]
    have htd : (τ ^ d) x = x := hxf (t ^ d) (by rw [map_pow, h_step_17269])
    by_contra aux_sym_8036
    have hy0 : τ x - x ≠ 0 := sub_ne_zero.2 aux_sym_8036
    have hyA : IsAlgebraic e.K (τ x - x) :=
      ((of_ring_hom_complex_lem_75 e τ h_step_48269 x hx).isIntegral.sub hx.isIntegral).isAlgebraic
    have hyf : ∀ κ : Γ, φ κ = 1 → κ.1 (τ x - x) = τ x - x := by
      intro κ hκ
      rw [map_sub, hxf κ hκ, h_step_15492 t x hxf κ hκ]
    have hlt := hres τ hτ h_step_15022 (τ x - x) hyA hyf hy0
    have aux_sym_5406 : ∀ i : ℕ, e.v.ν ((τ ^ i) (τ x - x) - (τ x - x)) < e.v.ν (τ x - x) := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero]
        show e.v.ν ((τ x - x) - (τ x - x)) < _
        rw [sub_self, AbsoluteValue.map_zero]
        exact e.v.ν.pos hy0
      | succ i ih =>
        have h3 : (τ ^ (i + 1)) (τ x - x) - (τ x - x) =
            τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x)) := by
          rw [pow_succ']
          show τ ((τ ^ i) (τ x - x)) - (τ x - x) = τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x))
          rw [map_sub τ ((τ ^ i) (τ x - x)) (τ x - x)]
          ring
        rw [h3]
        exact lt_of_le_of_lt (e.v.aux_sym_2268 _ _) (max_lt (by rw [hτ]; exact ih) hlt)
    have hsum : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) = 0 := by
      have h3 : ∀ i, (τ ^ i) (τ x - x) = (τ ^ (i + 1)) x - (τ ^ i) x := by
        intro i
        rw [map_sub, pow_succ]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_range_sub (fun i => (τ ^ i) x), htd,
        pow_zero]
      exact sub_self x
    have hsplit : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) =
        (d : ℂ) * (τ x - x) + ∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_step_38756 : e.v.ν ((d : ℂ) * (τ x - x)) = e.v.ν (τ x - x) := by
      rw [AbsoluteValue.map_mul, complex_eq_of_coprime_lem e d ?_, one_mul]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2
        (Nat.not_dvd_of_pos_of_lt aux_sym_6653 (lt_of_le_of_lt (Nat.le_of_dvd hε hd) hεp)))
    have h_step_41736 : e.v.ν (∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x))) <
        e.v.ν ((d : ℂ) * (τ x - x)) := by
      rw [h_step_38756]
      exact finset_sum_lt_of_complex_lem e _ _ (e.v.ν.pos hy0) _ (fun i _ => aux_sym_5406 i)
    have h4 := eq_of_complex_lem_375 e h_step_41736
    rw [← hsplit, hsum, AbsoluteValue.map_zero, h_step_38756] at h4
    exact (e.v.ν.pos hy0).ne' h4.symm
  have h_step_17582 := of_complex_lem_339 e ε hε v0 aux_sym_10642
  have : FiniteDimensional e.K (IntermediateField.adjoin e.K {v0}) :=
    IntermediateField.adjoin.finiteDimensional h_step_17582
  have : Algebra.IsAlgebraic e.K (IntermediateField.adjoin e.K {v0}) := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨mem_of_intermediate_field_ring_hom_lem_3 e hG _ x (hx.tower_top (L := IntermediateField.adjoin e.K {v0})) h_step_20612, fun hx0 => ?_⟩
  obtain ⟨m, hm⟩ := h_step_39130 x hx hxf hx0
  refine ⟨m * (d / Nat.card φ.range : ℕ), ?_⟩
  rw [hm]
  congr 1
  have h5 : ε / Nat.card φ.range = (ε / d) * (d / Nat.card φ.range) := by
    apply Nat.div_eq_of_eq_mul_left hc0
    rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hd]
  rw [h5]
  push_cast
  ring

end

def ringHomSubfieldComplexDef_2 (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F) (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    F ≃+* F where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : ℂ))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul g (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add g (x : ℂ) (y : ℂ))

theorem ring_hom_complex_eq_of_subfield_lem (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F)
    (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    ∀ (n : ℕ) (x : F), (((ringHomSubfieldComplexDef_2 F g h1 h2 ^ n) x : F) : ℂ) = ((g : ℂ →+* ℂ) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ]
    exact ih _

theorem eq_of_ring_hom_complex_lem_99 (τ : ℂ →+* ℂ) (ζ v : ℂ) (hK : τ ζ = ζ) (aux_sym_6589 : τ v = ζ * v) :
    ∀ n : ℕ, (τ ^ n) v = ζ ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) v) = _
    rw [ih, map_mul, map_pow, hK, aux_sym_6589]
    ring

theorem eq_of_ring_hom_complex_lem_89 (τ : ℂ →+* ℂ) (a : ℂ) (h : τ a = a) : ∀ n : ℕ, (τ ^ n) a = a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) a) = a
    rw [ih, h]

section
variable {p : ℕ} (e : Loc p)

theorem eq_of_complex_lem_638 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (η : ℂ) (hη : η ^ ε = 1) (h_step_21851 : η ≠ 1) :
    e.v.ν (η - 1) = 1 := by
  have h_step_43863 : e.v.ν η = 1 := by
    have h := congrArg e.v.ν hη
    rw [AbsoluteValue.map_pow, AbsoluteValue.map_one] at h
    exact (pow_eq_one_iff_of_nonneg (e.v.ν.nonneg _) hε.ne').1 h
  have hle : e.v.ν (η - 1) ≤ 1 :=
    (le_of_complex_lem_40 e η 1).trans (by rw [h_step_43863, AbsoluteValue.map_one, max_self])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hk : ∀ k : ℕ, e.v.ν (η ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) := by ring
      rw [h3]
      refine lt_of_le_of_lt (e.v.aux_sym_2268 _ _) (max_lt ?_ hlt)
      rw [AbsoluteValue.map_mul, h_step_43863, one_mul]
      exact ih
  have h_step_54523 : ∑ k ∈ Finset.range ε, η ^ k = 0 := by
    rw [geom_sum_eq h_step_21851, hη, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range ε, η ^ k = (ε : ℂ) + ∑ k ∈ Finset.range ε, (η ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have h_step_5949 : e.v.ν (ε : ℂ) = 1 := complex_eq_of_coprime_lem e ε (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp)))
  have hs : e.v.ν (∑ k ∈ Finset.range ε, (η ^ k - 1)) < e.v.ν (ε : ℂ) := by
    rw [h_step_5949]
    exact finset_sum_lt_of_complex_lem e _ 1 one_pos _ (fun k _ => hk k)
  have h4 := eq_of_complex_lem_375 e hs
  rw [← hsplit, h_step_54523, AbsoluteValue.map_zero, h_step_5949] at h4
  exact zero_ne_one h4

end

theorem aux_lem_3317 : auxDef_1502 := by
  unfold auxDef_1502 subfieldComplexDef_5
  intro hW hG p e ε hε hεp
  obtain ⟨v0, aux_sym_10642⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hε
  obtain ⟨h_step_3633, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ ε := ⟨_, Complex.isPrimitiveRoot_exp ε hε.ne'⟩
  have h_step_21185 : h_step_3633 ∈ e.K := mem_of_complex_lem_57 e ε hε hεp hζ.pow_eq_one
  have h_step_28753 := ne_zero_of_complex_lem_7 e ε hε v0 aux_sym_10642
  have h_step_51304 : h_step_3633 ≠ 0 := hζ.ne_zero hε.ne'
  have h_step_15461 := complex_eq_lem_215 e ε v0 aux_sym_10642
  have h_step_17582 := of_complex_lem_339 e ε hε v0 aux_sym_10642
  have hdim := intermediate_field_eq_of_complex_lem e hW ε hε v0 aux_sym_10642
  obtain ⟨h_step_12390, h_step_31800⟩ := lt_of_complex_lem_2 e ε hε v0 h_step_15461
  obtain ⟨h_step_23458, h_step_29174, h_step_48269, h_step_28715⟩ := ring_hom_complex_eq_lem_34 e hW hG ε hε v0 (h_step_3633 * v0) aux_sym_10642
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, aux_sym_10642])
  have h_step_19508 : (e.v.σ v0) ^ ε = p := by rw [← map_pow, aux_sym_10642, map_natCast]
  obtain ⟨ρ, h_step_46568, h_step_19964, h_step_4450⟩ := ring_hom_complex_eq_lem_34 e hW hG ε hε (e.v.σ v0) v0 h_step_19508 aux_sym_10642
  have h_step_45491 : ∀ a : e.K, e.v.σ a = ((e.σ a : e.K) : ℂ) := fun a => (e.hK.1 a).symm
  have h_step_687 : ∀ a : e.K, e.v.σ.symm a = ((e.σ.symm a : e.K) : ℂ) := fun a =>
    e.v.σ.injective (by rw [RingEquiv.apply_symm_apply, h_step_45491, RingEquiv.apply_symm_apply])
  have h_step_38538 : ∀ a : e.K, ρ.symm a = a := fun a => ρ.injective (by rw [RingEquiv.apply_symm_apply, h_step_19964])
  have h_step_31107 : ∀ a : e.K, h_step_23458.symm a = a := fun a => h_step_23458.injective (by rw [RingEquiv.apply_symm_apply, h_step_48269])
  have h_step_43240 : ∀ a : e.K, (e.v.σ.trans ρ) a ∈ e.K := fun a => by
    show ρ (e.v.σ a) ∈ e.K
    rw [h_step_45491, h_step_19964]
    exact (e.σ a).2
  have h_step_43219 : ∀ a : e.K, (e.v.σ.trans ρ).symm a ∈ e.K := fun a => by
    show e.v.σ.symm (ρ.symm a) ∈ e.K
    rw [h_step_38538, h_step_687]
    exact (e.σ.symm a).2
  have h_step_1436 : e.AuxNs199 (e.v.σ.trans ρ) := fun a => by
    show e.v.ν (ρ (e.v.σ a)) = _
    rw [h_step_46568, (e.v.fr a).1]
  have hst : ∀ g : ℂ ≃+* ℂ, (∀ a : e.K, g a ∈ e.K) → ∀ x ∈ intermediateFieldSubfieldComplexDef_2 e v0, g x ∈ intermediateFieldSubfieldComplexDef_2 e v0 :=
    fun g hg x hx => intermediate_field_mem_of_ring_hom_complex_lem e ε hε hεp v0 aux_sym_10642 h_step_17582 (g : ℂ →+* ℂ) hg x hx
  have h_step_28090 : v0 ∈ intermediateFieldSubfieldComplexDef_2 e v0 := intermediate_field_mem_of_complex_lem_2 e v0
  have h_step_6134 : h_step_3633 ∈ intermediateFieldSubfieldComplexDef_2 e v0 := intermediate_field_mem_of_complex_lem e v0 _ h_step_21185
  have h_step_43541 : (⟨v0, h_step_28090⟩ : intermediateFieldSubfieldComplexDef_2 e v0) ∈ complexComapDef_2 e v0 := (complex_iff_lem_85 e v0 _).2 h_step_31800.le
  let sF : intermediateFieldSubfieldComplexDef_2 e v0 ≃+* intermediateFieldSubfieldComplexDef_2 e v0 :=
    ringHomSubfieldComplexDef_2 _ (e.v.σ.trans ρ) (hst _ h_step_43240) (hst _ h_step_43219)
  let h_step_43251 : intermediateFieldSubfieldComplexDef_2 e v0 ≃+* intermediateFieldSubfieldComplexDef_2 e v0 :=
    ringHomSubfieldComplexDef_2 _ h_step_23458 (hst h_step_23458 (fun a => by rw [h_step_48269]; exact a.2)) (hst h_step_23458.symm (fun a => by rw [h_step_31107]; exact a.2))
  let aux_sym_7955 : (intermediateFieldSubfieldComplexDef_2 e v0)ˣ := Units.mk0 ⟨v0, h_step_28090⟩ (fun h => h_step_28753 (congrArg Subtype.val h))
  let h_step_19323 : (intermediateFieldSubfieldComplexDef_2 e v0)ˣ := Units.mk0 ⟨h_step_3633, h_step_6134⟩ (fun h => h_step_51304 (congrArg Subtype.val h))
  have hres : ∀ (g : ℂ ≃+* ℂ), e.AuxNs199 g → (∀ a : e.K, g a = a) → ∀ y : intermediateFieldSubfieldComplexDef_2 e v0,
      e.v.ν (y : ℂ) ≤ 1 → e.v.ν (g y - y) < 1 := fun g hg h_step_18697 y hy => lt_of_ring_hom_complex_lem_2 e hW g hg h_step_18697 _ hy
  let T : aux_sym_2464 p ε e.K (intermediateFieldSubfieldComplexDef_2 e v0) :=
    { ι := ringHomComplexDef_45 e v0
      W := e.W
      O := complexComapDef_2 e v0
      ϖ := e.ϖ
      v := aux_sym_7955
      ζ := h_step_19323
      σ := e.σ
      s := sF
      τ := h_step_43251
      int := fun a => by
        rw [complex_iff_lem_85, complex_iff_lem_50]
        rfl
      aux_sym_7164 := ⟨(hW.2 p e).1, ⟨of_complex_lem_724 e hW ε hε v0 aux_sym_10642, h_step_43541,
              ideal_local_ring_eq_of_complex_lem e hW ε hε v0 aux_sym_10642 ⟨_, h_step_43541⟩ rfl⟩, e.hϖ,
              Subtype.ext (by show v0 ^ ε = ((p : intermediateFieldSubfieldComplexDef_2 e v0) : ℂ); rw [aux_sym_10642]; exact (map_natCast (intermediateFieldSubfieldComplexDef_2 e v0).subtype p).symm), e.v.hp.1, hε⟩
      aux_sym_7045 := ⟨local_ring_lem_18 e hW, local_ring_of_complex_lem e hW ε hε v0 aux_sym_10642 ⟨_, h_step_43541⟩ rfl, (hW.2 p e).2.2.2.2.2.1,
              local_ring_of_complex_lem_2 e hW v0⟩
      aux_sym_7594 := by
        refine ⟨fun a => Subtype.ext ?_, Subtype.ext h_step_4450, Subtype.ext h_step_28715, Subtype.ext (h_step_48269 ⟨h_step_3633, h_step_21185⟩),
          ?_, ?_, ?_, ?_⟩
        · show ρ (e.v.σ a) = ((e.σ a : e.K) : ℂ)
          rw [h_step_45491, h_step_19964]
        · refine RingEquiv.ext fun x => Subtype.ext ?_
          rw [ring_hom_complex_eq_of_subfield_lem]
          show ((h_step_23458 : ℂ →+* ℂ) ^ ε) x = (x : ℂ)
          exact eq_of_intermediate_field_ring_hom_lem_6 e h_step_17582 _ (RingHom.id ℂ)
            (fun a => eq_of_ring_hom_complex_lem_89 _ _ (h_step_48269 a) ε) (fun a => rfl)
            (by rw [eq_of_ring_hom_complex_lem_99 _ h_step_3633 v0 (h_step_48269 ⟨h_step_3633, h_step_21185⟩) h_step_28715 ε, hζ.pow_eq_one, one_mul]; rfl) _ x.2
        · apply Units.ext
          apply Subtype.ext
          show h_step_3633 ^ ε = 1
          exact hζ.pow_eq_one
        · intro x
          constructor
          · intro h
            exact ⟨⟨x, mem_of_intermediate_field_ring_hom_lem e hW ε hε hεp v0 h_step_15461 h_step_17582 hdim h_step_3633 hζ h_step_23458 h_step_48269 h_step_28715 x x.2
              (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact Subtype.ext (h_step_48269 a)
        · intro i hi
          by_contra hnd
          have aux_sym_8036 : h_step_3633 ^ i ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one i h)
          have hη : (h_step_3633 ^ i) ^ ε = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have h1 := eq_of_complex_lem_638 e ε hε hεp _ hη aux_sym_8036
          rw [complex_iff_lem_85] at hi
          have hi' : e.v.ν ((h_step_3633 ^ i - 1) / v0) ≤ 1 := hi
          rw [map_div₀, h1] at hi'
          have := one_lt_one_div h_step_12390 h_step_31800
          linarith
      iso := by
        intro x
        refine ⟨?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
        · rw [complex_iff_lem_85, complex_iff_lem_85]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (h_step_1436 x))
        · rw [complex_iff_lem_85, complex_iff_lem_85]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (h_step_29174 x))
        · have hx1 := (complex_iff_lem_85 e v0 x).1 hx
          rw [complex_iff_lem_85]
          show e.v.ν ((ρ (e.v.σ x) - (x : ℂ) ^ p) / v0) ≤ 1
          have hlt : e.v.ν (ρ (e.v.σ x) - (x : ℂ) ^ p) < 1 := by
            have h2 : ρ (e.v.σ x) - (x : ℂ) ^ p = (ρ (e.v.σ x) - e.v.σ x) + (e.v.σ x - (x : ℂ) ^ p) := by ring
            rw [h2]
            refine lt_of_le_of_lt (e.v.aux_sym_2268 _ _) (max_lt ?_ ((e.v.fr x).2 hx1))
            exact lt_of_ring_hom_complex_lem_2 e hW ρ h_step_46568 h_step_19964 _ (by rw [(e.v.fr x).1]; exact hx1)
          have hmem : ρ (e.v.σ x) - (x : ℂ) ^ p ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst _ h_step_43240 x x.2) (pow_mem x.2 _)
          have hle := le_of_intermediate_field_complex_lem_4 e hW ε hε v0 aux_sym_10642 _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · have hx1 := (complex_iff_lem_85 e v0 x).1 hx
          rw [complex_iff_lem_85]
          show e.v.ν ((h_step_23458 x - (x : ℂ)) / v0) ≤ 1
          have hlt := lt_of_ring_hom_complex_lem_2 e hW h_step_23458 h_step_29174 h_step_48269 _ hx1
          have hmem : h_step_23458 x - (x : ℂ) ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst h_step_23458 (fun a => by rw [h_step_48269]; exact a.2) x x.2) x.2
          have hle := le_of_intermediate_field_complex_lem_4 e hW ε hε v0 aux_sym_10642 _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · exact poly_eval_eq_of_complex_lem_2 e hW ε hε v0 aux_sym_10642 x hx }
  refine ⟨intermediateFieldSubfieldComplexDef_2 e v0, T, ⟨fun a => rfl, rfl, rfl, rfl, fun x => complex_iff_lem_85 e v0 x⟩, ?_, ?_⟩
  · intro g hg
    rcases hg with h | h
    · rw [h]
      exact ⟨e.v.σ.trans ρ, h_step_1436, fun x => rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨h_step_23458, h_step_29174, fun x => rfl⟩
  · intro d hd Γ Q _ φ hΓ hQ x hx hxf
    exact intermediate_field_ne_zero_of_ring_hom_subgroup_lem e hW hG ε hε hεp v0 aux_sym_10642 d hd Γ Q φ hΓ hQ x hx hxf


end aux_sym_6671.aux_sym_4504
