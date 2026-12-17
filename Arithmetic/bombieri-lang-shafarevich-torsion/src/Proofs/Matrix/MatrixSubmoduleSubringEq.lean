import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : V ν → ℂ}

theorem complex_eq_lem_450 [NeZero m] (h : aux_sym_4990 Ω) (hF : aux_sym_8435 Ω 1 F) (hl : ∀ l, S ((m : ℤ) • l) F = F) (b : aux_sym_6119 ν m) :
    ∃ c : ℂ, P b F = c • aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) := by
  have h₀ (l l') : S (l + (m : ℤ) • l') F = S l F := by
    conv_rhs => rw [← hl l', S, eq_of_complex_lem_657, smul_smul, ← aux_lem_32162, ← two_mul, aux_eq_lem_6007, one_smul, add_comm]
  have h₁ : aux_sym_8435 Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => aux_sym_8435.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.aux_sym_79 h _).smul _).smul _
  obtain ⟨u, hu⟩ := aux_sym_9272 b
  have h₂ (l) : aux_sym_79 1 (aux_sym_5846 l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (aux_sym_283 b) (aux_sym_5846 l)) • P b F := by
    rw [P, aux_lem_25693, ← sum_lem_243 (fun c => ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 c)) • S c F) (fun c c' => by
      rw [h₀]
      congr 1
      refine eq_of_complex_lem_13 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_11325, aux_eq_lem_9227, ← aux_eq_lem_6377, Int.cast_natCast, hu, aux_eq_lem_5543]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aux_eq_lem_401, eq_of_complex_lem_657, smul_comm, smul_smul (ex (2 * _)), ← aux_lem_32162, aux_lem_8507, aux_eq_lem_11325]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.aux_lem_392 (h₁.aux_sym_79 h (-aux_sym_283 b)) fun l => by
    have e := congrArg (aux_sym_79 1 (-aux_sym_283 b)) (h₂ l)
    rw [eq_of_complex_lem_1000, aux_eq_lem_401, aux_eq_lem_401, aux_lem_5761, smul_comm, ← inv_smul_eq_iff₀ (aux_ne_zero_lem_866 _)] at e
    rw [← e, eq_of_complex_lem_1000, add_comm, smul_smul, aux_eq_lem_2536 (aux_sym_5846 l), aux_eq_lem_16444]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (aux_ne_zero_lem_866 _), ← aux_lem_32162]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← aux_eq_lem_401, ← hc, eq_of_complex_lem_1000, aux_eq_lem_16444, aux_eq_zero_lem_1624, add_neg_cancel, aux_eq_lem_9178]
  simp [aux_eq_lem_5043]

omit [DecidableEq ν] in
theorem complex_eq_lem_399 {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ∃ q : ℚ, (sym a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := aux_eq_lem_5543 l l'
  rw [← e, ← e', aux_eq_lem_6377, aux_eq_lem_9227] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem aux_lem_30127 {a : V ν} (ha : IsRat a) {n : ℕ} (n₀ : n ≠ 0) : IsRat ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem aux_lem_4512 (t : ℂ) (r : ℕ) : ex t ^ r = ex (r * t) := by
  rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem mem_of_complex_lem_191 (h : aux_sym_4990 Ω) {j : ℕ} (hF : aux_sym_8435 Ω 1 F) (hl : ∀ l, S (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * aux_sym_4578 Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * aux_sym_4578 Ω (a + aux_decl_185 3 l)) = 1)
    (small : ∀ l, F (aux_decl_185 3 l) ∈ Q) {a : V ν} (ha : IsRat a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ex (k * sym a b) ∈ R := by
    obtain ⟨q, e⟩ := complex_eq_lem_399 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (complex_card_eq_lem_9 (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _) (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := complex_eq_lem_450 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (aux_lem_7882 b)
  have u : IsRat (aux_decl_185 3 l) := aux_lem_30127 (aux_lem_4014 l) three_ne_zero
  have h₁ : P b F (aux_decl_185 3 l) ∈ Q := by
    rw [P, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by simpa using phase (-2) (aux_lem_7882 b) (aux_lem_4014 _))
      (mul (by simpa using root ((up c).1 ⬝ᵥ (up c).2 : ℤ)) (mul (by simpa using phase 1 (aux_lem_4014 _) u) ?_))
    convert small (l + (3 : ℤ) • up c) using 2
    rw [aux_decl_185, aux_decl_185, aux_lem_8507, aux_eq_lem_10001, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (aux_lem_7882 b) ha) (int _ (aux_lem_3293 ha (aux_lem_7882 b)))) hz)
    (phase (-1) (aux_lem_7882 b) u)) h₁ using 1
  have h₂ : ex ((-1 : ℤ) * sym (aux_sym_283 b) (aux_decl_185 3 l)) * ex ((1 : ℝ) * sym (aux_sym_283 b) (aux_decl_185 3 l)) = 1 := by
    simp [← aux_lem_32162, aux_eq_lem_5043]
  simp only [hc, Pi.smul_apply, smul_eq_mul, aux_sym_79, add_comm _ (aux_sym_283 b), Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * ex (1 * sym (aux_sym_283 b) a) * aux_sym_4578 Ω (aux_sym_283 b + a)) * (one + z * κ * aux_sym_4578 Ω (aux_sym_283 b + aux_decl_185 3 l) * h₂)

end

theorem AuxNs6166.mem_of_matrix_submodule_lem_3 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ} {G : V ν → ℂ}
    (hG : AuxNs6166 N Ω 1 G) (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ} {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * aux_sym_4578 Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * aux_sym_4578 Ω (a + aux_decl_185 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • aux_decl_185 (3 ^ i) l) ∈ P) {a : V ν} (ha : IsRat a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := aux_lem_30127 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsRat (aux_decl_185 3 l₀) := aux_lem_30127 (aux_lem_4014 l₀) three_ne_zero
  have val {x} (hx : IsRat x) : κ * aux_sym_79 1 (aux_decl_185 3 l₀) (aux_sym_4578 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := complex_eq_lem_399 c hx
    rw [aux_sym_79, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (aux_lem_3293 hx c))
  have key := mem_of_complex_lem_191 (j := k + k + 1) (Q := P) (F := fun x => (κ * aux_sym_79 1 (aux_decl_185 3 l₀) (aux_sym_4578 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x => ?_) root three int unit (fun l => ?_)
    (aux_lem_31831 a' n)
  · obtain ⟨q, e⟩ := complex_eq_lem_399 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, aux_sym_79, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one, ← aux_lem_32162]
    simp [aux_eq_lem_5043]
  · obtain ⟨f, f₁, f₂⟩ := h.aux_sym_5811.aux_sym_79 h (aux_decl_185 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.aux_sym_5811
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, aux_lem_4512, mul_mul_mul_comm, ← aux_lem_32162, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • aux_sym_5846 (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = aux_sym_5846 ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, aux_eq_lem_10001, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [S, Pi.smul_apply, smul_eq_mul]
    rw [aux_sym_79, smul_add, e, smul_add, complex_eq_lem_250 h, aux_sym_79.eq_1 _ _ G, ← aux_lem_5761, ← aux_lem_32162, ← aux_lem_32162, mul_left_comm κ, mul_pow, aux_lem_4512,
      mul_left_comm (_ ^ r) (ex _), mul_assoc (ex _), ← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162, pow_succ, ← hn]
    congr 1
    refine eq_of_complex_lem_13 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [aux_decl_185, aux_eq_lem_10001, aux_eq_lem_6377, aux_eq_lem_9227, aux_eq_lem_5543, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem (val (aux_lem_30127 (aux_lem_30127 (aux_lem_4014 l) three_ne_zero) n₀)) r) ?_
    convert small (k + k + 1) l using 3
    rw [aux_decl_185, aux_decl_185, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end AuxNs4304
