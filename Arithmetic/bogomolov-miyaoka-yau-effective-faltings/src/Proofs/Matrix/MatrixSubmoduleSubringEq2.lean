import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs2

open aux_sym_4781 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : auxDef_5114 ν → ℂ}

theorem complex_eq_lem_450 [NeZero m] (h : AuxNs628 Ω) (hF : AuxNs4011 Ω 1 F)
    (hl : ∀ l, complexDef_20 ((m : ℤ) • l) F = F) (b : auxDef_246 ν m) :
    ∃ c : ℂ, aux_sym_4475 b F = c • aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 Ω) := by
  have h₀ (l l') : complexDef_20 (l + (m : ℤ) • l') F = complexDef_20 l F := by
    conv_rhs => rw [← hl l', complexDef_20, eq_of_complex_lem_686, smul_smul, ← eq_of_complex_lem_1045,
      ← two_mul, aux_eq_lem_8318, one_smul, add_comm]
  have h₁ : AuxNs4011 Ω 1 (aux_sym_4475 b F) :=
    Finset.sum_induction _ _ (fun _ _ => AuxNs4011.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.aux_decl_655 h _).smul _).smul _
  obtain ⟨u, hu⟩ := aux_eq_lem_3381 b
  have h₂ (l) :
    aux_decl_655 1 (aux_sym_1429 l) (aux_sym_4475 b F) = complexExpDef_7 (l.1 ⬝ᵥ l.2 : ℤ) • complexExpDef_7
    (2 * auxDef_850 (auxDef_9866 b) (aux_sym_1429 l)) • aux_sym_4475 b F := by
    rw [aux_sym_4475, sum_eq_of_complex_finset_lem_13, ← sum_eq_lem_893 (fun c =>
      complexExpDef_7 (-2 * auxDef_850 (auxDef_9866 b) (aux_sym_1429 c)) • complexDef_20 c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine eq_of_complex_lem_233 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_11614, aux_eq_lem_14144,
        ← aux_eq_lem_8181, Int.cast_natCast, hu, aux_eq_lem_11825]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eq_of_complex_lem_14, eq_of_complex_lem_686, smul_comm,
      smul_smul (complexExpDef_7 (2 * _)), ← eq_of_complex_lem_1045, aux_eq_lem_5877, aux_eq_lem_11614]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.complex_eq_lem_665 (h₁.aux_decl_655 h (-auxDef_9866 b)) fun l => by
    have e := congrArg (aux_decl_655 1 (-auxDef_9866 b)) (h₂ l)
    rw [eq_of_complex_lem_118, eq_of_complex_lem_14, eq_of_complex_lem_14,
      aux_eq_lem_11303, smul_comm, ← inv_smul_eq_iff₀ (ne_zero_of_complex_lem_14 _)] at e
    rw [← e, eq_of_complex_lem_118, add_comm, smul_smul,
      aux_eq_lem_15463 (aux_sym_1429 l), aux_eq_lem_11572]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ne_zero_of_complex_lem_14 _), ← eq_of_complex_lem_1045]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← eq_of_complex_lem_14, ← hc, eq_of_complex_lem_118, aux_eq_lem_11572,
    aux_eq_zero_lem_209, add_neg_cancel, eq_of_complex_lem_1005]
  simp [aux_eq_lem_15405]

omit [DecidableEq ν] in
theorem complex_eq_lem_332 {a b : auxDef_5114 ν} (ha : auxDef_3480 a)
    (hb : auxDef_3480 b) : ∃ q : ℚ, (auxDef_850 a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := aux_eq_lem_11825 l l'
  rw [← e, ← e', aux_eq_lem_8181, aux_eq_lem_14144] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem aux_lem_30127 {a : auxDef_5114 ν} (ha : auxDef_3480 a) {n : ℕ} (n₀ : n ≠ 0) :
    auxDef_3480 ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem eq_of_complex_lem_750 (t : ℂ) (r : ℕ) : complexExpDef_7 t ^ r = complexExpDef_7 (r * t) := by
  rw [complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem mem_of_complex_lem_191 (h : AuxNs628 Ω) {j : ℕ} (hF : AuxNs4011 Ω 1 F) (hl : ∀ l,
    complexDef_20 (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, complexExpDef_7 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, auxDef_3480 a →
      κ * matrixComplexDef_110 Ω a ∈ R)
    (unit : ∀ a, auxDef_3480 a → ∃ l, ∃ z ∈ R, z * (κ * matrixComplexDef_110 Ω (a + aux_decl_185 3 l)) = 1)
    (small : ∀ l, F (aux_decl_185 3 l) ∈ Q) {a : auxDef_5114 ν} (ha : auxDef_3480 a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : auxDef_5114 ν} (ha : auxDef_3480 a) (hb : auxDef_3480 b) :
    complexExpDef_7 (k * auxDef_850 a b) ∈ R := by
    obtain ⟨q, e⟩ := complex_eq_lem_332 ha hb
    simpa [e] using root (k * q)
  have e := congrFun (complex_card_eq_lem_17 (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := complex_eq_lem_450 h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (aux_lem_28649 b)
  have u : auxDef_3480 (aux_decl_185 3 l) :=
    aux_lem_30127 (aux_lem_18651 l) three_ne_zero
  have h₁ : aux_sym_4475 b F (aux_decl_185 3 l) ∈ Q := by
    rw [aux_sym_4475, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (aux_lem_28649 b)
        (aux_lem_18651 _))
      (mul (by simpa using root ((auxDef_12637 c).1 ⬝ᵥ (auxDef_12637 c).2 : ℤ)) (mul (by
        simpa using phase 1 (aux_lem_18651 _) u) ?_))
    convert small (l + (3 : ℤ) • auxDef_12637 c) using 2
    rw [aux_decl_185, aux_decl_185, aux_eq_lem_5877, aux_eq_lem_14980, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (aux_lem_28649 b) ha)
    (int _ (aux_lem_28545 ha (aux_lem_28649 b)))) hz)
    (phase (-1) (aux_lem_28649 b) u)) h₁ using 1
  have h₂ : complexExpDef_7 ((-1 : ℤ) * auxDef_850 (auxDef_9866 b) (aux_decl_185 3 l)) * complexExpDef_7
    ((1 : ℝ) * auxDef_850 (auxDef_9866 b) (aux_decl_185 3 l)) = 1 := by
    simp [← eq_of_complex_lem_1045, aux_eq_lem_15405]
  simp only [hc, Pi.smul_apply, smul_eq_mul, aux_decl_655, add_comm _ (auxDef_9866 b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * complexExpDef_7 (1 * auxDef_850 (auxDef_9866 b) a) * matrixComplexDef_110 Ω
    (auxDef_9866 b + a)) * (one + z * κ * matrixComplexDef_110 Ω (auxDef_9866 b + aux_decl_185 3 l) *
    h₂)

end

theorem AuxNs6166.mem_of_matrix_submodule_lem_3 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : auxDef_5114 ν → ℂ}
    (hG : AuxNs6166 N Ω 1 G) (h : AuxNs628 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, complexExpDef_7 q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, auxDef_3480 a →
      κ * matrixComplexDef_110 Ω a ∈ R)
    (unit : ∀ a, auxDef_3480 a → ∃ l, ∃ z ∈ R, z * (κ * matrixComplexDef_110 Ω (a + aux_decl_185 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • aux_decl_185 (3 ^ i) l) ∈ P) {a : auxDef_5114 ν}
      (ha : auxDef_3480 a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := aux_lem_30127 ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : auxDef_3480 (aux_decl_185 3 l₀) :=
    aux_lem_30127 (aux_lem_18651 l₀) three_ne_zero
  have val {x} (hx : auxDef_3480 x) :
    κ * aux_decl_655 1 (aux_decl_185 3 l₀) (matrixComplexDef_110 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := complex_eq_lem_332 c hx
    rw [aux_decl_655, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (aux_lem_28545 hx c))
  have key := mem_of_complex_lem_191 (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * aux_decl_655 1 (aux_decl_185 3 l₀) (matrixComplexDef_110 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (aux_lem_21379 a' n)
  · obtain ⟨q, e⟩ := complex_eq_lem_332 c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, aux_decl_655, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← eq_of_complex_lem_1045]
    simp [aux_eq_lem_15405]
  · obtain ⟨f, f₁, f₂⟩ := h.aux_lem_17611.aux_decl_655 h (aux_decl_185 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.aux_sym_5811
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, complex_eq_lem_556, Prod.smul_fst, complex_eq_lem_749, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, eq_of_complex_lem_750, mul_mul_mul_comm, ← eq_of_complex_lem_1045, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • aux_sym_1429 (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = aux_sym_1429
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, aux_eq_lem_14980, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [complexDef_20, Pi.smul_apply, smul_eq_mul]
    rw [aux_decl_655, smul_add, e, smul_add, complex_eq_lem_66 h,
      AuxNs5210.aux_decl_655.eq_1 _ _ G, ← aux_eq_lem_11303, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045,
      mul_left_comm κ, mul_pow, eq_of_complex_lem_750,
      mul_left_comm (_ ^ r) (complexExpDef_7 _), mul_assoc (complexExpDef_7 _), ← mul_assoc, ← mul_assoc,
        ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, pow_succ, ← hn]
    congr 1
    refine eq_of_complex_lem_233 ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [aux_decl_185, aux_eq_lem_14980, aux_eq_lem_8181, aux_eq_lem_14144,
      aux_eq_lem_11825, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (aux_lem_30127 (aux_lem_30127 (aux_lem_18651 l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [aux_decl_185, aux_decl_185, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end AuxNs4304
