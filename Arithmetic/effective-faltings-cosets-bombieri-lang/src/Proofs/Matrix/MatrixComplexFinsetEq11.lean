import Proofs.Measure.MeasureIntegralMatrix13

namespace aux_sym_4781.AuxNs5210

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : auxDef_5114 n → ℂ} {m : ℕ}

section

theorem aux_eq_lem_11303 (k : ℤ) : complexExpDef_7 k = (-1) ^ k := by
  rw [complexExpDef_7, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem eq_of_complex_lem_233 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : complexExpDef_7 s = complexExpDef_7 t := by
  rw [h, eq_of_complex_lem_1045, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, aux_eq_lem_11303, _root_.zpow_mul]
  simp

theorem aux_lem_16873 (r : ℚ) : IsAlgebraic ℚ (complexExpDef_7 r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [complexExpDef_7, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : auxDef_5114 n) (l l' : (n → ℤ) × (n → ℤ))

theorem aux_eq_lem_10640 :
    auxDef_850 (a + b) c = auxDef_850 a c + auxDef_850 b c := by
      simp [auxDef_850]; ring

theorem aux_eq_lem_11614 :
    auxDef_850 a (b + c) = auxDef_850 a b + auxDef_850 a c := by
      simp [auxDef_850]; ring

theorem aux_eq_lem_8181 (t : ℝ) : auxDef_850 (t • a) b = t * auxDef_850 a b := by
  simp [auxDef_850]; ring

theorem aux_eq_lem_14144 (t : ℝ) : auxDef_850 a (t • b) = t * auxDef_850 a b := by
  simp [auxDef_850]; ring

theorem aux_eq_lem_11572 : auxDef_850 (-a) b = -auxDef_850 a b := by
  simp [auxDef_850]; ring

theorem aux_eq_lem_15463 : auxDef_850 a b = -auxDef_850 b a := by
  simp [auxDef_850, dotProduct_comm]

theorem aux_eq_zero_lem_209 : auxDef_850 a a = 0 := by
  simp [auxDef_850, dotProduct_comm]

theorem aux_eq_lem_11825 :
    auxDef_850 (aux_sym_1429 l) (aux_sym_1429 l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [auxDef_850, aux_sym_1429, dotProduct]

omit [Fintype n] in
theorem aux_eq_lem_5877 : aux_sym_1429 (l + l') = aux_sym_1429 l + aux_sym_1429 l' := by
  ext <;> simp [aux_sym_1429]

omit [Fintype n] in
theorem aux_eq_lem_14980 (k : ℤ) : aux_sym_1429 (k • l) = (k : ℝ) • aux_sym_1429 l := by
  ext <;> simp [aux_sym_1429]

omit [Fintype n] in
theorem aux_eq_zero_lem_1519 : aux_sym_1429 (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [aux_sym_1429]

theorem eq_of_complex_lem_1005 (F : auxDef_5114 n → ℂ) : aux_decl_655 1 0 F = F := by
  funext a; simp [aux_decl_655, auxDef_850, complexExpDef_7]

theorem eq_of_complex_lem_14 (z : ℂ) (F : auxDef_5114 n → ℂ) :
    aux_decl_655 1 a (z • F) = z • aux_decl_655 1 a F := by
  funext a; simp [aux_decl_655]; ring

theorem sum_eq_of_complex_finset_lem_13 {ι : Type} (s : Finset ι) (F : ι → auxDef_5114 n → ℂ) :
    aux_decl_655 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, aux_decl_655 1 a (F i) := by
  funext a; simp [aux_decl_655, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : auxDef_5114 n}

theorem aux_lem_18651 (l : (n → ℤ) × (n → ℤ)) :
    auxDef_3480 (aux_sym_1429 l) := ⟨1, l, one_ne_zero, by simp⟩

theorem aux_lem_28545 (ha : auxDef_3480 a) (hb : auxDef_3480 b) :
    auxDef_3480 (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_14980, ← h₂, ← h₄]
  push_cast
  module

theorem aux_lem_21379 (ha : auxDef_3480 a) (k : ℤ) :
    auxDef_3480 ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [aux_eq_lem_14980, ← h₂, smul_comm]⟩

theorem aux_eq_lem_14743 (b : auxDef_246 n m) :
    auxDef_9866 b = (m : ℝ)⁻¹ • aux_sym_1429 (auxDef_12637 b) := by
  ext <;> simp [auxDef_9866, aux_sym_1429, auxDef_12637, div_eq_inv_mul]

theorem aux_eq_lem_3381 (b : auxDef_246 n m) :
    ∃ l, (m : ℝ) • auxDef_9866 b = aux_sym_1429 l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, aux_eq_zero_lem_1519]⟩
  · exact ⟨auxDef_12637 b, by
      rw [aux_eq_lem_14743, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem aux_lem_28649 (b : auxDef_246 n m) :
    auxDef_3480 (auxDef_9866 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [aux_eq_lem_14743]; simp [h, aux_eq_zero_lem_1519]⟩
  · exact (aux_eq_lem_3381 b).elim fun l hl => ⟨m, l, h, hl⟩

theorem aux_eq_lem_2996 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : auxDef_246 n m, ∀ c, ∃ l', auxDef_12637 c + l = auxDef_12637 (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_eq_lem_893 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : auxDef_246 n m, φ (auxDef_12637 c + l) = ∑ c : auxDef_246 n m, φ (auxDef_12637 c) := by
  obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : auxDef_246 n m => φ (auxDef_12637 c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem aux_lem_18714 {a b : auxDef_5114 n} (ha : auxDef_3480 a)
    (hb : auxDef_3480 b) (k : ℤ) :
    IsAlgebraic ℚ (complexExpDef_7 (k * auxDef_850 a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := aux_eq_lem_11825 l l'
  rw [← h₂, ← h₄, aux_eq_lem_8181, aux_eq_lem_14144] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * auxDef_850 a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have aux_sym_3336 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert aux_lem_16873 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem sum_eq_zero_lem_43 [NeZero m] {c : auxDef_246 n m} (hc : c ≠ 0) :
    ∑ b : auxDef_246 n m,
      complexExpDef_7 (-2 * auxDef_850 (auxDef_9866 b) (aux_sym_1429 (auxDef_12637 c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      auxDef_850 (aux_sym_1429 l) (aux_sym_1429 (auxDef_12637 c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [aux_eq_lem_11825]; simp [auxDef_12637]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [aux_eq_lem_11825]; simp [auxDef_12637]⟩
  have k := sum_eq_lem_893 (m := m) (fun l =>
    complexExpDef_7 (-2 * auxDef_850 ((m : ℝ)⁻¹ • aux_sym_1429 l) (aux_sym_1429 (auxDef_12637 c))))
    (fun l l' => eq_of_complex_lem_233 (-(l'.1 ⬝ᵥ (auxDef_12637 c).2 - l'.2 ⬝ᵥ (auxDef_12637 c).1)) (by
      rw [aux_eq_lem_5877, aux_eq_lem_14980, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        aux_eq_lem_10640, aux_eq_lem_11825]
      push_cast
      ring)) l
  simp only [aux_eq_lem_5877, smul_add, aux_eq_lem_10640, ofReal_add, mul_add, eq_of_complex_lem_1045,
    ← Finset.sum_mul,
    ← aux_eq_lem_14743] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [aux_eq_lem_8181, x₁, complexExpDef_7, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def complexDef_20 (l : (n → ℤ) × (n → ℤ)) (F : auxDef_5114 n → ℂ) : auxDef_5114 n → ℂ :=
  complexExpDef_7 (l.1 ⬝ᵥ l.2 : ℤ) • aux_decl_655 1 (aux_sym_1429 l) F

theorem eq_of_complex_lem_686 (l l' : (n → ℤ) × (n → ℤ)) (F : auxDef_5114 n → ℂ) :
    aux_decl_655 1 (aux_sym_1429 l) (complexDef_20 l' F) = complexExpDef_7
      (l.1 ⬝ᵥ l.2 : ℤ) • complexDef_20 (l' + l) F := by
  rw [complexDef_20, complexDef_20, eq_of_complex_lem_14, eq_of_complex_lem_118,
    smul_smul, smul_smul, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, aux_eq_lem_5877, add_comm (aux_sym_1429 l),
    aux_eq_lem_11825]
  congr 1
  refine eq_of_complex_lem_233 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem aux_eq_lem_10136 (hm : Even m) (hl : ∀ l,
    aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : complexDef_20 (l + (m : ℤ) • l') F = complexDef_20 l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [complexDef_20, ← hl l', eq_of_complex_lem_118, smul_smul, ← eq_of_complex_lem_1045]
  rw [complexDef_20, aux_eq_lem_5877, aux_eq_lem_14980, Int.cast_natCast,
    aux_eq_lem_8181, aux_eq_lem_11825]
  congr 1
  refine eq_of_complex_lem_233 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def aux_sym_4475 (b : auxDef_246 n m) (F : auxDef_5114 n → ℂ) : auxDef_5114 n → ℂ :=
  ∑ c : auxDef_246 n m,
    complexExpDef_7 (-2 * auxDef_850 (auxDef_9866 b)
    (aux_sym_1429 (auxDef_12637 c))) • complexDef_20 (auxDef_12637 c) F

theorem complex_card_eq_lem_17 [NeZero m] :
    ∑ b : auxDef_246 n m, aux_sym_4475 b F = (Fintype.card (auxDef_246 n m) : ℂ) • F := by
  simp only [aux_sym_4475]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, sum_eq_zero_lem_43 hc, zero_smul]) (by simp)]
  have : auxDef_12637 (0 : auxDef_246 n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, complexDef_20, aux_eq_zero_lem_1519, eq_of_complex_lem_1005, auxDef_850,
    aux_eq_lem_15405]

theorem complex_eq_lem_600 [NeZero m] (h : AuxNs628 Ω) (hm : Even m)
    (hF : AuxNs4011 Ω 1 F)
    (hl : ∀ l, aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F = F) (b : auxDef_246 n m) :
    ∃ c : ℂ, aux_sym_4475 b F = c • aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 Ω) := by
  have h₁ : AuxNs4011 Ω 1 (aux_sym_4475 b F) :=
    Finset.sum_induction _ _ (fun _ _ => AuxNs4011.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.aux_decl_655 h _).smul _).smul _
  obtain ⟨u, hu⟩ := aux_eq_lem_3381 b
  have h₂ : ∀ l, aux_decl_655 1 (aux_sym_1429 l) (aux_sym_4475 b F) = complexExpDef_7
    (l.1 ⬝ᵥ l.2 : ℤ) • complexExpDef_7 (2 * auxDef_850 (auxDef_9866 b)
    (aux_sym_1429 l)) • aux_sym_4475 b F := by
    intro l
    rw [aux_sym_4475, sum_eq_of_complex_finset_lem_13, ← sum_eq_lem_893 (fun c =>
      complexExpDef_7 (-2 * auxDef_850 (auxDef_9866 b) (aux_sym_1429 c)) • complexDef_20 c F)
        (fun c c' => by
      rw [aux_eq_lem_10136 hm hl]
      congr 1
      refine eq_of_complex_lem_233 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_11614, aux_eq_lem_14144,
        ← aux_eq_lem_8181, Int.cast_natCast, hu,
        aux_eq_lem_11825]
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

end

theorem AuxNs628.complex_sum_eq_lem_35 (h : AuxNs628 Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : AuxNs4011 Ω 1 F)
    (hl : ∀ l, aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F = F) :
    ∃ c : auxDef_246 n m → ℂ, F = ∑ b, c b • aux_decl_655 1 (auxDef_9866 b)
      (matrixComplexDef_110 Ω) := by
  have := NeZero.mk h0
  choose c hc using complex_eq_lem_600 h hm hF hl
  have k : (Fintype.card (auxDef_246 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (auxDef_246 n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, complex_card_eq_lem_17, inv_smul_smul₀ k]

theorem AuxNs628.iff_of_complex_lem_105 (h : AuxNs628 Ω)
    (h' : AuxNs628 Ω') (h0 : m ≠ 0) (c : ℂ) :
    auxDef_6720 m Ω 0 = c • auxDef_6720 m Ω' 0 ↔
    ∀ l, matrixComplexDef_110 Ω ((m : ℝ)⁻¹ • aux_sym_1429 l) = c * matrixComplexDef_110 Ω'
      ((m : ℝ)⁻¹ • aux_sym_1429 l) := by
  have := NeZero.mk h0
  have e : ∀ W b, auxDef_6720 m W 0 b = matrixComplexDef_110 W (auxDef_9866 (n := n) b) :=
    fun W b => by simp [auxDef_6720, aux_decl_655, auxDef_850, aux_eq_lem_15405]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, aux_eq_lem_14743, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show auxDef_12637 (0 : auxDef_246 n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.complex_eq_lem_72 l') (auxDef_9866 r)
  have k₃ := congrFun (h'.complex_eq_lem_72 l') (auxDef_9866 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, aux_eq_lem_5877, aux_eq_lem_14980, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← aux_eq_lem_14743]
  simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (ne_zero_of_complex_lem_14 _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end aux_sym_4781.AuxNs5210

namespace aux_sym_4781.AuxNs5210

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : auxDef_5114 n → ℂ} {m : ℕ}

noncomputable def complexSumDef_39 (m : ℕ) (β : auxDef_5114 n) (F : auxDef_5114 n → ℂ) :
    auxDef_5114 n → ℂ :=
  ∑ c : auxDef_246 n m,
    complexExpDef_7 (-2 * auxDef_850 β (aux_sym_1429 (auxDef_12637 c))) • complexDef_20
    (auxDef_12637 c) F

theorem aux_lem_28960 (hm : Even m) (hl : ∀ l,
    aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F = F) {β : auxDef_5114 n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = aux_sym_1429 u) (c c' : (n → ℤ) × (n → ℤ)) :
    complexExpDef_7 (-2 * auxDef_850 β (aux_sym_1429 (c + (m : ℤ) • c'))) • complexDef_20
      (c + (m : ℤ) • c') F =
      complexExpDef_7 (-2 * auxDef_850 β (aux_sym_1429 c)) • complexDef_20 c F := by
  rw [aux_eq_lem_10136 hm hl]
  congr 1
  refine eq_of_complex_lem_233 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_11614, aux_eq_lem_14144,
    ← aux_eq_lem_8181, Int.cast_natCast, hu,
    aux_eq_lem_11825]
  push_cast
  ring

theorem complex_eq_lem_559 [NeZero m] (h : AuxNs628 Ω) (hm : Even m)
    (hF : AuxNs4011 Ω 1 F)
    (hl : ∀ l, aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F = F) {β : auxDef_5114 n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = aux_sym_1429 u) :
      ∃ c : ℂ, complexSumDef_39 m β F = c • aux_decl_655 1 β (matrixComplexDef_110 Ω) := by
  have h₁ : AuxNs4011 Ω 1 (complexSumDef_39 m β F) :=
    Finset.sum_induction _ _ (fun _ _ => AuxNs4011.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.aux_decl_655 h _).smul _).smul _
  have h₂ : ∀ l, aux_decl_655 1 (aux_sym_1429 l) (complexSumDef_39 m β F) =
      complexExpDef_7 (l.1 ⬝ᵥ l.2 : ℤ) • complexExpDef_7 (2 * auxDef_850 β (aux_sym_1429 l)) • complexSumDef_39 m β
        F := by
    intro l
    rw [complexSumDef_39, sum_eq_of_complex_finset_lem_13, ← sum_eq_lem_893 (fun c =>
      complexExpDef_7 (-2 * auxDef_850 β (aux_sym_1429 c)) • complexDef_20 c F)
        (aux_lem_28960 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eq_of_complex_lem_14, eq_of_complex_lem_686, smul_comm,
      smul_smul (complexExpDef_7 (2 * _)), ← eq_of_complex_lem_1045, aux_eq_lem_5877, aux_eq_lem_11614]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.complex_eq_lem_665 (h₁.aux_decl_655 h (-β)) fun l => by
    have e := congrArg (aux_decl_655 1 (-β)) (h₂ l)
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

omit [Fintype n] [DecidableEq n] in
theorem aux_injective_lem_80 : Function.Injective (aux_sym_1429 (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_15643 {c c' : auxDef_246 n m} {l : (n → ℤ) × (n →
    ℤ)} (e : auxDef_12637 c = auxDef_12637 c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end aux_sym_4781.AuxNs5210
