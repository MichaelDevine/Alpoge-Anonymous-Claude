module
public import Proofs.Valuation.ValuationMvpolyMatrixLe4
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries11
public import Proofs.Matrix.MatrixDetSubmoduleIff3
public import Proofs.Topology.ComplexFilterEq2
public import Proofs.NumberField.NumberFieldPlaceIdealEqZero

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace AuxNs3512.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : aux_sym_10380} {p : ℕ}

theorem aux_eq_lem_10568 (τ : ℍ) : ∃ P : aux_sym_2504, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (complexDef_55 τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem aux_eq_lem_3813 (P : aux_sym_2504) : aux_sym_10519 P.τ = P.c₄ ^ 3 := by
  rw [← aux_lem_17339, aux_sym_4549, aux_sym_2504.c₄, div_pow, ← pow_mul, P.aux_sym_8326]

theorem aux_lem_22500 (c : auxDef_3070 τ) (h : aux_sym_9908 X τ τ') : auxDef_3070 τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.aux_lem_18088 (H.aux_sym_7197 h) (H.aux_lem_18088 hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : aux_sym_10380) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem det_eq_of_option_lem (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    aux_sym_9908 (aux_sym_9933 p B) τ (aux_sym_10341 p B τ) ∧ (aux_sym_9933 p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [aux_sym_9933] using hp.pos, ?_⟩, by simp [aux_sym_9933]⟩
    rw [aux_sym_10341, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [aux_sym_9933]
  | some k =>
    refine ⟨⟨by simpa [aux_sym_9933] using hp.pos, ?_⟩, by simp [aux_sym_9933]⟩
    rw [aux_sym_10341, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [aux_sym_9933]
    field_simp

theorem eq_of_det_prime_lem_2 (hp : p.Prime) (h : aux_sym_9908 X τ τ') (d : X.det = p) : ∃ B, aux_sym_10519 (aux_sym_10341 p B τ) = aux_sym_10519 τ' := by
  obtain ⟨γ, x, hx, e⟩ := aux_sym_3002.det_complex_eq_of_matrix_lem_6 X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : aux_sym_10519 (aux_sym_3002.aux_sym_5569 x τ) = aux_sym_10519 τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.aux_sym_3420 _ _).symm
  have := prod_eq_of_prime_complex_lem hp (fun t ↦ aux_sym_10519 t - aux_sym_10519 τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem eq_of_det_prime_lem (hp : p.Prime) (h : aux_sym_9908 X τ τ') (d : X.det = p) (h' : aux_sym_9908 X' τ τ'') (d' : X'.det = p)
    {M : matrixZmodDef_42 p} (e : aux_sym_27 p X' = M * aux_sym_27 p X) : aux_sym_10519 τ'' = aux_sym_10519 τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : aux_sym_27 p (X' * X.adjugate) = 0 := by
    rw [H.aux_sym_6601, H.matrix_eq_lem_332, e, mul_assoc, mul_adjugate, H.aux_sym_615, d]
    simp
  have aux_sym_7014 (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using aux_sym_7014
  have aux_sym_619 : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have aux_sym_2634 : (Matrix.of g).det = 1 := by
    have := congrArg det aux_sym_619
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.aux_lem_18088 h' (H.aux_sym_7197 h)
  rw [aux_sym_619, H.aux_iff_lem_215 p0] at c
  rw [H.aux_eq_lem_15645 c (H.aux_lem_30797 ⟨_, aux_sym_2634⟩ τ')]
  exact ModularForm.aux_sym_3420 _ _

def AuxStruct247 (τ : ℍ) (σ : RingAut ℂ) (M : matrixZmodDef_42 p) : Prop := ∀ X τ', aux_sym_9908 X τ τ' → X.det = p →
  ∃ X' τ'' M', aux_sym_9908 X' τ τ'' ∧ X'.det = p ∧ σ (aux_sym_10519 τ') = aux_sym_10519 τ'' ∧ aux_sym_27 p X' * M = M' * aux_sym_27 p X

theorem aux_lem_631 {σ : RingAut ℂ} {M : matrixZmodDef_42 p} (h : AuxStruct247 τ σ M) (n : ℕ) : AuxStruct247 τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨aux_sym_8729, t1, aux_sym_1090, a1, aux_sym_8407, c1, d1⟩ := h X τ' a b
    obtain ⟨aux_sym_5471, t2, M2, a2, aux_sym_6691, c2, d2⟩ := ih aux_sym_8729 t1 a1 aux_sym_8407
    refine ⟨aux_sym_5471, t2, M2 * aux_sym_1090, a2, aux_sym_6691, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem aux_sym_10528 [Fact p.Prime] (hC : AuxNs39) (hI : detRingHomComplexDef_2) {σ : RingAut ℂ} {P P' : aux_sym_2504} {M : matrixZmodDef_42 p} (c : auxDef_3070 P.τ)
    (e : P'.τ = P.τ) (r : AuxNs297 σ P P' p M) : AuxStruct247 P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := aux_eq_lem_10568 τ'
  obtain ⟨⟨Q', aux_sym_1323, aux_sym_1492⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (aux_lem_22500 c a) aux_sym_1323 aux_sym_1492).2 p p1
  have aux_sym_6258 : σ (aux_sym_10519 Q.τ) = aux_sym_10519 Q'.τ := by rw [aux_eq_lem_3813, aux_eq_lem_3813, map_pow, aux_sym_1323]
  obtain ⟨X', x1, aux_sym_9368, -, aux_sym_9616⟩ := hI σ P Q P' Q' X c a (by rw [aux_eq_lem_3813, aux_eq_lem_3813, map_pow, r.1]) aux_sym_6258
  rw [e] at x1
  rcases aux_sym_9616 p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, aux_sym_9368.trans b, aux_sym_6258, x⟩
  · exact ⟨X', _, -M', x1, aux_sym_9368.trans b, aux_sym_6258, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem aux_sym_5203 {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : aux_sym_7900 w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [aux_sym_7900, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [aux_sym_7900] using h

theorem aux_lem_8885 (j : K) : {w : HeightOneSpectrum (𝓞 K) | aux_sym_7900 w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ aux_sym_5203 h

theorem aux_lem_504 (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-aux_sym_7900 v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [aux_sym_7900]
  · exact AuxNs599.ideal_log_le_of_finset_lem_4 h s

theorem aux_sym_8257 (hW : ∀ w : HeightOneSpectrum (𝓞 K), aux_sym_8790 w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), aux_sym_7900 w j < 0 → aux_sym_7900 w (6 * p : K) = 0 →
      p ≤ -aux_sym_7900 w j ∨ p ≤ -aux_sym_7900 w j') : p * aux_sym_5331 p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (aux_lem_504 j (aux_lem_8885 j).toFinset) (aux_lem_504 j' (aux_lem_8885 j).toFinset))
  rw [aux_sym_5331, aux_decl_264, finsum_eq_sum_of_support_subset _ (s := (aux_lem_8885 j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (aux_sym_8790 w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-aux_sym_7900 w j) 0 + max (-aux_sym_7900 w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-aux_sym_7900 w j) 0 + max (-aux_sym_7900 w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬aux_sym_7900 w j < 0 := by simpa using c
    simp [c'] at hw

theorem aux_eq_lem_149 {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : aux_sym_7900 w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem aux_lem_6988 (hW : AuxNs6595) (hE : Ext) (hC : AuxNs39) (hI : detRingHomComplexDef_2) : AuxNs6116 := by
  intro p hp K _ _ ι τ j h_step_50943 hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := aux_decl_26 p pp
  obtain ⟨aux_sym_4170, -, -, aux_sym_7188⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := aux_sym_7188 ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ aux_sym_8257 (fun w ↦ (aux_sym_4170 w).2) fun w a b ↦ ?_⟩
  · refine (aux_sym_8257 (j' := 0) (fun w ↦ (aux_sym_4170 w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (aux_sym_10519 τ) := hj ▸ e.one_lt_iff_one_lt.2 (aux_sym_5203 a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (aux_eq_lem_149 pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, aux_sym_6589⟩ := ne_of_mvpoly_complex_lem_2 odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : matrixZmodDef_42 p, AuxStruct247 τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, aux_sym_10528 hC hI s.cm e' r, eq_of_det_trace_lem_2 odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := aux_decl_327 (O := O) (x := aux_sym_10519 τ) pp Γ
      (Set.finite_range fun B ↦ aux_sym_10519 (aux_sym_10341 p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, aux_sym_9368, aux_sym_9616, -⟩ := h _ _ (det_eq_of_option_lem pp B τ).1 (det_eq_of_option_lem pp B τ).2
        exact aux_sym_9616 ▸ eq_of_det_prime_lem_2 pp x1 aux_sym_9368) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := aux_lem_631 h _ _ _ (det_eq_of_option_lem pp B τ).1 (det_eq_of_option_lem pp B τ).2
        rw [h1, mul_one] at aux_sym_647
        exact aux_sym_9616.trans (eq_of_det_prime_lem pp (det_eq_of_option_lem pp B τ).1 (det_eq_of_option_lem pp B τ).2 x1 aux_sym_9368 aux_sym_647)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact aux_sym_6589 B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -aux_sym_7900 w j := ⟨-WithZero.log (w.valuation K f), by rw [aux_sym_7900]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (aux_sym_10519 τ) := hj ▸ e.one_lt_iff_one_lt.2 (aux_sym_5203 a)
    obtain ⟨B, hB⟩ := eq_of_det_prime_lem_2 pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases aux_sym_8601 d1 d2 hx ((hΨ τ (aux_sym_10519 τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : aux_sym_7900 w j' = p * aux_sym_7900 w j := by simp [aux_sym_7900, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : aux_sym_7900 w j = p * aux_sym_7900 w j' := by simp [aux_sym_7900, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-aux_sym_7900 w j', by rw [h3, mul_neg]⟩)

end
end AuxNs3512.G
