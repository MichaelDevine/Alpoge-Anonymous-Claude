module
public import Proofs.PolynomialRings.GValArtinGaloisEq
public import Proofs.PolynomialRings.GTensorKronecker
public import Proofs.MatrixLinear.HMatrixLinearIff
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart30
public import Proofs.AbelianHeights.WittSubspaceNs102PrimeSpectrumNe

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : MatrixLinearNs2774} {p : ℕ}

theorem abelian_heights_eq_lem_2060 (τ : ℍ) : ∃ P : MatrixLinearNs718, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_74 τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem abelian_heights_eq_lem_732 (P : MatrixLinearNs718) : discrMatrixDef P.τ = P.c₄ ^ 3 := by
  rw [← core_arithmetic_ne_zero_lem_430, zmodDef_170, MatrixLinearNs718.c₄, div_pow, ← pow_mul, P.matrix_linear_eq_lem_10600]

theorem abelian_heights_eq_lem_2166 (c : WithoutComplexMultiplication τ) (h : CoreArithmeticNs3616 X τ τ') : WithoutComplexMultiplication τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.det_eq_lem_206 (H.det_eq_lem_244 h) (H.det_eq_lem_206 hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : MatrixLinearNs2774) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem det_eq_lem_114 (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    CoreArithmeticNs3616 (matrixAbsDef_12 p B) τ (mvpolyPolyAbsDef_84 p B τ) ∧ (matrixAbsDef_12 p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [matrixAbsDef_12] using hp.pos, ?_⟩, by simp [matrixAbsDef_12]⟩
    rw [mvpolyPolyAbsDef_84, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [matrixAbsDef_12]
  | some k =>
    refine ⟨⟨by simpa [matrixAbsDef_12] using hp.pos, ?_⟩, by simp [matrixAbsDef_12]⟩
    rw [mvpolyPolyAbsDef_84, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [matrixAbsDef_12]
    field_simp

theorem abelian_heights_exists_of_det_prime_lem (hp : p.Prime) (h : CoreArithmeticNs3616 X τ τ') (d : X.det = p) : ∃ B, discrMatrixDef (mvpolyPolyAbsDef_84 p B τ) = discrMatrixDef τ' := by
  obtain ⟨γ, x, hx, e⟩ := CoreArithmeticNs1176.matrix_linear_eq_of_matrix_det_lem_88 X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : discrMatrixDef (CoreArithmeticNs1176.coreArithmeticDef_1466 x τ) = discrMatrixDef τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.matrix_mem_lem_76 _ _).symm
  have := prod_mem_of_prime_lem_6 hp (fun t ↦ discrMatrixDef t - discrMatrixDef τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem abelian_heights_eq_of_det_prime_lem (hp : p.Prime) (h : CoreArithmeticNs3616 X τ τ') (d : X.det = p) (h' : CoreArithmeticNs3616 X' τ τ'') (d' : X'.det = p)
    {M : matrixZmodDef_32 p} (e : zmodZmodDef p X' = M * zmodZmodDef p X) : discrMatrixDef τ'' = discrMatrixDef τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : zmodZmodDef p (X' * X.adjugate) = 0 := by
    rw [H.zmod_le_lem_74, H.sum_zmod_le_lem_14, e, mul_assoc, mul_adjugate, H.det_zmod_eq_lem, d]
    simp
  have matrix_linear_mem_lem_1776 (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using matrix_linear_mem_lem_1776
  have matrix_linear_ne_zero_lem_38 : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have matrix_linear_mem_lem_616 : (Matrix.of g).det = 1 := by
    have := congrArg det matrix_linear_ne_zero_lem_38
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.det_eq_lem_206 h' (H.det_eq_lem_244 h)
  rw [matrix_linear_ne_zero_lem_38, H.matrix_linear_iff_lem_126 p0] at c
  rw [H.matrix_linear_eq_zero_lem_1588 c (H.matrix_linear_eq_lem_12986 ⟨_, matrix_linear_mem_lem_616⟩ τ')]
  exact ModularForm.matrix_mem_lem_76 _ _

def ConvexMeasureNs1594 (τ : ℍ) (σ : RingAut ℂ) (M : matrixZmodDef_32 p) : Prop := ∀ X τ', CoreArithmeticNs3616 X τ τ' → X.det = p →
  ∃ X' τ'' M', CoreArithmeticNs3616 X' τ τ'' ∧ X'.det = p ∧ σ (discrMatrixDef τ') = discrMatrixDef τ'' ∧ zmodZmodDef p X' * M = M' * zmodZmodDef p X

theorem bij_abs_eq_lem {σ : RingAut ℂ} {M : matrixZmodDef_32 p} (h : ConvexMeasureNs1594 τ σ M) (n : ℕ) : ConvexMeasureNs1594 τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨PolynomialRingsNs1846, t1, MatrixLinearNs328, a1, mvpoly_poly_eq_lem_1986, c1, d1⟩ := h X τ' a b
    obtain ⟨PolynomialRingsNs1210, t2, M2, a2, polynomial_rings_eq_lem_4406, c2, d2⟩ := ih PolynomialRingsNs1846 t1 a1 mvpoly_poly_eq_lem_1986
    refine ⟨PolynomialRingsNs1210, t2, M2 * MatrixLinearNs328, a2, polynomial_rings_eq_lem_4406, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem core_arithmetic_eq_lem_24658 [Fact p.Prime] (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22) {σ : RingAut ℂ} {P P' : MatrixLinearNs718} {M : matrixZmodDef_32 p} (c : WithoutComplexMultiplication P.τ)
    (e : P'.τ = P.τ) (r : MatrixLinearNs100 σ P P' p M) : ConvexMeasureNs1594 P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := abelian_heights_eq_lem_2060 τ'
  obtain ⟨⟨Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (abelian_heights_eq_lem_2166 c a) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182).2 p p1
  have matrixLinearDef_888 : σ (discrMatrixDef Q.τ) = discrMatrixDef Q'.τ := by rw [abelian_heights_eq_lem_732, abelian_heights_eq_lem_732, map_pow, witt_subspace_eq_lem_336]
  obtain ⟨X', x1, core_arithmetic_le_lem_5742, -, core_arithmetic_le_lem_5916⟩ := hI σ P Q P' Q' X c a (by rw [abelian_heights_eq_lem_732, abelian_heights_eq_lem_732, map_pow, r.1]) matrixLinearDef_888
  rw [e] at x1
  rcases core_arithmetic_le_lem_5916 p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, core_arithmetic_le_lem_5742.trans b, matrixLinearDef_888, x⟩
  · exact ⟨X', _, -M', x1, core_arithmetic_le_lem_5742.trans b, matrixLinearDef_888, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem val_ne_zero_of_prime_spectrum_lem_2 {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : valPrimeSpectrumDef_6 w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [valPrimeSpectrumDef_6, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [valPrimeSpectrumDef_6] using h

theorem abs_eq_zero_lem_108 (j : K) : {w : HeightOneSpectrum (𝓞 K) | valPrimeSpectrumDef_6 w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ val_ne_zero_of_prime_spectrum_lem_2 h

theorem log_card_sum_le_lem_2 (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-valPrimeSpectrumDef_6 v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [valPrimeSpectrumDef_6]
  · exact WittSubspaceNs102.log_height_ideal_norm_le_of_prime_spectrum_lem h s

theorem core_arithmetic_prop_lem_2896 (hW : ∀ w : HeightOneSpectrum (𝓞 K), primeSpectrumIdealPrimeSpectrumDef_10 w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), valPrimeSpectrumDef_6 w j < 0 → valPrimeSpectrumDef_6 w (6 * p : K) = 0 →
      p ≤ -valPrimeSpectrumDef_6 w j ∨ p ≤ -valPrimeSpectrumDef_6 w j') : p * matrix_linear_eq_of_mvpoly_poly_lem_274 p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (log_card_sum_le_lem_2 j (abs_eq_zero_lem_108 j).toFinset) (log_card_sum_le_lem_2 j' (abs_eq_zero_lem_108 j).toFinset))
  rw [matrix_linear_eq_of_mvpoly_poly_lem_274, card_le_lem_14, finsum_eq_sum_of_support_subset _ (s := (abs_eq_zero_lem_108 j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (primeSpectrumIdealPrimeSpectrumDef_10 w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-valPrimeSpectrumDef_6 w j) 0 + max (-valPrimeSpectrumDef_6 w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-valPrimeSpectrumDef_6 w j) 0 + max (-valPrimeSpectrumDef_6 w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬valPrimeSpectrumDef_6 w j < 0 := by simpa using c
    simp [c'] at hw

theorem val_eq_lem_6 {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : valPrimeSpectrumDef_6 w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem mvpoly_poly_sum_prop_lem_2 (hW : TensorLiouvilleNs200) (hE : Ext) (hC : ArtinGaloisNs4) (hI : IsDetExistsPred22) : ArtinGaloisNs2818 := by
  intro p hp K _ _ ι τ j h_le_hyp_14094 hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := val_exists_lem p pp
  obtain ⟨CoreArithmeticNs1616, -, -, PolynomialRingsNs1568⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := PolynomialRingsNs1568 ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ core_arithmetic_prop_lem_2896 (fun w ↦ (CoreArithmeticNs1616 w).2) fun w a b ↦ ?_⟩
  · refine (core_arithmetic_prop_lem_2896 (j' := 0) (fun w ↦ (CoreArithmeticNs1616 w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (discrMatrixDef τ) := hj ▸ e.one_lt_iff_one_lt.2 (val_ne_zero_of_prime_spectrum_lem_2 a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (val_eq_lem_6 pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, core_arithmetic_eq_lem_15176⟩ := val_exists_of_mvpoly_poly_lem_2 odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : matrixZmodDef_32 p, ConvexMeasureNs1594 τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, core_arithmetic_eq_lem_24658 hC hI s.cm e' r, polynomial_rings_eq_of_det_prime_lem odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := zmodZmodDef_10 (O := O) (x := discrMatrixDef τ) pp Γ
      (Set.finite_range fun B ↦ discrMatrixDef (mvpolyPolyAbsDef_84 p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, -⟩ := h _ _ (det_eq_lem_114 pp B τ).1 (det_eq_lem_114 pp B τ).2
        exact core_arithmetic_le_lem_5916 ▸ abelian_heights_exists_of_det_prime_lem pp x1 core_arithmetic_le_lem_5742) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := bij_abs_eq_lem h _ _ _ (det_eq_lem_114 pp B τ).1 (det_eq_lem_114 pp B τ).2
        rw [h1, mul_one] at core_arithmetic_le_lem_306
        exact core_arithmetic_le_lem_5916.trans (abelian_heights_eq_of_det_prime_lem pp (det_eq_lem_114 pp B τ).1 (det_eq_lem_114 pp B τ).2 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_306)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact core_arithmetic_eq_lem_15176 B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -valPrimeSpectrumDef_6 w j := ⟨-WithZero.log (w.valuation K f), by rw [valPrimeSpectrumDef_6]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (discrMatrixDef τ) := hj ▸ e.one_lt_iff_one_lt.2 (val_ne_zero_of_prime_spectrum_lem_2 a)
    obtain ⟨B, hB⟩ := abelian_heights_exists_of_det_prime_lem pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 d1 d2 hx ((hΨ τ (discrMatrixDef τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : valPrimeSpectrumDef_6 w j' = p * valPrimeSpectrumDef_6 w j := by simp [valPrimeSpectrumDef_6, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : valPrimeSpectrumDef_6 w j = p * valPrimeSpectrumDef_6 w j' := by simp [valPrimeSpectrumDef_6, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-valPrimeSpectrumDef_6 w j', by rw [h3, mul_neg]⟩)

end
end AbelianHeightsNs304.G
