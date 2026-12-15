import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeNormExistsPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs414Part2

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Filter Topology

def IsPrimeExistsPred52 : Prop :=
  ∀ g ≠ 0, ∃ (K : schemesCurvesDef_174) (_ : NumberField K) (A : SchemesCurvesStruct128 K) (w : primeSpectrumDef_50 K),
  schemesCurvesDef_674 A = g ∧ ¬ IsSchemesCurvesPropPred20 A w

open Cardinal in
private theorem matrix_linear_le_of_prime_lem_12 (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have le : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans_eq (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (mk_complex.trans
    (le_antisymm ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)) ?_)))
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le le aleph0_le_continuum)

variable {τ : ℂ} (j : ℂ →+* PadicAlgCl 3)

private theorem norm_eq_lem_442 (r : ℚ) : ‖j (wittSubspaceDef_304 r)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * r.den) (by positivity)).1 ?_
  rw [← norm_pow, ← map_pow, ← zpow_natCast, ← matrix_exists_lem_98, core_arithmetic_eq_lem_5658 (t := 0) r.num,
    matrix_linear_ne_zero_lem_794, map_one, norm_one]
  rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]
  push_cast
  ring

noncomputable def IsSumNeZeroPred36 (τ : ℂ) (r : ℕ) (m n : ℤ) : ℂ :=
  matrixDef_518 (diagonal fun _ : Unit => τ) (fun _ => m / (2 * r), fun _ => n / (2 * r))

theorem sum_mem_lem_522 (h : 0 < τ.im) (ne : ∀ s t, det_eq_lem_278 s t ≠ det_eq_lem_278 1 1 →
    matrixDef_832 s t τ ≠ 0) (x : MatrixStruct42 Unit) :
    4 * matrixDef_518 (diagonal fun _ => τ) ((1 / 2 : ℝ) • x) ^ 4 = ∑ b ∈ [(0, 0), (0, 1),
      (1, 0)].toFinset, matrixDef_832 b.1 b.2 τ ^ 3 *
      (core_arithmetic_nonempty_lem 2 (diagonal fun _ => τ) x (det_eq_lem_278 b.1 b.2) + core_arithmetic_nonempty_lem 2 (diagonal fun _ =>
        τ) (-x) (det_eq_lem_278 b.1 b.2)) := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := artin_galois_eq_zero_lem_288 h
  obtain ⟨c, hc, hc'⟩ := core_arithmetic_prop_of_card_sum_lem h₁
  have sum : ∀ f : CoreArithmeticStruct10 Unit 2 → ℂ, ∑ b,
    f b = f (det_eq_lem_278 0 0) + f (det_eq_lem_278 0 1) + (f (det_eq_lem_278 1 0) + f (det_eq_lem_278 1 1)) := fun f => by
    rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have p : wittSubspaceDef_304 1 = -1 := by simpa using core_arithmetic_eq_lem_17550 1
  have m : wittSubspaceDef_304 (-1) = -1 := by simpa using core_arithmetic_eq_lem_17550 (-1)
  have k : ∀ s t, det_eq_lem_278 s t ≠ det_eq_lem_278 1 1 → c (det_eq_lem_278 s t) = 2 * matrixDef_832 s t τ ^ 3 := fun s t o => by
    have := hc' (det_eq_lem_278 s t)
    simp only [sum, ← matrixDef_832.eq_1, e₁] at this
    refine mul_right_cancel₀ (ne s t o) (this.trans ?_)
    fin_cases s <;> fin_cases t <;> simp [wittSubspaceDef_82, det_eq_lem_278, matrixDef_680, wittSubspaceDef_170,
      coreArithmeticDef_2590, dotProduct, matrix_linear_ne_zero_lem_794, p, m] at o ⊢
    exacts [by linear_combination -e₂, by linear_combination e₂, by linear_combination e₂]
  have a := hc x
  have b := hc (-x)
  rw [smul_neg, complex_analytic_eq_lem_130] at b
  rw [sum, k 0 0 (by decide), k 0 1 (by decide), k 1 0 (by decide)] at a b
  rw [artin_galois_eq_of_matrix_lem_26 h₁] at b
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unique] at a b
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map, List.sum_cons, List.sum_nil]
  push_cast at a b
  linear_combination (a + b) / 2

theorem norm_le_lem_226 (h : 0 < τ.im) (n₁ : matrixDef_832 1 0 τ ≠ 0) (small : ‖j (matrixDef_832 1 0 τ)‖ < ‖j
    (matrixDef_832 0 0 τ)‖) (k : ℕ)
    (m n : ℤ) : ‖j (IsSumNeZeroPred36 τ (2 ^ k) m n)‖ ≤ ‖j (matrixDef_832 0 0 τ)‖ ∧
      (Odd m → ‖j (IsSumNeZeroPred36 τ (2 ^ k) m n)‖ < ‖j (matrixDef_832 0 0 τ)‖) := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := artin_galois_eq_zero_lem_288 h
  have pos := (norm_nonneg _).trans_lt small
  have eq : ‖j (matrixDef_832 0 1 τ)‖ = ‖j (matrixDef_832 0 0 τ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) pos.le four_ne_zero).1 (by
    rw [← norm_pow, ← norm_pow]
    refine Place.norm_sum_le_lem_116 ?_
    rw [← map_pow, ← map_pow, ← map_sub, sub_eq_of_eq_add e₂, map_pow, map_pow, norm_pow, norm_pow]
    gcongr)
  induction k generalizing m n with
  | zero =>
    obtain ⟨s, a, rfl⟩ : ∃ (s : Fin 2) (a : ℤ), m = s + 2 * a :=
      ⟨⟨(m % 2).toNat, by omega⟩, m / 2, by simp; omega⟩
    obtain ⟨t, b, rfl⟩ : ∃ (t : Fin 2) (b : ℤ), n = t + 2 * b :=
      ⟨⟨(n % 2).toNat, by omega⟩, n / 2, by simp; omega⟩
    have e : IsSumNeZeroPred36 τ (2 ^ 0) (s + 2 * a) (t + 2 * b) = wittSubspaceDef_304
      (a * b - (a * (t : ℕ) - b * (s : ℕ)) / 2 : ℚ) * matrixDef_832 s t τ := by
      rw [IsSumNeZeroPred36, show (_, _) = matrixDef_680 (det_eq_lem_278 s t) + wittSubspaceDef_170 (fun _ => a,
        fun _ => b) by
        ext <;> simp [matrixDef_680, det_eq_lem_278, wittSubspaceDef_170] <;> ring,
          complex_analytic_eq_lem_534 h₁, ← core_arithmetic_eq_lem_17550, ← matrix_linear_eq_lem_13108, matrixDef_832]
      congr 2
      simp [wittSubspaceDef_82, matrixDef_680, det_eq_lem_278, wittSubspaceDef_170, dotProduct]
      ring
    rw [e, map_mul, norm_mul, norm_eq_lem_442, one_mul]
    fin_cases s <;> fin_cases t <;> simp [eq, e₁, small, small.le, pos, pos.le]
  | succ k ih =>
    have two : (2 : ℝ) ^ k ≠ 0 := by positivity
    have value : ∀ (m n : ℤ) s t, ‖j (core_arithmetic_nonempty_lem 2 (diagonal fun _ => τ) (fun _ => m / (2 * 2 ^ k),
      fun _ => n / (2 * 2 ^ k))
        (det_eq_lem_278 s t))‖ = ‖j (IsSumNeZeroPred36 τ (2 ^ k) (m + (s : ℕ) * 2 ^ k) (n + (t : ℕ) * 2 ^ k))‖ :=
          fun m n s t => by
      rw [witt_subspace_eq_lem_3402 h₁, complex_analytic_prop_lem_48, map_mul, norm_mul, IsSumNeZeroPred36]
      convert one_mul _ using 2
      · refine .trans ?_ (norm_eq_lem_442 j (((s : ℕ) * n - (t : ℕ) * m) / (4 * 2 ^ k)))
        congr 3
        simp [wittSubspaceDef_82, matrixDef_680, det_eq_lem_278, dotProduct]
        ring
      · congr 2
        ext <;> simp [matrixDef_680, det_eq_lem_278] <;> field_simp
    have e := congrArg (‖j ·‖) (sum_mem_lem_522 h (by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨fun _ => (map_ne_zero j).1 (norm_pos_iff.1 pos), fun _ =>
        (map_ne_zero j).1 (norm_pos_iff.1 (eq ▸ pos))⟩,
        fun _ => n₁, fun o => (o rfl).elim⟩) (fun _ => m / (2 * 2 ^ k), fun _ => n / (2 * 2 ^ k)))
    have four : ‖(4 : PadicAlgCl 3)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 4)
      (not_lt.1 (mt (AbelianHeightsNs2.norm_iff_lem_4 (n := 4)).1 (by decide)))
    rw [show (1 / 2 : ℝ) • _ = ((fun _ => m / (2 * (2 ^ (k + 1) : ℕ)), fun _ =>
      n / (2 * (2 ^ (k + 1) : ℕ))) : MatrixStruct42 Unit) by
      ext <;> simp <;> ring, ← IsSumNeZeroPred36, show -_ = ((fun _ => (-m : ℤ) / (2 * 2 ^ k), fun _ =>
        (-n : ℤ) / (2 * 2 ^ k)) :
        MatrixStruct42 Unit) by ext <;> simp [neg_div], List.sum_toFinset _ (by decide)] at e
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, map_add, map_mul, map_pow,
      map_ofNat, norm_mul,
      norm_pow, four, one_mul] at e
    have le := fun s t => Place.norm_le_lem_836 ((value m n s t).trans_le (ih _ _).1)
      ((value (-m) (-n) s t).trans_le (ih _ _).1)
    have lt := fun (o : Odd m) t =>
      Place.norm_le_lem_822 ((value m n 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
      ((value (-m) (-n) 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
    refine ⟨le_of_pow_le_pow_left₀ four_ne_zero pos.le (e.trans_le (Place.norm_le_lem_836 ?_
      (Place.norm_le_lem_836 ?_ ?_))),
      fun o => lt_of_pow_lt_pow_left₀ 4 pos.le (e.trans_lt (Place.norm_le_lem_822 ?_
        (Place.norm_le_lem_822 ?_ ?_)))⟩ <;>
      rw [norm_mul, norm_pow, pow_succ _ 3]
    exacts [by gcongr; exact le _ _, by rw [eq]; gcongr; exact le _ _, by gcongr; exact le _ _,
      by gcongr; exact lt o _, by rw [eq]; gcongr; exact lt o _,
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) (le _ _) (by positivity) pos]

theorem norm_ne_zero_lem_70 : ∃ τ : ℂ, 0 < τ.im ∧ IsAlgebraic ℚ (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) ∧
    matrixDef_832 1 0 τ / matrixDef_832 0 0 τ ≠ 0 ∧ ‖j (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ)‖ < 1 := by
  obtain ⟨u, ⟨alg, u₀⟩, hu⟩ :=
    (abs_eq_lem_1194.sdiff_finite (Set.finite_singleton 0)).inter_nhds_nonempty
    (interior_mem_nhds.2 abs_lt_lem_264)
  have t₁ := (tendsto_const_nhds (x := u)).div ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (x := (3⁻¹ : ℂ))
    (by norm_num)).const_add 1) (by simp)
  have t₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((AbelianHeightsNs2.norm_iff_lem_4 (p := 3) (n := 3)).2 dvd_rfl))
  have t₃ := ((t₂.const_mul (j u)).div (t₂.add_const 1) (by simp)).norm
  rw [add_zero, div_one] at t₁
  obtain ⟨m, ⟨τ, h, e⟩, lt⟩ := ((t₁.eventually (mem_interior_iff_mem_nhds.1 hu)).and
    (t₃.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp)))).exists
  have ne : ((3 ^ m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  replace e : matrixDef_832 1 0 τ / matrixDef_832 0 0 τ = u * (3 ^ m : ℕ) / (3 ^ m + 1 : ℕ) := e.trans (by
    push_cast at ne ⊢
    simp only [Pi.div_apply, inv_pow]
    field_simp)
  refine ⟨τ, h, ?_⟩
  rw [e]
  exact ⟨(alg.mul (isAlgebraic_natCast _)).mul (isAlgebraic_natCast _).inv,
    div_ne_zero (mul_ne_zero u₀ (by simp)) ne, by simpa [map_ofNat] using lt⟩

theorem matrix_linear_exists_of_matrix_lem_48 {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω)
    (key : ∀ M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L),
        z.Ω = Ω) (e : artinGaloisDef_782 →+* ℂ) :
    ∃ (K : schemesCurvesDef_174) (_ : NumberField K) (A : SchemesCurvesStruct128 K) (F : SchemesCurvesNs684 A e g),
      CombinatoricsGraphNs90 F.exp.ker Ω 1 := by
  obtain ⟨Λ, hΛ, k⟩ := witt_subspace_iff_lem_132 h
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have tor : SchemesCurvesNs270 e Λ (matrixDef_642 4 _) :=
    ⟨k.diff, k.ne, k.inj, k.core_arithmetic_eq_lem_19028, k.matrix_linear_exists_lem_198, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, witt_subspace_iff_lem_134] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ :=
      abelian_heights_eq_lem_2260 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => PolynomialRingsNs24.matrix_linear_exists_lem_1038 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : core_arithmetic_eq_lem_118 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show core_arithmetic_nonempty_lem 4 _ _ = combinatoricsGraphDef_348 4 _ a from funext fun b =>
      witt_subspace_eq_lem_3402 h _ b, h.complex_analytic_eq_lem_366,
      ← eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := matrix_linear_exists_lem_780 tor
  obtain rfl : schemesCurvesDef_674 ⟨A.X, A.grp, A.proper, A.integral⟩ = g :=
    (hu.finrank_eq_lem_102 tor).trans (by simp)
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨A.X, A.grp, A.proper, A.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.schemes_curves_eq_lem_3046 tor (w := F.exp) ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  have mem : ∀ v, LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v ∈ F.exp.ker ↔ v ∈ matrixMatrixDef_12 Ω :=
    fun v => by
    obtain ⟨a, rfl⟩ := P.surjective v
    have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = P (wittSubspaceDef_170 (m ∘ .inl,
      m ∘ .inr)) := fun m => by
      rw [hP, fromCols_mulVec, one_mulVec]
      rfl
    rw [← hP] at hΛ
    rw [LinearMap.toMatrix'_mulVec]
    exact (Eq.congr_left ((hT _).trans (congrArg u (T.apply_symm_apply _)))).trans
      ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (witt_subspace_iff_lem_134.trans
        ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e₁ (Sum.elim l.1 l.2)).trans (congrArg P hl).symm⟩,
          fun ⟨m, hm⟩ => ⟨_, P.injective (hm.symm.trans (e₁ m))⟩⟩)))
  refine ⟨K, ‹_›, _, F, h, _, ?_, fun z => (mem z).1, fun z hz => nsmul_mem ((mem z).2 hz) 1⟩
  rw [LinearMap.det_toMatrix']
  exact T.symm.toLinearEquiv.isUnit_det'.ne_zero

theorem matrix_linear_eq_lem_11506 : IsPrimeExistsPred52 := by
  intro g g₀
  obtain ⟨j⟩ := (matrix_linear_le_of_prime_lem_12 3).map RingEquiv.toRingHom
  obtain ⟨τ, h, alg, u₀, small⟩ := norm_ne_zero_lem_70 j
  have key := fun M => ArtinGaloisStruct292 h alg (fun e => by
    have := congrArg (‖j ·‖) (mul_right_cancel₀ u₀ (((pow_succ _ 4).symm.trans e).trans
      (one_mul _).symm))
    simp only [map_pow, norm_pow, map_one, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) small four_ne_zero).ne this) g (M := M)
  obtain ⟨n₁, n₀⟩ := div_ne_zero_iff.1 u₀
  rw [map_div₀, norm_div, div_lt_one (norm_pos_iff.2 ((map_ne_zero j).2 n₀))] at small
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : artinGaloisDef_782 →+* ℂ := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ)
  obtain ⟨K, _, A, F, cover⟩ := matrix_linear_exists_of_matrix_lem_48 (polynomial_rings_eq_lem_6646 h) key e
  obtain ⟨L, _, _, z, hz⟩ := key 8 (by decide) (by decide)
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  choose y hy using fun b => PolynomialRingsNs24.matrix_linear_exists_lem_1038 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z.y b)).algHom z.i.toRatAlgHom)
  rw [hz, show z.i ∘ z.y = e ∘ y from funext fun b => (hy b).symm] at hκ
  let E : IsWittSubspaceExistsPred246 (Place.primeSpectrumIdealDef_10 ((j.comp e).comp (algebraMap K _))) :=
    ⟨3, j.comp e, fun _ => Iff.rfl⟩
  refine ⟨K, ‹_›, A, Place.primeSpectrumIdealDef_10 ((j.comp e).comp (algebraMap K _)), F.dim_eq,
    fun good => ?_⟩
  obtain ⟨b, t, hb, b₀, le⟩ := ((F.core_arithmetic_iff_lem_70 one_ne_zero cover ⟨κ, inf_place_fld_8, hκ⟩
    (mt (val_iff_lem_74 E 2).1 (show ¬ 3 ∣ 2 by decide))).1 good E).1 0 (1, 0)
  obtain ⟨c, c₀, hc⟩ := prod_eq_lem_236 (ν := Fin g) h
  have value : ∀ b : CoreArithmeticStruct10 (Fin g) 8, ‖j κ‖ * ‖E.e (y b)‖ =
      ‖j c‖ * ∏ i, ‖j (IsSumNeZeroPred36 τ (2 ^ 2) ((coreArithmeticDef_2590 b).1 i) ((coreArithmeticDef_2590 b).2 i))‖ :=
        fun b => by
    rw [← norm_mul, ← norm_prod, ← norm_mul, ← map_prod, ← map_mul]
    refine congrArg (‖·‖) ((map_mul j _ _).symm.trans (congrArg j ((congrFun hκ b).symm.trans
      ((hc _).trans ?_))))
    norm_num [IsSumNeZeroPred36, matrixDef_680, coreArithmeticDef_2590]
  replace le := mul_le_mul_of_nonneg_left le (norm_nonneg (j κ))
  have ne := mul_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero j).2 inf_place_fld_8)) (norm_ne_zero_iff.2
    ((map_ne_zero E.e).2 b₀))
  rw [value] at ne
  rw [value, value, mul_le_mul_iff_right₀ (norm_pos_iff.2 ((map_ne_zero j).2 c₀))] at le
  refine le.not_gt (Finset.prod_lt_prod_of_nonempty₀ (fun i hi => (norm_nonneg _).lt_of_ne'
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) i hi)) (fun i _ => ?_) ⟨⟨0, g₀.bot_lt⟩,
      Finset.mem_univ _⟩)
  refine ((norm_le_lem_226 j h n₁ small 2 _ _).2 ⟨t.1 i, by
    rw [hb]; simp [coreArithmeticDef_2590, add_comm]⟩).trans_eq ?_
  simp [IsSumNeZeroPred36, matrixDef_832, det_eq_lem_278, matrixDef_680, coreArithmeticDef_2590]

end CoreArithmeticNs2522
