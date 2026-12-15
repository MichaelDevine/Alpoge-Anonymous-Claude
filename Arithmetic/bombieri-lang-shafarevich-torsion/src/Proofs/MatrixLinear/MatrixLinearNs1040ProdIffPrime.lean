import Proofs.MatrixLinear.MatrixLinearNs1040SumEq358
import Proofs.MatrixLinear.MatrixLinearNs1040LocalRingIdeal32
import Proofs.PolynomialRings.MatrixLinearNs1040MvpolyPolyEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ArtinGaloisNs80 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem prod_iff_of_prime_lem_2 {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)}
    (ψ : primeDef_240 Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.artin_galois_eq_lem_7100 b₀ ≤ Y.artin_galois_eq_lem_7100 b)
    (hloc : IsMvpolyPolyPropPred60 Y₀ Y g d b₀ b q z a l) :
    matrixLinearDef_568 ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', matrixLinearDef_568 ψ (mvpolyPolyDef_1342 Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, h_step_hyp_32382, h_step_hyp_47140⟩ := hloc
  have h_prod_mem_hyp_2 : (∏ i, z i ^ a i) / mvpolyPolyDef_1342 Y₀ g d b₀ l ∈ Y.localRing b q := h_step_hyp_32382
  have h_step_hyp_25808 : ∀ l', mvpolyPolyDef_1342 Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.localRing b q := h_step_hyp_47140
  have hmem : ∀ l', mvpolyPolyDef_1342 Y₀ g d b₀ l' ∈ Y.localRing b q :=
    fun l' => schemes_curves_mem_of_prime_lem_6 Y b q (schemes_curves_mem_of_mvpoly_poly_lem_22 hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.localRing b q :=
    prod_mem_lem_380 _ fun i _ => matrix_linear_mem_lem_1480 (hz i).1 (a i)
  have nat_deg_lt_fld_2 : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have h_ne_zero_hyp_436 : mvpolyPolyDef_1342 Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / mvpolyPolyDef_1342 Y₀ g d b₀ l * mvpolyPolyDef_1342 Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ h_ne_zero_hyp_436).symm
    rw [he, matrix_linear_eq_lem_10146 ψ h_prod_mem_hyp_2 (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : mvpolyPolyDef_1342 Y₀ g d b₀ l' = mvpolyPolyDef_1342 Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ nat_deg_lt_fld_2).symm
    rw [he, matrix_linear_eq_lem_10146 ψ (h_step_hyp_25808 l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem matrix_exists_of_mvpoly_poly_lem_2 [Algebra k ℂ] [CharZero k] (hS : MatrixLinearNs708 Y₀ Y g d n b₀)
    (D : CoreArithmeticNs244 Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := mvpoly_poly_eq_lem_2298 Y hy hb
  have det_exists_lem_30 : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.artin_galois_eq_lem_7100 b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, h_step_hyp_41578, h_ideal_le_hyp_12⟩ := Ideal.exists_le_maximal _ det_exists_lem_30
  let q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b) := ⟨I, h_step_hyp_41578.isPrime⟩
  obtain ⟨ψ, hψ⟩ := polynomial_rings_eq_of_ideal_prime_lem_16 Y φ q h_ideal_le_hyp_12
  obtain ⟨z, a, l₀, hloc⟩ := hS.mvpoly_poly_exists_of_ideal_prime_lem_4 b q h_step_hyp_41578
  obtain ⟨AbelianHeightsNs490, v, hDz, prop_fld_2140, core_arithmetic_eq_lem_15176, -, ht, hreg⟩ :=
    matrix_linear_exists_lem_1378 hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b := ht
  have h_step_hyp_34394 : ∀ w ∈ submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRing b q := hreg
  have hz : ∀ i, z i ∈ Y.localRing b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.artin_galois_eq_lem_7100 b, t ∉ q.asIdeal → matrixLinearDef_568 ψ t ≠ 0 := by
    intro t polynomial_rings_le_lem_1402 h
    rw [matrix_linear_eq_lem_5822 ψ hψ] at h
    exact polynomial_rings_le_lem_1402 (h_ideal_le_hyp_12 (RingHom.mem_ker.mpr h))
  have matrix_linear_exists_lem_288 : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * matrixLinearDef_568 ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1106 Y hb hφ hF ⟨_, schemes_curves_mem_of_mvpoly_poly_lem_10 Y b hF⟩ rfl,
      ← matrix_linear_eq_lem_5822 ψ hψ]
  have h_eq_hyp_4880 : ∀ l, matrixLinearDef_568 ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := matrix_linear_eq_lem_5822 ψ hψ ⟨_, submodule_abs_mem_lem_46 Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := matrix_linear_mem_lem_876 D b h_step_hyp_34394
  have hQ := matrix_linear_mem_lem_284 D b ht'
  have hG := matrix_linear_mem_lem_2710 b ht'
  choose h_step_hyp_60490 h_step_hyp_16722 contDef_18 h_finrank_lt_hyp_32 using sum_eq_of_ideal_lem D b ht'
  obtain ⟨submoduleDef_244, h_norm_le_hyp_128, hR⟩ := sum_eq_of_ideal_lem_8 D b h_step_hyp_34394
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => matrixLinearDef_568 ψ (v.repr (matrixLinearDef_362 D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => matrixLinearDef_568 ψ (matrixLinearDef_1092 D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => matrixLinearDef_568 ψ (primeDef_18 (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => matrixLinearDef_568 ψ (contDef_18 m i) / matrixLinearDef_568 ψ (h_step_hyp_60490 m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => matrixLinearDef_568 ψ (rR m c) / matrixLinearDef_568 ψ submoduleDef_244
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (matrixLinearDef_568 ψ) (h_finrank_lt_hyp_32 m m')
    rw [sum_mem_lem_1680 ψ _ fun i _ =>
      matrix_linear_mem_lem_2468 (schemes_curves_mem_of_prime_lem_6 Y b q (contDef_18 m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, matrixLinearDef_568 ψ ((contDef_18 m i : K) * v.repr (matrixLinearDef_362 D b i) m')) /
        matrixLinearDef_568 ψ (h_step_hyp_60490 m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [matrix_linear_eq_lem_10146 ψ (schemes_curves_mem_of_prime_lem_6 Y b q (contDef_18 m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (h_step_hyp_16722 m))
    · rw [sum_eq_zero_lem_230, zero_div]
  · ext m' m
    have h1 := congrArg (matrixLinearDef_568 ψ) (hrR m m')
    rw [sum_mem_lem_1680 ψ _ fun c _ =>
      matrix_linear_mem_lem_2468 (schemes_curves_mem_of_prime_lem_6 Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, matrixLinearDef_568 ψ ((rR m c : K) * matrixLinearDef_1092 D b c (v m'))) /
        matrixLinearDef_568 ψ submoduleDef_244 := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [matrix_linear_eq_lem_10146 ψ (schemes_curves_mem_of_prime_lem_6 Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ h_norm_le_hyp_128)
    · rw [sum_eq_zero_lem_230, zero_div]
  · intro i l
    rw [matrix_linear_exists_lem_288 _ _ (D.prop_fld_148 i l), sum_eq_lem_256 D b i l (v := v),
      sum_mem_lem_1680 ψ _ fun m _ => matrix_linear_mem_lem_2468 (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => matrix_linear_eq_lem_10146 ψ (hP i m) (hG m l)
  · intro i c
    rw [matrix_linear_exists_lem_288 _ _ (D.prop_fld_2088 i c), sum_eq_lem_154 D b i c (v := v),
      sum_mem_lem_1680 ψ _ fun m _ => matrix_linear_mem_lem_2468 (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => matrix_linear_eq_lem_10146 ψ (hP i m) (hQ c m)
  · intro c
    rw [matrix_linear_exists_lem_288 _ _ (D.prop_fld_74 c), matrix_linear_eq_lem_894 D b core_arithmetic_eq_lem_15176 c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [matrix_linear_eq_lem_10466 b core_arithmetic_eq_lem_15176 l, h_eq_hyp_4880]
  · have hζ : ∀ j, logDef_18 z a j ∈ Y.localRing b q := by
      intro j
      unfold logDef_18
      split_ifs
      · exact hz j
      · exact matrix_linear_mem_lem_102
    have artin_galois_le_lem_3434 : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => matrixLinearDef_568 ψ (logDef_18 z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => matrixLinearDef_568 ψ (AbelianHeightsNs490 j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [matrix_linear_eq_lem_10466 b core_arithmetic_eq_lem_15176 l, h_eq_hyp_4880]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [matrix_linear_eq_lem_4788 b core_arithmetic_eq_lem_15176 j l, matrix_linear_eq_lem_10146 ψ (hζ j)
          (prop_fld_2140 j _ (schemes_curves_mem_of_prime_lem_6 Y b q (submodule_abs_mem_lem_46 Y b l)))]
    have h_lin_indep_hyp_28 : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => matrixLinearDef_568 ψ (AbelianHeightsNs490 j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      lin_indep_prop_lem_10 b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, sum_eq_zero_lem_230])
        (lin_indep_eq_of_ideal_lem_6 ψ hunit hDz prop_fld_2140 hz)
    rw [artin_galois_le_lem_3434, lin_indep_iff_lem_8 h_lin_indep_hyp_28, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := prod_iff_lem_14 ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have supp_coeff_le_of_mvpoly_poly_lem_80 := prod_iff_of_prime_lem_2 ψ hS.homogeneous (hS.artin_galois_le_lem_702 b) hloc
    simp only [ne_eq] at supp_coeff_le_of_mvpoly_poly_lem_80
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * matrixLinearDef_568 ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => matrix_linear_exists_lem_288 _ _ (D.prop_fld_2096 L)
    have h_eq_hyp_9734 : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.prop_fld_1806, smul_eq_mul, div_eq_inv_mul]
    have h_mem_hyp_2074 : submoduleMvpolyPolyDef_6 Y₀ Y g d (b₀ b) b = Submodule.span (Y.artin_galois_eq_lem_7100 b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.prop_fld_1502 b, h_eq_hyp_9734]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : mvpolyPolyDef_1342 Y₀ g d (b₀ b) l' ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [h_mem_hyp_2074] at hmem
      refine matrix_linear_eq_zero_of_submodule_lem_40 ψ (fun L => schemes_curves_mem_of_mvpoly_poly_lem_10 Y b (D.prop_fld_2096 L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ submoduleMvpolyPolyDef_6 Y₀ Y g d (b₀ b) b := by
        rw [h_mem_hyp_2074]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, matrix_linear_eq_zero_of_submodule_lem_40 ψ
        (fun l' => schemes_curves_mem_of_mvpoly_poly_lem_22 hS.homogeneous (hS.artin_galois_le_lem_702 b) l') hcon hmem, mul_zero]

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
