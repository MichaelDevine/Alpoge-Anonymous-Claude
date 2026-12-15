import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves368

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module

open Polynomial IntermediateField in
private theorem galois_finrank_exists_lem_6 (F : AlgClosureLoc10) [NumberField F] :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ AlgebraicNumbers)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet AlgebraicNumbers)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ AlgebraicNumbers)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet AlgebraicNumbers), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ AlgebraicNumbers)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ CoreArithmeticNs2664 A e}

theorem artin_galois_eq_of_galois_finrank_lem (t : SchemesCurvesNs116 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0) (N₀ : N ≠ 0) (h_dvd_hyp_98 : 8 ∣ N) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        val_lt_lem_128 A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a) = t • core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, abs_lt_lem_418, rfl, hπ⟩ := schemes_curves_exists_of_matrix_lem_2 t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A T₀
  obtain ⟨L₁, _, le₁, logDef_28, h_step_hyp_52016⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    (DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)) fin (PolynomialRingsNs410.sumDef_10 _ A _ T₀).2.le (PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin)
  obtain ⟨L₂, _, le₂, root, logDef_44, -⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← matrix_exists_lem_124,
      PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) 1 (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem]))
  obtain ⟨L, _, _, h_step_hyp_32924, h_step_hyp_62380⟩ := galois_finrank_exists_lem_6 L₂
  rw [t.dim] at logDef_28
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_step_hyp_32924), h_step_hyp_62380.trans (Nat.factorial_le
    (logDef_44.trans (Nat.mul_le_mul_right _ logDef_28))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_5200 e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_step_hyp_32924 m)))
  have inj := SchemesCurvesNs36.inj_prop_lem_106 A (i := algebraMap K AlgebraicNumbers) e rfl
  have act (Q : SchemesCurvesNs36.CoreArithmeticNs1034 A) : val_lt_lem_128 A hσ (SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl Q) = SchemesCurvesNs36.ArtinGaloisNs1088.map A e rfl (γ • Q) :=
    (SchemesCurvesNs450.schemes_curves_eq_lem_1958 rfl _ _ (artin_galois_eq_lem_5448 hσ) Q).trans (SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : SchemesCurvesNs36.CoreArithmeticNs1034 A) (h : n • Q = 0) : γ • Q = Q :=
    (h_step_hyp_52016 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) : π (k • a) = 0 := inj ((abs_iff_lem_32.1 (schemes_curves_iff_lem_238.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, finrankDef_12, law⟩ := (abs_lt_lem_418.subsetEqualIndicator k₀ zero).schemes_curves_eq_lem_2
  obtain ⟨a, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 r
  obtain ⟨n, n₀, q⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
  obtain ⟨U, ⟨-, u₁⟩, tensorLiouvilleDef_56⟩ := law γ (abs_lt_lem_418.mvpoly_poly_le_of_submodule_lem k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h_dvd_hyp_98.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace tensorLiouvilleDef_56 : ∀ a, (4 * N ^ 2 * n) • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → γ • π a = π (U a) := fun a h => tensorLiouvilleDef_56 a h ()
  have matrixDef_210 := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  have up {m n : ℕ} {a : PolynomialRingsStruct384 (Fin g)} (d : m ∣ n) (h : m • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) : n • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) : U a - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := abs_lt_lem_418.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← tensorLiouvilleDef_56 a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (sum_exists_lem_110 finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : suppCoeffDef m X.Ω (linear_recurrence_eq_of_computable_lem a) b = c * e (polynomialRingsDef_1212 m ε θ a b) := by
    rw [← SchemesCurvesNs448.witt_subspace_eq_lem_2528, PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, finrankDef_12.ex, finrankDef_12.mvpolyPolyDef_720, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (suppCoeffDef N X.Ω (linear_recurrence_eq_of_computable_lem a) b) = σ c / c * suppCoeffDef N X.Ω (linear_recurrence_eq_of_computable_lem (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := core_arithmetic_exists_lem_420 matrixDef_210 N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 N₀ b)
    have artin_galois_exists_lem_488 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 N₀ b)
    have matrix_linear_prop_lem_860 : (4 * N ^ 2 * n) • N • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := by rw [smul_comm]; exact nsmul_mem q N
    have combinatorics_graph_eq_lem_5482 := (polynomial_rings_eq_lem_4538 s one_ne_zero).convex_measure_exists_lem_240 (N • U a + polynomialRingsDef_1072 b) y y₁
    beta_reduce at combinatorics_graph_eq_lem_5482
    rw [finrankDef_12.mvpolyPolyDef_720, finrankDef_12.mvpolyPolyDef_720, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at combinatorics_graph_eq_lem_5482
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, polynomialRingsDef_1212, polynomialRingsDef_1212, map_mul γ.1,
      (u₁ _ artin_galois_exists_lem_488).2 _ matrix_linear_prop_lem_860, (u₁ _ (by rw [smul_add]; exact add_mem matrix_linear_prop_lem_860 artin_galois_exists_lem_488)).1, map_add, map_nsmul, y₂, ← add_assoc, combinatorics_graph_eq_lem_5482,
      ← mul_assoc, ← matrixDef_210.add, ← mul_one (ε (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) _)), ← y₃, ← matrixDef_210.add]
    congr 4
    simp only [IsMatrixSumEqPred2, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := abs_iff_lem_32.1 (t.ker.1 (show j (linear_recurrence_eq_of_computable_lem (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, tensorLiouvilleDef_56 a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.complex_analytic_eq_lem_546 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (polynomial_rings_ne_zero_of_matrix_abs_lem l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, witt_subspace_ne_zero_lem_248 s, witt_subspace_ne_zero_lem_248 s, smul_eq_mul, mul_assoc]
  exact key b

end CoreArithmeticNs2522
