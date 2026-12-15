import Proofs.PolynomialRings.PolynomialRingsNs220PolynomialRingsNs1260
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
open MvPolynomial

theorem wittSubspaceDef_454 (h1 : PolynomialRingsNs244) (hS : MvpolyPolyTotDegStruct6) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (linear_recurrence_eq_lem_96 : f ≠ 0) (hf : PolynomialRingsNs8 f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, PolynomialRingsNs8 (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (mvpolyPolyDef_146 w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, MatrixLinearNs996, hc, a, b, d⟩ := hS τ f linear_recurrence_eq_lem_96
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, MatrixLinearNs996, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => mvpoly_poly_eq_lem_1560 w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem poly_coeff_iff_of_mvpoly_lem {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (MatrixLinearNs996 : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (mvpolyPolyDef_146 w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 MatrixLinearNs996
  have co : ∀ k, ((q.map (mvpolyPolyDef_146 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, artin_galois_iff_of_mvpoly_poly_lem_54, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (mvpolyPolyDef_146 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem polynomial_rings_eq_lem_7402 {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : mvpolyPolyDef_588 T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := artin_galois_mem_lem_24 φ (mvpoly_poly_mem_lem_24 T q) (natCast_mem _ q.den)
  rw [e, artin_galois_eq_lem_28, sum_mem_lem] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem PolynomialRingsStruct212 (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem generic (h0 : CardStruct) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : mvpolyPolyDef_588 T →+* F), ArtinGaloisNs80 S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := PolynomialRingsStruct212 ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, matrix_linear_eq_of_mvpoly_poly_lem_12,
    fun j => ⟨MvPolynomial.X j, polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_2430 j) (by omega), by simp⟩, (finrank_le_lem_280 _ ?_).2, by simpa only [matrix_linear_eq_of_mvpoly_poly_lem_12] using h⟩
  · simpa using (CoreArithmeticNs1650.polynomialRingsDef_42 (T := T) i).mono (by omega : 1 ≤ X) (polynomial_rings_le_lem_1470 X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [polynomial_rings_mem_lem_152]
    exact polynomial_rings_subset_lem_14 (E := (CoreArithmeticNs98 T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (artin_galois_mem_lem_278 T)) hx

theorem polynomial_rings_le_lem_1260 {f : ℕ → ℕ} (h : PolynomialRingsNs1260 f) : PolynomialRingsNs1260 fun X => IsMvpolyPolyCoeffNeZeroPred (f X) :=
  ((((((PolynomialRingsNs1260.const 2).mul h).mul h).add h).add (PolynomialRingsNs1260.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem polynomial_rings_le_lem_1376 {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem abs_le_of_matrix_lem_44 {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem polynomial_rings_le_lem_1166 {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem matrix_linear_eq_lem_192 (h1 : PolynomialRingsNs244) (hS : MvpolyPolyTotDegStruct6) (h0 : CardStruct) (h4 : ArtinGaloisNs2688) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → PolynomialRingsNs8 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (val_fld_48 : Fin m → L)
      (ev : mvpolyPolyDef_588 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ArtinGaloisNs80 S' X Z T val_fld_48 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ArtinGaloisNs80 S (X ^ e) Z T ξ ev N' := by
  have p2 := PolynomialRingsNs1260.polynomial_rings_eq_lem_6.add PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  obtain ⟨e, he⟩ := ((polynomial_rings_le_lem_1260 p2).add (p2.mul p2)).add ((PolynomialRingsNs1260.const 8).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6)
  refine ⟨e, fun m F _ _ _ S f Y linear_recurrence_eq_lem_96 hf hS0 => ?_⟩
  obtain ⟨c, N₁, Q, MatrixLinearNs996, hc, nd, detDef_12, lc, hQ, h_step_hyp_10800⟩ := wittSubspaceDef_454 h1 hS linear_recurrence_eq_lem_96 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T val_fld_48 ev N X Z PolynomialRingsNs1210 h_step_hyp_8298 M => ?_⟩
  have he : IsMvpolyPolyCoeffNeZeroPred (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X PolynomialRingsNs1210
  refine ⟨by omega, ?_⟩
  have mvpoly_poly_coeff_le_lem_128 : ∀ i, c i ≤ 2 ^ X := fun i => polynomial_rings_le_lem_1166 (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have h_ne_zero_hyp_170 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = val_fld_48 j :=
    ⟨Fin.cons 0 fun j => val_fld_48 j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have h_lt_hyp_206 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := abs_le_of_matrix_lem_44 M.le (mvpoly_poly_coeff_le_lem_128 0)
  have hw : ∀ i, CombinatoricsGraphNs186 T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [polynomial_rings_lt_lem_158, mul_zero]; exact mvpoly_poly_coeff_mem_lem_16) fun j => by
    rw [Nat.cast_mul, mul_assoc, abelianHeightsDef_260]; exact polynomial_rings_eq_lem_5032 (M.hs j) (Nat.le_add_right _ _)
  have matrixLinearDef_1020 : ∀ i, w i ∈ mvpolyPolyDef_588 T := fun i => polynomial_rings_mem_lem_74 h_lt_hyp_206 (hw i).artin_galois_le_lem_2152
  have matrixDetDef_36 : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [polynomial_rings_lt_lem_158, artin_galois_eq_zero_lem_6]; field_simp; simp) fun j => by
    have := M.mvpoly_poly_eq_lem_994 j
    rw [← abelianHeightsDef_260, artin_galois_mem_lem_24 ev (natCast_mem _ _) (matrixLinearDef_1020 _), sum_mem_lem] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, combinatorics_graph_eq_lem_5482⟩ := poly_coeff_iff_of_mvpoly_lem w (s := 0) nd lc MatrixLinearNs996 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, artin_galois_eq_lem_1714, ht, witt_subspace_prop_lem_328⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ matrixLinearDef_1020 _) (mvpoly_poly_mem_lem_24 T _)) (by
      have a := h_step_hyp_10800 F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [matrixDetDef_36] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, artin_galois_mem_lem_24 ev (artin_galois_mem_of_mvpoly_poly_lem_90 _ matrixLinearDef_1020 _) (mvpoly_poly_mem_lem_24 T _), mvpoly_poly_mem_lem_304 ev matrixLinearDef_1020, polynomial_rings_eq_lem_7402, Polynomial.coeff_map, artin_galois_iff_of_mvpoly_poly_lem_54]
      ring)
  have hQ' : ∀ k, PolynomialRingsNs8 (Q.coeff k) (X + X) := fun k => polynomial_rings_eq_lem_1320 (hQ k) (by omega)
  have hr := polynomial_rings_prop_of_mvpoly_poly_lem_1076 h1 h4 M.basis nd (by omega) lc MatrixLinearNs996 hQ' h_lt_hyp_206 hν hw mvpoly_poly_coeff_mem_lem_16 (by simp) ((combinatorics_graph_eq_lem_5482 t).1 ht)
  have hA := polynomial_rings_le_lem_1376 hν (polynomial_rings_le_of_mvpoly_poly_lem_194 (lc ▸ hQ' _))
  have PolynomialRingsNs498 : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos h_lt_hyp_206 _) (Int.natAbs_pos.2 MatrixLinearNs996)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA PolynomialRingsNs498
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos h_lt_hyp_206 PolynomialRingsNs498, polynomial_rings_le_lem_1166 (abs_le_of_matrix_lem_44 hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (finrank_le_lem_280 _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact polynomial_rings_eq_lem_5032 (polynomial_rings_le_lem_158 (Y := IsMvpolyPolyCoeffNeZeroPred (X + X) + (X + X) * (X + X) + 4 * X) (polynomial_rings_eq_lem_5032 (polynomial_rings_eq_lem_5390 (polynomial_rings_eq_lem_3148 hA) (hw i)) (by omega))
      (polynomial_rings_eq_lem_5032 (polynomial_rings_eq_lem_5390 (polynomial_rings_eq_lem_3148 (abs_le_of_matrix_lem_44 hν (mvpoly_poly_coeff_le_lem_128 i))) hr) (by omega))) (by omega)
  · rw [artin_galois_mem_lem_22 ev (matrixLinearDef_1020 i) (mul_mem (natCast_mem _ _) artin_galois_eq_lem_1714), artin_galois_mem_lem_24 ev (natCast_mem _ _) artin_galois_eq_lem_1714, sum_mem_lem, witt_subspace_prop_lem_328, matrixDetDef_36]
  · obtain ⟨G, hG, h_le_hyp_10430⟩ := M.poly j
    have core_arithmetic_le_lem_5742 : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, polynomial_rings_eq_lem_1320 (polynomial_rings_prop_of_mvpoly_poly_lem_794 hG fun i => mvpoly_poly_prop_lem_42 (mvpoly_poly_coeff_le_lem_128 0) (mvpoly_poly_coeff_le_lem_128 i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← h_le_hyp_10430]
    congr 2
    funext i
    simp [polynomial_rings_lt_lem_158, ← abelianHeightsDef_260]
    ring
  · have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := M.basis.isAlgebraic_field
    have := polynomial_rings_finite_lem_2 (K := CoreArithmeticNs98 T) val_fld_48
    have h_prime_spectrum_hyp_2 : ∀ i, w i ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range val_fld_48) :=
      Fin.cases (polynomial_rings_lt_lem_158 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (abelianHeightsDef_260 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := nat_deg_prop_of_poly_coeff_lem_2 (K := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range val_fld_48)) pm.ne_zero (fun k => by
      rw [polynomial_rings_mem_lem_152, pc]; exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ h_prime_spectrum_hyp_2 _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [polynomial_rings_mem_lem_152] at r1
    refine ((finrank_prop_lem_6 _).trans r1).mono subset_rfl (polynomial_rings_subset_lem_14 (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range val_fld_48))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, h_prime_spectrum_hyp_2 i⟩ : IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range val_fld_48)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))

theorem core_arithmetic_eq_lem_10570 (h1 : PolynomialRingsNs244) (hS : MvpolyPolyTotDegStruct6) (h0 : CardStruct) (h4 : ArtinGaloisNs2688) : IsPolynomialRingsExistsPred384 := by
  obtain ⟨e, st⟩ := matrix_linear_eq_lem_192 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P BinaryPolynomial => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S (Z := P ^ C) BinaryPolynomial fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have abelianHeightsDef_792 : PolynomialRingsNs1260 fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((abelianHeightsDef_792.add (PolynomialRingsNs1260.const 2)).mul abelianHeightsDef_792).add abelianHeightsDef_792).add PolynomialRingsNs1260.polynomial_rings_eq_lem_6
    refine ⟨a * C' * e + 1, fun F _ _ _ S P BinaryPolynomial => ?_⟩
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S BinaryPolynomial h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, linear_recurrence_eq_lem_96⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ linear_recurrence_eq_lem_96 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P BinaryPolynomial
    obtain ⟨r, X, L, _, _, _, T, val_fld_48, ev, N, core_arithmetic_eq_lem_13686, complexAnalyticDef_64, MatrixLinearNs2232, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨h_step_hyp_12612, ξ, N', M'⟩ := st _ L T val_fld_48 ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left MatrixLinearNs2232 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
end MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
