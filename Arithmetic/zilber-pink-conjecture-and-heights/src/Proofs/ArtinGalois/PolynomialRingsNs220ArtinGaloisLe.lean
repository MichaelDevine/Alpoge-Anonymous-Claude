import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394
import Proofs.PolynomialRings.CurveReductionPolynomialRingsExists
import Proofs.PolynomialRings.PolynomialRingsNs220WittSubspace454
import Proofs.PolynomialRings.CurveReductionPolynomialRingsLe
set_option autoImplicit false
noncomputable section
section
namespace MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
open MvPolynomial
theorem artin_galois_le_lem_2064 {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem MvpolyPolyStruct110 (h1 : PolynomialRingsNs244) (hS : MvpolyPolyTotDegStruct6) (h0 : CardStruct) (h4 : ArtinGaloisNs2688) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → PolynomialRingsNs8 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (val_fld_48 : Fin m → L)
      (ev : mvpolyPolyDef_588 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ArtinGaloisNs80 S' X Z T val_fld_48 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ArtinGaloisNs80 S (X ^ e) Z T ξ ev N' := by
  have p2 := CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have pr : CoreArithmeticNs1418.ArtinGaloisNs394 _ fun X => IsMvpolyPolyCoeffNeZeroPred (X + X) := ((((((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul p2).mul p2).add p2).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (pr.add (p2.mul p2)).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 8).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y linear_recurrence_eq_lem_96 hf hS0 => ?_⟩
  clear e₁ pr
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
theorem artin_galois_exists_lem_942 (h1 : PolynomialRingsNs244) (hS : MvpolyPolyTotDegStruct6) (h0 : CardStruct) (h4 : ArtinGaloisNs2688) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : mvpolyPolyDef_588 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ArtinGaloisNs80 S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := MvpolyPolyStruct110 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P BinaryPolynomial => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S (Z := P ^ C) BinaryPolynomial fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have abelianHeightsDef_792 : CoreArithmeticNs1418.ArtinGaloisNs394 C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((abelianHeightsDef_792.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)).mul abelianHeightsDef_792).add abelianHeightsDef_792).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
    refine ⟨a * C' * e + 1, artin_galois_le_lem_2064 b₀ (by omega) b₁, fun F _ _ _ S P BinaryPolynomial => ?_⟩
    clear e₁ b₁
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
theorem artin_galois_eq_lem_9682 (h1 : PolynomialRingsNs244) (hS : MvpolyPolyTotDegStruct6) (h0 : CardStruct) (h4 : ArtinGaloisNs2688) : IsPolynomialRingsExistsPred60 := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := artin_galois_exists_lem_942 h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hm₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hC₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), h⟩
end MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220
end

section
namespace MatrixLinearNs2372.CurveReduction
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem artin_galois_eq_lem_10078 (p1 : PolynomialRingsNs244) (sh : MvpolyPolyTotDegStruct6) (h3 : MatrixLinearNs1458) (core_arithmetic_eq_lem_23628 : ArtinGaloisNs122) (core_arithmetic_eq_lem_10570 : IsPolynomialRingsExistsPred60) : IsMvpolyPolyAbsExistsPred50 := by
  intro m C R₀ hR hm₀ hC₀
  let coreArithmeticDef_1330 : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let schemesCurvesDef_832 : ℕ → ℕ := fun X => 8 * (coreArithmeticDef_1330 X * coreArithmeticDef_1330 X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (schemesCurvesDef_832 X * X) + 4 * (X * coreArithmeticDef_1330 X) + 4 * coreArithmeticDef_1330 X) W ≤ W ^ c := by
    have matrixDef_400 := CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
    have mvpoly_poly_card_le_lem_30 : CoreArithmeticNs1418.ArtinGaloisNs394 _ coreArithmeticDef_1330 := (((((matrixDef_400.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)).mul matrixDef_400).add ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)).add matrixDef_400).add
      CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 3)
    refine ⟨_, ?_, (((CoreArithmeticNs1418.ArtinGaloisNs394.const 4).mul (((CoreArithmeticNs1418.ArtinGaloisNs394.const 8).mul (mvpoly_poly_card_le_lem_30.mul mvpoly_poly_card_le_lem_30)).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 4).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul mvpoly_poly_card_le_lem_30))).add
      ((CoreArithmeticNs1418.ArtinGaloisNs394.const 4).mul mvpoly_poly_card_le_lem_30)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, core_arithmetic_eq_lem_10570⟩ := core_arithmetic_eq_lem_10570 m (c * (C + 1)) _ (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hm₀) (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 b₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hC₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₁
  refine ⟨C' * c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 b₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₁)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, core_arithmetic_eq_lem_13686, complexAnalyticDef_64, MatrixLinearNs2232, M⟩ := core_arithmetic_eq_lem_10570 F S P hP
  have hc : 4 * (schemesCurvesDef_832 X * X) + 4 * (X * coreArithmeticDef_1330 X) + 4 * coreArithmeticDef_1330 X ≤ X ^ c := hc X (by omega)
  have abelianHeightsDef_604 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left MatrixLinearNs2232 c
  have hA : coreArithmeticDef_1330 X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : schemesCurvesDef_832 X = 8 * (coreArithmeticDef_1330 X * coreArithmeticDef_1330 X) := rfl
  generalize coreArithmeticDef_1330 X = A at *
  have := M.basis.isAlgebraic_field
  choose PolynomialRingsNs1066 coreArithmeticDef_1832 h_le_hyp_10430 using M.poly
  have h_mem_hyp_3112 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T := fun i => polynomial_rings_mem_lem_538 M.pos (M.hs i).artin_galois_le_lem_2152
  have : FiniteDimensional (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : deg_ne_lem T (N * ξ i₀) ≤ X := (finrank_nat_deg_le_lem_12 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (CoreArithmeticNs98 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, combinatorics_graph_eq_lem_5482, mvpolyPolyIdealDef_138⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have mvpolyPolyIdealDef_138 : ∀ k, MatrixLinearNs1270 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (mvpolyPolyIdealDef_138 X _ (polynomial_rings_le_lem_1078 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((AbelianHeightsNs314.IsCoreArithmeticEqPred2 X).pow dg).2
  have MatrixLinearNs1222 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) combinatorics_graph_eq_lem_5482
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.mvpoly_poly_eq_lem_994, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), artin_galois_eq_zero_lem_6])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval PolynomialRingsNs1066 f) = mvpolyPolyDef_146 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [h_le_hyp_10430]; rfl
  have bN := AbelianHeightsNs314.convexMeasureDef_16 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, coreArithmeticDef_482⟩ : ∃ Q, MatrixLinearNs1270 Q (X ^ c) (2 ^ X ^ c) ∧ mvpolyPolyDef_146 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have convexMeasureDef_132 : ∀ n : ℤ, n.natAbs = N → MatrixLinearNs1270 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (MatrixLinearNs1270.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval PolynomialRingsNs1066 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((convexMeasureDef_132 _ (by simp)).mul (MatrixLinearNs1270.core_arithmetic_prop_lem_8 _ fun k hk =>
        ((mvpolyPolyIdealDef_138 (k + 1)).comp (polynomial_rings_le_lem_1078 X) coreArithmeticDef_1832).mul ((((convexMeasureDef_132 _ (by simp)).mul (MatrixLinearNs1270.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((AbelianHeightsNs314.submoduleDef_184 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((AbelianHeightsNs314.submoduleDef_184 X).mul ((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Finset.card_range X).le).mul (((AbelianHeightsNs314.submoduleDef_184 _).mul ((AbelianHeightsNs314.submoduleDef_184 X).pow le_rfl)).mul
        (AbelianHeightsNs314.submoduleDef_184 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (mvpolyPolyDef_146 T) (N * ξ i₀) = 0 := by rw [← eval_map, combinatorics_graph_eq_lem_5482, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have mvpoly_poly_eq_lem_294 := mvpolyPolyIdealDef_138 0
  generalize p.coeff 0 = G at MatrixLinearNs1222 coreArithmeticDef_482 mvpoly_poly_eq_lem_294
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => MatrixLinearNs1222 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ mvpoly_poly_eq_lem_294 : MatrixLinearNs1270 (MvPolynomial.C g) _ _).mono le_rfl ((AbelianHeightsNs314.submoduleDef_184 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) coreArithmeticDef_482
      rw [hg, artin_galois_mem_lem_24 ev (h_mem_hyp_3112 _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ h_mem_hyp_3112 Q), mvpoly_poly_mem_lem_304 ev h_mem_hyp_3112] at this
      simpa [M.mvpoly_poly_eq_lem_994] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, h_lt_hyp_206, he, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := sh _ G MatrixLinearNs1222
  have derivSumDef_2 := (p1 _ _ _ _ mvpoly_poly_eq_lem_294).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have zmodZmodDef_122 : ∀ j, MatrixLinearNs1270 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), MatrixLinearNs1270 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((MatrixLinearNs1270.C _).mul (MatrixLinearNs1270.X k)).mono (by omega) (by simpa using (AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 ((he i).2.trans (Nat.succ_le_succ derivSumDef_2))).2)
    exact Fin.cases (mvpoly_poly_eq_lem_294.mono (by omega) ((AbelianHeightsNs314.submoduleDef_184 _).le (by omega))) fun j =>
      ((this _ _).core_arithmetic_prop_lem_12 (this _ _)).mono le_rfl (((AbelianHeightsNs314.submoduleDef_184 _).add (AbelianHeightsNs314.submoduleDef_184 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => mvpolyPolyDef_146 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have coreArithmeticDef_2818 := polynomial_rings_eq_of_mvpoly_poly_lem_1190 e G b (T 0 / e 0)
  simp only [← eT] at coreArithmeticDef_2818
  change _ = T' 0 at coreArithmeticDef_2818
  obtain ⟨N', n0, n1, polynomial_rings_not_lem_24⟩ := matrix_linear_eq_lem_192 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using CoreArithmeticNs1650.mvpoly_poly_eq_lem_20 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (CoreArithmeticNs1650.polynomialRingsDef_42 (T := T') j.succ).mono (by omega) (polynomial_rings_le_lem_1078 A))
    (fun i => (he i).2.trans (by omega)) h_lt_hyp_206 (Nat.pos_of_ne_zero d0) (by omega) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 (fun k => (matrix_linear_ne_zero_lem_334 _ _ mvpoly_poly_eq_lem_294 k).mono
      (by omega) (by
        have := (((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (AbelianHeightsNs314.submoduleDef_184 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((CoreArithmeticNs1650.polynomialRingsDef_42 0).mono (by omega) (polynomial_rings_le_lem_1078 A)) coreArithmeticDef_2818
  simp only [← eT, ← hB] at n1 polynomial_rings_not_lem_24
  have combinatoricsGraphDef_604 : ∀ i, T i ∈ mvpolyPolyDef_588 T' := fun i => polynomial_rings_mem_lem_538 n0 (polynomial_rings_not_lem_24 i).artin_galois_le_lem_2152
  have eA : mvpolyPolyDef_588 T' = mvpolyPolyDef_588 T := le_antisymm
    (fun a ha => artin_galois_mem_lem_256.2 fun O h1 h2 => artin_galois_mem_lem_256.1 ha O (fun j => artin_galois_mem_of_mvpoly_poly_lem_90 O h1 _) h2)
    fun a ha => artin_galois_mem_lem_256.2 fun O h1 h2 => artin_galois_mem_lem_256.1 ha O (fun j => artin_galois_mem_lem_256.1 (combinatoricsGraphDef_604 j) O h1 h2) h2
  have bs := core_arithmetic_prop_lem_1400 M.basis combinatoricsGraphDef_604
  obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ : ∃ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T' →+* F, ∀ a, val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have linear_recurrence_eq_lem_486 : CoreArithmeticNs98 T' ≤ CoreArithmeticNs98 T := polynomial_rings_mem_lem_56 fun j => artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_278 T) _
  have linear_recurrence_eq_lem_500 : CoreArithmeticNs98 T ≤ CoreArithmeticNs98 ξ := polynomial_rings_mem_lem_56 fun j => h_le_hyp_10430 j ▸ artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_278 ξ) _
  have wittSumDef_2 : ∀ i, b i ∈ CoreArithmeticNs98 T' := Fin.cases (zero_mem _) fun j => div_mem (artin_galois_mem_lem_278 T' _) (natCast_mem _ _)
  have bN' := AbelianHeightsNs314.convexMeasureDef_16 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, N' ^ X * N, core_arithmetic_eq_lem_13686, by omega, abelianHeightsDef_604, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (matrix_linear_eq_of_mvpoly_poly_lem_12 _).trans (M.mvpoly_poly_eq_lem_994 i), fun j => ⟨_, ((zmodZmodDef_122 j).comp (polynomial_rings_le_lem_1078 X) coreArithmeticDef_1832).mono (by omega)
      (((AbelianHeightsNs314.submoduleDef_184 A).mul ((AbelianHeightsNs314.submoduleDef_184 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, coreArithmeticDef_482⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (tensorLiouvilleDef_6 n0 (polynomial_rings_le_lem_1078 _) polynomial_rings_not_lem_24 ((core_arithmetic_eq_lem_23628 _ L T M.basis _ X _ (polynomial_rings_le_lem_1078 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((AbelianHeightsNs314.submoduleDef_184 X).mul ((AbelianHeightsNs314.submoduleDef_184 _).pow le_rfl))).le (by omega))
  · have r1 := finrank_le_lem_280 linear_recurrence_eq_lem_486 (div_mem (artin_galois_mem_lem_278 T 0) (natCast_mem _ (e 0))) wittSumDef_2 eT (p := map (mvpolyPolyDef_146 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, core_arithmetic_exists_lem_182, coeff_C_of_ne_zero d0] at this
        simp [h_lt_hyp_206] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ wittSumDef_2 _) (by split_ifs; exacts [artin_galois_mem_lem_278 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans coreArithmeticDef_2818).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [matrix_linear_eq_lem_7934 linear_recurrence_eq_lem_500] at r2
    rw [matrix_linear_eq_lem_7934 (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500), ← IntermediateField.relfinrank_mul_relfinrank linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (witt_subspace_eq_lem_336.trans_le derivSumDef_2)))).trans (by omega)
  · have matrix_linear_mem_lem_1776 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at matrix_linear_mem_lem_1776
    have := M.indep _ ((sf.comp (polynomial_rings_le_lem_1078 A) zmodZmodDef_122).mono (by omega) (((AbelianHeightsNs314.submoduleDef_184 _).mul ((AbelianHeightsNs314.submoduleDef_184 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]
      simp only [T', artin_galois_iff_of_mvpoly_poly_lem_54, mvpoly_poly_mem_lem_304 ev (artin_galois_mem_lem_198 T)])
    refine inj_eq_lem_172 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end MatrixLinearNs2372.CurveReduction
end
