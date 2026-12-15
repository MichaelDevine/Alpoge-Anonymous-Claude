import Proofs.LinearRecurrence.BAbsLe1792

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix
theorem abs_le_lem_1636 (D : PolynomialRingsNs280) {c : ℕ} (hc : PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_692 D c) : ∀ (x : IsPolynomialRingsEqPred490 D.n ℝ) (δ : CoreArithmeticNs1920 D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.coreArithmeticDef_224 δ y = y ↔ y = x) → MatrixLinearNs806.MatrixLinearNs1724 (IsArtinGaloisIffPred4 δ) B →
      ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, E.MatrixLinearNs946 D ⊤ t x ∧ ∀ i, |t i| ≤ (B + mvpolyPolyTotDegDef_2 D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix h_step_hyp_18592
  have hxV : x ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) := artin_galois_iff_lem_144.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ IsArtinGaloisIffPred4 δ, MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, mvpoly_poly_abs_ne_zero_lem_12 D 0⟩
  have prop_fld_236 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, mvpoly_poly_abs_ne_zero_lem_12 D 0⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < Nat.find ex, ∀ a ∈ IsArtinGaloisIffPred4 δ, MvPolynomial.eval a (mvpolyPolyCoeffDef_44 D.L j) = 0 := by
    intro j hj a ha
    by_contra coeff_ne_zero_of_val_lem
    exact Nat.find_min ex hj ⟨a, ha, coeff_ne_zero_of_val_lem⟩
  have hsub : D.Sub (IsArtinGaloisIffPred4 δ) := fun u hu u' hu' => matrix_iff_lem_94.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, matrix_iff_lem_94.1 hu, matrix_iff_lem_94.1 hu'])
  have h_step_hyp_32212 : D.ArtinGaloisNs1668 (IsArtinGaloisIffPred4 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ), ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 (IsArtinGaloisIffPred4 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hy
        rw [PureShimura.WittSubspaceNs26.matrix_eq_lem_2154, ← PureShimura.WittSubspaceNs26.matrix_eq_lem_522]
        exact PureShimura.WittSubspaceNs26.matrix_linear_iff_lem_1258 (hsub v core_arithmetic_eq_lem_15176 u hu)
      | zero => simp [PureShimura.L.sum_eq_zero_lem_176]
      | add y z _ _ hy hz =>
        rw [PureShimura.L.matrix_linear_eq_lem_7480, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (mvpolyPolyCoeffDef_44 D.L (Nat.find ex)).totalDegree ≤ mvpolyPolyTotDegDef_2 D :=
    Finset.single_le_sum (f := fun j => (mvpolyPolyCoeffDef_44 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_step_hyp_54050, h_step_hyp_29500, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hc (IsArtinGaloisIffPred4 δ) x B (mvpolyPolyTotDegDef_2 D) _ h_step_hyp_32212 h_step_hyp_18592 hκ prop_fld_236
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (artin_galois_iff_lem_144.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, artin_galois_prop_of_mvpoly_poly_lem_354 δ x' (connectedComponentIn_subset _ _ hx) hxV _ polynomial_rings_le_of_mvpoly_poly_lem_152 t h_step_hyp_54050 h_step_hyp_29500, supp_coeff_le_of_mvpoly_poly_lem_80⟩
end PureShimura.PolynomialRingsNs606
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs322
open Matrix PureShimura.L
open ArtinGaloisNs2080.E (PolynomialRingsNs1770)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
theorem abs_le_lem_1750 {submoduleAbsDef_18 : ℕ} {D : PolynomialRingsNs280} (mvpoly_poly_tot_deg_le_lem_236 : PureShimuraBounds.PolynomialRingsNs78.CombinatoricsGraphNs140 D submoduleAbsDef_18) (tensorKronecker : PureShimuraBounds.PolynomialRingsNs78.IsFinrankLePred12) {C : ℝ} (_ : ⌈C⌉₊ ≤ submoduleAbsDef_18) (c : ℝ) : ∃ b ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, ∀ P,
    PureShimuraBounds.PolynomialRingsNs78.B.cardDef_10 D P P c C → ∀ x (δ δ' : CoreArithmeticNs1920 D.n ℚ) (N : ℕ) A B, D.PolynomialRingsNs6 P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → matrixMatrixDef_106 A = (N : ℚ) • δ → matrixMatrixDef_106 B = (N : ℚ) • δ' → (∀ y ∈ D.X, submoduleMatrixMatrixDef_2 δ *ᵥ y = y ↔ y = x) →
    ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, E.MatrixLinearNs946 D ⊤ t x ∧ |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have := mvpoly_poly_tot_deg_le_lem_236.sz.1
  obtain ⟨c₁, _, h₁⟩ := tensorKronecker D.n submoduleAbsDef_18 abs_lt_lem_418 this
  obtain ⟨c₂, _, h₂⟩ := mvpoly_poly_tot_deg_le_lem_236.abs_exists_lem_410
  replace h₂ := abs_le_lem_1636 D h₂
  obtain ⟨b, matrixLinearDef_486, hb⟩ := PureShimuraBounds.PolynomialRingsNs78.B.deriv_eq_lem_656 (f := fun q => (∑ i, ∑ j, (matrix_linear_mem_lem_2370 D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + mvpolyPolyTotDegDef_2 D + 2) ^ c₂) ^ 2) (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow)
  refine ⟨b, matrixLinearDef_486.trans (by
    have := PureShimuraBounds.PolynomialRingsNs78.B.sum_le_lem_768 abs_lt_lem_418 mvpoly_poly_tot_deg_le_lem_236.sz
    have : mvpolyPolyTotDegDef_2 D ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 := (PureShimuraBounds.PolynomialRingsNs78.B.ackermannBound D).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
    beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun P hC x δ δ' N A B r m h i MatrixLinearNs996 a a' f => ?_⟩
  have i' : submoduleMatrixMatrixDef_2 δ * submoduleMatrixMatrixDef_2 δ' = 1 := by rw [← matrix_eq_lem_2850, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have matrix_linear_mem_of_norm_lem_8 : (submoduleMatrixMatrixDef_2 δ)ᵀ * D.exp_norm_exists_lem_6 (submoduleMatrixMatrixDef_2 δ *ᵥ x) = D.exp_norm_exists_lem_6 x * submoduleMatrixMatrixDef_2 δ' := by
    change _ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L _) = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L x) * _
    rw [MatrixLinearNs2814.matrixDef_210 (submodule_abs_mem_lem_16 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, MatrixLinearNs2814.matrix_linear_mem_lem_2370 (submodule_abs_mem_lem_16 h) i']
  rw [(f x m).2 rfl] at matrix_linear_mem_of_norm_lem_8
  have poly_prop_of_coeff_lem_4 : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (matrix_eq_lem_1324 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have IsMvpolyPolyCardExistsPred10 := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [separable_eq_lem_16 a, separable_eq_lem_16 a', transpose_smul, smul_mul_assoc, mul_smul_comm, matrix_linear_mem_of_norm_lem_8])
    (by positivity) (by
      rw [poly_prop_of_coeff_lem_4, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have matrix_linear_le_lem_368 : MatrixLinearNs806.MatrixLinearNs1450.CutOutInWeight (IsArtinGaloisIffPred4 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : CoreArithmeticNs1920 D.n ℤ) : CoreArithmeticNs1920 D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (IsMvpolyPolyCardExistsPred10 p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [matrix_iff_lem_94, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : submoduleDef_248 ((A - (N : ℤ) • (1 : CoreArithmeticNs1920 D.n ℤ) : CoreArithmeticNs1920 D.n ℤ) p) = (N : ℚ) • (δ - 1 : CoreArithmeticNs1920 D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [submoduleDef_248, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ matrix_linear_le_lem_368)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem card_le_lem_478 {submoduleAbsDef_18 : ℕ} {D : PolynomialRingsNs280} (mvpoly_poly_tot_deg_le_lem_236 : PureShimuraBounds.PolynomialRingsNs78.CombinatoricsGraphNs140 D submoduleAbsDef_18) (tensorKronecker : PureShimuraBounds.PolynomialRingsNs78.IsFinrankLePred12) :
    ∃ b ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsAbsIffPred20 ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2) b := by
  obtain ⟨c, PP, matrix_linear_exists_lem_470, -, -, C, IsCoreArithmeticLtPred24, bs⟩ := PureShimuraBounds.PolynomialRingsNs78.B.zmodZmodDef mvpoly_poly_tot_deg_le_lem_236.red
  obtain ⟨b, matrixLinearDef_486, hb⟩ := abs_le_lem_1750 mvpoly_poly_tot_deg_le_lem_236 tensorKronecker IsCoreArithmeticLtPred24 c
  refine ⟨b, matrixLinearDef_486, fun x δ N h ⟨MatrixLinearNs996, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := matrix_linear_exists_lem_470 x m
  have u := MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 g
  have u' := MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 (inv_mem g)
  have e : ∀ y, submoduleMatrixMatrixDef_2 (submoduleDef_162 γ * δ * submoduleDef_162 γ⁻¹) *ᵥ y = arithmeticAction γ (submoduleMatrixMatrixDef_2 δ *ᵥ arithmeticAction γ⁻¹ y) := fun y => by
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ), congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ⁻¹)]
  have k : ∀ y, arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := fun y => by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have k' : ∀ y, arithmeticAction γ (arithmeticAction γ⁻¹ y) = y := fun y => by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, mul_inv_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have z : ∀ {A ε}, matrixMatrixDef_106 A = (N : ℚ) • ε → matrixMatrixDef_106 (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (submoduleDef_162 γ * ε * submoduleDef_162 γ⁻¹) := fun q => by
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 ∧ submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 := matrix_linear_eq_lem_8980 γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (submoduleDef_162 γ * δ * submoduleDef_162 γ⁻¹) (submoduleDef_162 γ * δ⁻¹ * submoduleDef_162 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨MatrixLinearNs2814.mul (MatrixLinearNs2814.mul (matrix_linear_eq_lem_11240 u) h.1) (matrix_linear_eq_lem_11240 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (submoduleDef_162 γ⁻¹), ← mul_assoc (submoduleDef_162 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    MatrixLinearNs996 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 (R := ℚ) u) v (submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_248 t)
    rw [mulVec_mulVec _ (artinGaloisDef_1108 ℚ γ) (submoduleDef_162 γ⁻¹), show artinGaloisDef_1108 ℚ γ * submoduleDef_162 γ⁻¹ = 1 from i.1, one_mulVec, show submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_248 t = _ from (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← matrix_eq_lem_1592, show submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ γ) *ᵥ matrix_linear_prop_of_prime_lem_26 v = _ from congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 (R := ℝ) u) x (matrix_linear_prop_of_prime_lem_26 v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← MatrixLinearNs2814.matrix_linear_mem_lem_2370 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end PureShimura.PolynomialRingsNs606.MatrixLinearNs322
namespace PureShimura.PolynomialRingsNs606
open Matrix
theorem matrix_linear_eq_lem_3454 (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.CardStruct2 S := by
  rintro tensorKronecker D submoduleAbsDef_18 mvpoly_poly_tot_deg_le_lem_236 ⟨c, _, hc⟩ pt
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  obtain ⟨b, _, hb⟩ := MatrixLinearNs322.card_le_lem_478 mvpoly_poly_tot_deg_le_lem_236 tensorKronecker
  obtain ⟨y, k, η, core_arithmetic_prop_lem_2620, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).ArtinGaloisNs846 k y ∧ (S.C D).PolynomialRingsNs56 k y η ∧
      ∃ m ≤ PureShimuraBounds.A 2 submoduleAbsDef_18, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, submoduleAbsDef_18 + submoduleAbsDef_18 + 3, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d submoduleAbsDef_18) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) core_arithmetic_prop_lem_2620 hh ⟨WittSubspaceNs26.submodule_eq_zero_lem_40 core_arithmetic_prop_lem_2620.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [submoduleDef_248]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [submodule_eq_lem_438]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [submodule_eq_lem_438]; exact PureShimura.L.matrix_linear_mem_lem_2534⟩ (by rw [submodule_eq_lem_438]; exact hp) ht
  obtain ⟨k', -, hfin, h_le_hyp_178, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_log_le_hyp_1170 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_log_le_hyp_1170 c
  refine ⟨k', h_le_hyp_178, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end PureShimura.PolynomialRingsNs606
