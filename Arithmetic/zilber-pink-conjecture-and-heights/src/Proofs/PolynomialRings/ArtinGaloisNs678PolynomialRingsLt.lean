import Proofs.CoreArithmetic.MatrixLinearNs1842AbsSumExists
import Proofs.PolynomialRings.PolynomialRingsNs1260CoreArithmeticEq
import Proofs.CoreArithmetic.REqZero8
import Proofs.PolynomialRings.ComplexAnalyticNs108CoreArithmeticNs226
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}

theorem polynomial_rings_lt_lem_180 (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.polynomial_rings_prop_lem_952.1
theorem polynomial_rings_lt_lem_190 (j : Bool) (A B : ArtinGaloisNs1088 (g + r)) : (zmodDef_96 A B).submatrix (primeDef_258 j) (primeDef_258 j) = cond j B A := by
  ext a b; cases j <;> simp [zmodDef_96, primeDef_258]
theorem polynomial_rings_eq_lem_678 (j : Bool) (v : complexAnalyticDef_90 (SchemesCurvesNs400 g r)) :
    AnalyticAt ℂ (fun v : complexAnalyticDef_90 (SchemesCurvesNs400 g r) => (fun a b => norm_abs_exists_lem_4 j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [norm_abs_exists_lem_4, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MatrixLinearNs1428.complexAnalyticDef_106 (SchemesCurvesNs400 g r) => ℂ) _).analyticAt v
theorem polynomial_rings_eq_lem_5050 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (j : Bool) {v : complexAnalyticDef_90 (SchemesCurvesNs400 g r)} (h : norm_abs_exists_lem_4 j v ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => matrix_linear_ne_zero_lem_22 (norm_abs_exists_lem_4 j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => matrix_linear_ne_zero_lem_22 (Matrix.of T') y)
    (f := fun v a b => norm_abs_exists_lem_4 j v a b) (((mvpoly_poly_eq_lem_1986 g r).1 _ h).2.2.1 y) (polynomial_rings_eq_lem_678 j v)
theorem polynomial_rings_eq_lem_2018 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (j : Bool) {v : complexAnalyticDef_90 (SchemesCurvesNs400 g r)} (h : norm_abs_exists_lem_4 j v ∈ absDef_574 g r) {c₀ : MatrixLinearNs1568 g M}
    (h0 : OptimalSubvarieties.co M (norm_abs_exists_lem_4 j v) (none, c₀) ≠ 0) (L : ℕ) (a : ArtinGaloisFramesNs (g + r)) : AnalyticAt ℂ (fun v => matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 j v) a) v :=
  (polynomial_rings_eq_lem_5050 mvpoly_poly_eq_lem_1986 j h _).div (polynomial_rings_eq_lem_5050 mvpoly_poly_eq_lem_1986 j h _) h0
theorem abs_sum_le_lem_232 {L : ℕ} {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : suppCoeffDef o j = 0 ∨ suppCoeffDef o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [suppCoeffDef, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem polynomial_rings_eq_lem_4416 {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : MatrixLinearNs1768 g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : MatrixLinearSizeNs2 g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (tensorLiouvilleDef_74 g r M)) (f : tensorLiouvilleDef_74 g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← CurveReduction.prod_mem_lem_162 φ s fun c _ => hξ (f c), ← CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (prod_mem fun c _ => hξ _), e, CurveReduction.tensor_liouville_eq_zero_lem_2]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, CurveReduction.artin_galois_mem_lem_14 φ (hξ _) (hξ _)], fun c => by
      simp only [← CurveReduction.artin_galois_mem_lem_14 φ (hξ _) (hξ _), ← CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [core_arithmetic_eq_lem_23628 c hc, CurveReduction.artin_galois_eq_zero_lem_6],
      fun c hc => ⟨by simp only [← CurveReduction.artin_galois_eq_zero_lem_8 φ (hξ _), ← CurveReduction.artin_galois_mem_lem_24 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← CurveReduction.artin_galois_mem_lem_24 φ (hξ _) (hξ _), (h7 c hc).2, CurveReduction.tensor_liouville_eq_zero_lem_2]⟩, h_dvd_hyp_98⟩
theorem val_eq_of_prod_lem {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine MatrixLinearNs2372.ComplexAnalyticNs108.R.val_mem_lem_76 (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : MatrixLinearNs1768 g r M m} {c₀ : MatrixLinearNs1568 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {MatrixLinearNs904 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))}
  {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : MatrixLinearSizeNs2 g r M} {S : Fin m → ℂ} {ev : mvpolyPolyDef_588 T →+* ℂ}
theorem polynomial_rings_ne_zero_lem_224 (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : norm_abs_exists_lem_4 j p.2.1 ∈ absDef_574 g r ∧
    OptimalSubvarieties.co M (norm_abs_exists_lem_4 j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (norm_abs_exists_lem_4 j p.2.1) k := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -, polynomial_rings_exists_lem_148⟩ := (C.matrix_linear_nonempty_lem_12 p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (polynomial_rings_exists_lem_148 c).1⟩, ⟨a2, polynomial_rings_le_lem_1128, fun c => (polynomial_rings_exists_lem_148 c).2⟩]
theorem polynomial_rings_eq_lem_264 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (artin_galois_le_lem_818 : IsMatrixLinearIffPred48) (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    norm_abs_exists_lem_4 j (IsAbsEqPred26 γ.1 p.2).1 = arithmeticAction (ρ j γ).1 (norm_abs_exists_lem_4 j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (artin_galois_le_lem_818 g r g r).2.1 _ _ ((C.IsNormLePred22.grp γ).2.2 false) ((C.IsNormLePred22.grp γ).2.2 true)
  have h1 := ((h_step_hyp_16924 _ p.2.1).2 γ.1 ((C.IsNormLePred22.polynomial_rings_iff_lem_290.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (polynomial_rings_ne_zero_lem_224 C false hp).1 _ (polynomial_rings_ne_zero_lem_224 C true hp).1
  rw [← (C.IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, e, ← (C.IsNormLePred22.grp γ).1, ← h1] at h2
  change (sym (complexAnalyticDef_36 γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, polynomial_rings_lt_lem_190]; cases j <;> rfl
theorem matrix_eq_lem_114 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    IsAbsEqPred26 (x * a).1 p.2 = IsAbsEqPred26 x.1 (IsAbsEqPred26 a.1 p.2) :=
  Prod.ext ((((h_step_hyp_16924 _ p.2.1).2 a.1 ((C.IsNormLePred22.polynomial_rings_iff_lem_290.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem polynomial_rings_ne_zero_lem_406 (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.IsNormLePred22.polynomial_rings_iff_lem_290.mem p hp).1 (by simp [mvpolyPolyMvpolyDef_446, mvpolyPolyMvpolyDef_4, e])
theorem polynomial_rings_mem_lem_370 (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (j : Bool) (γ : Γ) : TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem mvpoly_poly_mem_lem_20 (D : PolynomialRingsNs280 I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ mvpolyPolyDef_588 T := witt_subspace_mem_lem_138 D.mod.pos (D.mod.hs i).1
theorem mvpoly_poly_eq_lem_2044 (D : PolynomialRingsNs280 I C' t S X Z T ξ ev N) (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ mvpolyPolyDef_588 p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.matrix_linear_nonempty_lem_12 p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ polynomial_rings_eq_lem_4416 φ (mvpoly_poly_mem_lem_20 D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact CurveReduction.artin_galois_mem_lem_256.2 fun O h h' => CurveReduction.artin_galois_mem_lem_256.1 (MatrixLinearNs2372.ComplexAnalyticNs108.R.complex_analytic_mem_lem_82 φ (mvpoly_poly_mem_lem_20 D i)) O
      (fun k => by simpa only [mvpoly_poly_le_lem_312] using h (finSuccEquiv n k)) h'
  · have := mvpoly_poly_le_lem_312 (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, CurveReduction.artin_galois_mem_lem_24 φ (mvpoly_poly_mem_lem_20 D _) (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ (mvpoly_poly_mem_lem_20 D) Q), CurveReduction.mvpoly_poly_mem_lem_304 φ (mvpoly_poly_mem_lem_20 D), b']
theorem abs_sum_le_lem_180 (hi : IsValAbsSumExistsPred) (lw : Lw g M) (D : PolynomialRingsNs280 I C' t S X Z T ξ ev N) (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : ArtinGaloisFramesNs (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 j p.2.1) a ∈ mvpolyPolyDef_588 p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => CurveReduction.artin_galois_mem_lem_256.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, artin_galois_le_lem_2152, val_iff_lem_160⟩ := mvpoly_poly_eq_lem_2044 D C hp
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := polynomial_rings_ne_zero_lem_224 C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => CurveReduction.artin_galois_mem_lem_256.1 (artin_galois_le_lem_2152 i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have abelianHeightsDef_260 : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := MatrixLinearNs2372.ComplexAnalyticNs108.R.val_mem_lem_76 (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (polynomial_rings_lt_lem_180 lw) _ p1 O B p2 v2 hB (fun c => core_arithmetic_ne_zero_lem_70 c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' abelianHeightsDef_260 _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← core_arithmetic_ne_zero_lem_70]
    cases j
    exacts [(val_eq_of_prod_lem (le _) (fun _ => le _) ty.2.1 hc).ge, (val_eq_of_prod_lem (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, -, core_arithmetic_le_lem_1400, -, core_arithmetic_le_lem_2942, ⟨U, u1, core_arithmetic_eq_lem_20322⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have polynomial_rings_lt_lem_158 : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (polynomial_rings_ne_zero_lem_406 C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [val_iff_lem_160 Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 O mem Q))
    have := key _ ((one_le_inv₀ polynomial_rings_lt_lem_158).2 (pow_le_one' abelianHeightsDef_260 X)) ⟨U, u1, fun c hc => by
      have hc' := core_arithmetic_le_lem_2942 c (Finset.disjoint_left.1 core_arithmetic_eq_lem_20322 hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, core_arithmetic_le_lem_1400 c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, MatrixLinearNs2372.ComplexAnalyticNs108.R.val_mem_lem_76 (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ polynomial_rings_lt_lem_158, mul_one, ← core_arithmetic_ne_zero_lem_70, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (polynomial_rings_le_lem_1078 c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) matrix_linear_le_lem_2040).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' abelianHeightsDef_260 (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ polynomial_rings_lt_lem_158.ne', one_pow]
end
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
