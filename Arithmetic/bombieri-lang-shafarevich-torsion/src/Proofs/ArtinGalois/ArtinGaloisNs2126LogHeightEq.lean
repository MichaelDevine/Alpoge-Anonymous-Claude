import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
set_option autoImplicit false

namespace MatrixLinearNs2554.ArtinGaloisNs2126
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Height
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem log_height_eq_lem_10 (K : IntermediateField ℚ ArtinGaloisStruct462) (a : ℚ) : ((algebraMap ℚ K a : K) : ArtinGaloisStruct462) = (a : ArtinGaloisStruct462) :=
  (IsScalarTower.algebraMap_apply ℚ K ArtinGaloisStruct462 a).symm.trans (eq_ratCast _ a)

theorem log_height_eq_lem_30 {ι : Type} [Fintype ι] (q : ι → ℚ) : affineHeight (fun i => (q i : ArtinGaloisStruct462)) = logHeight q := by
  let K := WittSubspaceNs70.gen (fun i => (q i : ArtinGaloisStruct462))
  have h1 := matrix_linear_exists_lem_724 K (fun i => algebraMap ℚ K.F (q i))
  have h2 := log_height_finrank_eq_lem_46 (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : ArtinGaloisStruct462)) = fun i => (q i : ArtinGaloisStruct462) :=
    funext fun i => log_height_eq_lem_10 K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def IsLogHeightLePred6 (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem artin_galois_le_of_log_height_lem (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ IsLogHeightLePred6 u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have h_eq_hyp_8490 : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h_eq_hyp_8490
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem inf_place_finrank_card_le_lem_10 (u : ℕ) : (IsLogHeightLePred6 u).card ≤ 4 ^ (2 * u + 1) := by
  unfold IsLogHeightLePred6
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem artin_galois_eq_zero_lem_138 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (s : MatrixLinearStruct196 M) :
    ∃ l : ArtinGaloisNs1316 M ArtinGaloisStruct462, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : ArtinGaloisStruct462, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : ArtinGaloisNs1316 M ArtinGaloisStruct462, l.IsHomogeneous 1 → (∀ c : ArtinGaloisStruct462, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl core_arithmetic_eq_lem_15176 => by_contra fun hn => hno ⟨l, hl, hn, core_arithmetic_eq_lem_15176⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → ArtinGaloisStruct462), ∀ j (c : ArtinGaloisStruct462),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : ArtinGaloisNs1316 M ArtinGaloisStruct462) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp hs
      have h_step_hyp_4400 : s i0 ≠ 0 := matrix_linear_eq_zero_lem_1390
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ h_step_hyp_4400, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : ArtinGaloisNs1316 M ArtinGaloisStruct462).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := ArtinGaloisStruct462) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := ArtinGaloisStruct462) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : ArtinGaloisNs1316 M ArtinGaloisStruct462) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ ArtinGaloisStruct462 D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap ArtinGaloisStruct462 _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] (ArtinGaloisNs1316 M ArtinGaloisStruct462 ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : ArtinGaloisNs1316 M ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Polynomial ArtinGaloisStruct462 := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ArtinGaloisStruct462 D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem artin_galois_not_lem_36 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (k G : ℕ) (ok : D.ConvexMeasureSitesNs2 k G) (u : ℕ) (hu : PolynomialRingsNs1172.T 6 (k + u) ≤ G)
    (hl : D.AbelianHeightsNs112 1 u) : False := by
  classical
  let S : Finset (MatrixLinearStruct196 M) := (Fintype.piFinset fun _ : Fin (M + 1) => IsLogHeightLePred6 u).image fun r j => (r j : ArtinGaloisStruct462)
  choose l val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_le_hyp_540 using artin_galois_eq_zero_lem_138 D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => val_fld_1682 s
  have h_prod_mem_hyp_26 : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact polynomial_rings_mem_of_mvpoly_poly_lem_170 s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ PolynomialRingsNs1172.T 0 (k + u) := PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ PolynomialRingsNs1172.T 6 (k + u) := by
    refine PolynomialRingsNs1172.tensorLiouvilleDef_134 4 0 ?_
    refine PolynomialRingsNs1172.Le.pow PolynomialRingsNs1172.Le.abelian_heights_le_lem_14 ?_
    refine PolynomialRingsNs1172.Le.core_arithmetic_le_lem_78 (b := (4 * PolynomialRingsNs1172.T 0 (k + u)) * PolynomialRingsNs1172.T 0 (k + u)) ?_
      ((PolynomialRingsNs1172.Le.mul PolynomialRingsNs1172.Le.abelian_heights_le_lem_14 (PolynomialRingsNs1172.Le.coreArithmeticDef_56 le_rfl)).mul (PolynomialRingsNs1172.Le.mono (k := 1) (PolynomialRingsNs1172.Le.coreArithmeticDef_56 (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (IsLogHeightLePred6 u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (inf_place_finrank_card_le_lem_10 u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ PolynomialRingsNs1172.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨h_prod_mem_hyp_26, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : ArtinGaloisStruct462) := funext hq
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp polynomial_rings_eq_lem_1442
  have h_step_hyp_4400 : q i0 ≠ 0 := matrix_linear_eq_zero_lem_1390
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with h_step_hyp_22344
  have hr0 : r i0 = 1 := by simp [h_step_hyp_22344, h_step_hyp_4400]
  have hgr : logHeight r ≤ u := by
    rw [h_step_hyp_22344, logHeight_smul_eq_logHeight q (inv_ne_zero h_step_hyp_4400), ← log_height_eq_lem_30, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.norm_sum_le_lem (le_trans (le_trans (by norm_num) (PolynomialRingsNs1172.core_arithmetic_le_lem_6122 _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ IsLogHeightLePred6 u := fun j => artin_galois_le_of_log_height_lem u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : ArtinGaloisStruct462)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : ArtinGaloisStruct462) ≠ 0 := by exact_mod_cast h_step_hyp_4400
  have hxs : x = (q i0 : ArtinGaloisStruct462) • fun j => (r j : ArtinGaloisStruct462) := by
    rw [hxq]; funext j; simp [h_step_hyp_22344, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact h_log_le_hyp_540 _ _)

theorem mvpoly_poly_eq_lem_618 {σ : Type} (K : IntermediateField ℚ ArtinGaloisStruct462) (P : MvPolynomial σ ArtinGaloisStruct462) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K ArtinGaloisStruct462) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem artin_galois_prop_of_mvpoly_poly_lem_212 {σ : Type} (K : IntermediateField ℚ ArtinGaloisStruct462) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K ArtinGaloisStruct462) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K ArtinGaloisStruct462).injective])

theorem artin_galois_eq_of_mvpoly_poly_lem_352 {σ : Type} (K : IntermediateField ℚ ArtinGaloisStruct462) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : ArtinGaloisStruct462)) (map (algebraMap K ArtinGaloisStruct462) P) = ((eval y P : K) : ArtinGaloisStruct462) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem artin_galois_le_lem_2032 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) {z : MatrixLinearStruct196 M} (h : D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 z) : D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (matrix_linear_exists_lem_20 D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [polyIdealPrimeDef, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem artin_galois_eq_lem_10200 (matrix_linear_eq_lem_3490 : IsSubmoduleExistsPred104) {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (k G : ℕ) (ok : D.ConvexMeasureSitesNs2 k G) : ∃ U : ℝ, D.AbelianHeightsNs112 1 U := by
  classical
  obtain ⟨t, -, MatrixLinearNs556, hG⟩ := matrix_linear_eq_lem_3490 M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → ArtinGaloisNs1316 M ArtinGaloisStruct462 := Sum.elim D.F fun p => MatrixLinearNs556 p.1 p.2
  let c : (Σ o, (poly o).support) → ArtinGaloisStruct462 := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (WittSubspaceNs70.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact WittSubspaceNs70.witt_subspace_mem_lem_370 c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := WittSubspaceNs70.gen c with h_step_hyp_26958
  choose F' hF' using fun j => mvpoly_poly_eq_lem_618 K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => mvpoly_poly_eq_lem_618 K.F (MatrixLinearNs556 i j) (hcf (Sum.inr (i, j)))
  have h_step_hyp_59874 : ∀ i j, (G' i j).IsHomogeneous t := fun i j => artin_galois_prop_of_mvpoly_poly_lem_212 K.F (by rw [hG' i j]; exact (hG i).2 j)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (P : ArtinGaloisNs1316 M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : ArtinGaloisStruct462)) (map (algebraMap K.F ArtinGaloisStruct462) P) = ((eval y P : K.F) : ArtinGaloisStruct462) :=
    fun P y => artin_galois_eq_of_mvpoly_poly_lem_352 K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, matrix_linear_exists_lem_20 D.F (fun i => (y i : ArtinGaloisStruct462)) = fun j => ((eval y (F' j) : K.F) : ArtinGaloisStruct462) :=
    fun y => by funext j; simp only [matrix_linear_exists_lem_20]; rw [← hF' j, matrix_linear_eq_of_mvpoly_poly_lem_12]
  have coreArithmeticDef_2274 : ∀ y : Fin (M + 1) → K.F, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (fun i => (y i : ArtinGaloisStruct462)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [polyIdealPrimeDef, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', matrix_linear_eq_of_mvpoly_poly_lem_12] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, val_fld_5594⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => h_step_hyp_59874 p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, val_fld_5610⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (fun i => (y i : ArtinGaloisStruct462)) →
      C1 + δ * affineHeight (fun i => (y i : ArtinGaloisStruct462)) ≤ affineHeight (matrix_linear_exists_lem_20 D.F fun i => (y i : ArtinGaloisStruct462)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := val_fld_5594 F' (x := y) (coreArithmeticDef_2274 y hy)
    rw [happ y, matrix_linear_exists_lem_724 K, matrix_linear_exists_lem_724 K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : ArtinGaloisStruct462) := funext fun i => by rw [hq i, log_height_eq_lem_10]
  have h_step_hyp_10712 : ∀ n, ∃ y : Fin (M + 1) → K.F, (matrix_linear_exists_lem_20 D.F)^[n] x = (fun i => (y i : ArtinGaloisStruct462)) ∧
      D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (fun i => (y i : ArtinGaloisStruct462)) ∧ (fun i => (y i : ArtinGaloisStruct462)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact artin_galois_le_lem_2032 D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have core_arithmetic_exists_lem_630 : ∀ n, C1 + δ * affineHeight ((matrix_linear_exists_lem_20 D.F)^[n] x) ≤ affineHeight ((matrix_linear_exists_lem_20 D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := h_step_hyp_10712 n
    rw [Function.iterate_succ_apply', hy]; exact val_fld_5610 y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.abelian_heights_le_lem_94 D.two affineHeight (C := 0) fun _ => (add_zero _).ge
  have h1 := core_arithmetic_exists_lem_630 n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem core_arithmetic_lt_lem_330 (matrix_linear_eq_lem_3490 : IsSubmoduleExistsPred104) : MvpolyPolyTotDegStruct32 := fun M κ δ D k G ok => ⟨artin_galois_eq_lem_10200 matrix_linear_eq_lem_3490 D k G ok, fun u hu hl => artin_galois_not_lem_36 D k G ok u hu hl⟩

end
end MatrixLinearNs2554.ArtinGaloisNs2126
