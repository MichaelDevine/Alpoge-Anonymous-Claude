module
public import Proofs.AbelianHeights.CorollariesAbelianHeights182Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights182

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def mvpolyPolyDef_310 {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem mvpoly_poly_eq_lem_120 {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (mvpolyPolyDef_310 E z) = mvpolyPolyDef_310 E (fun a => f (z a)) := by
  simp [mvpolyPolyDef_310, map_prod, map_sub, map_sum, map_mul]

private theorem abelian_heights_le_of_coeff_lem {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((mvpolyPolyDef_310 E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (mvpolyPolyDef_310 E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, mvpolyPolyDef_310, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (mvpolyPolyDef_310 E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(mvpolyPolyDef_310 E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have h_step_hyp_18768 : (MvPolynomial.aeval s (mvpolyPolyDef_310 E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_hyp_18768
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem abelian_heights_exists_of_coeff_lem {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((mvpolyPolyDef_310 E x).coeff m - (mvpolyPolyDef_310 E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (mvpolyPolyDef_310 E x') = MvPolynomial.map r (mvpolyPolyDef_310 E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (mvpoly_poly_eq_lem_120 O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (mvpoly_poly_eq_lem_120 O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (mvpolyPolyDef_310 E x')) = 0 := by
    rw [mvpoly_poly_eq_lem_120, mvpolyPolyDef_310, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, mvpoly_poly_eq_lem_120, mvpolyPolyDef_310, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def zmodDef_66 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem zmod_ne_zero_lem_108 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def IsPrimeZmodZmodExistsPred (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else abelianHeightsDef_274 b.1 p * absZmodDef_24 b.1 p b.2 τ

private theorem abelian_heights_mem_of_prime_zmod_lem_10 (hE : IsPrimeZmodExistsPred2) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧ PolynomialRingsNs2194 p p (IsPrimeZmodZmodExistsPred p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : IsPrimeZmodZmodExistsPred p b = fun _ => 0 := funext fun τ => by simp [IsPrimeZmodZmodExistsPred, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : IsPrimeZmodZmodExistsPred p b = fun τ => (abelianHeightsDef_274 b.1 p : ℂ) * absZmodDef_24 b.1 p b.2 τ :=
      funext fun τ => by simp [IsPrimeZmodZmodExistsPred, h]
    rwa [hf']

private theorem zmod_eq_of_prime_lem_26 (hL : IsPrimeZmodEqPred4) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    IsPrimeZmodZmodExistsPred p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = IsPrimeZmodZmodExistsPred p b τ := by
  by_cases h : b.2 = 0
  · simp [IsPrimeZmodZmodExistsPred, h]
  · simp only [IsPrimeZmodZmodExistsPred, h, zmod_ne_zero_lem_108 g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem schemes_curves_eq_of_ideal_supp_lem_26 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    {c : ℂ} (hc : c ∈ matrixZmodPrimeDef p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : zmodDef_408 p ^ p = 1 := by
    rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_norm_lt_hyp_2 : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, witt_subspace_prop_of_mvpoly_poly_lem_138, map_one])
  have witt_subspace_prop_lem_538 : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, h_norm_lt_hyp_2, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, witt_subspace_prop_lem_538, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem poly_supp_mem_of_prime_lem {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    (c : Polynomial (matrixZmodPrimeDef p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (matrixZmodPrimeDef p).subtype (ιM t) c := by
  choose d core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 using fun i => schemes_curves_eq_of_ideal_supp_lem_26 v ιM p hζ (c.coeff i).2
  refine ⟨d, core_arithmetic_eq_lem_3242, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, has_deriv_eq_lem_62]
  rfl

private theorem sum_le_of_fin_place_lem_10 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem sum_lt_lem_118 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem abelian_heights_prop_of_prime_inj_lem_6 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_hyp_62016 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    (abs_eq_lem_1044 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → CoreArithmeticNs3616 A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (h_mem_hyp_2638 : q.valuation K (jInv W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀) (j₀ : M) (prop_fld_236 : ιM j₀ = discrMatrixDef τ₀)
    (h_eq_hyp_3334 : w'.valuation M (algebraMap L M (algebraMap K L (jInv W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (abelianHeightsDef_476 k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, h_step_hyp_29034, -⟩ := id hτ
  set V := w'.valuation M
  set matrix_linear_eq_lem_5414 := algebraMap L M (algebraMap K L (jInv W)) with h_step_hyp_38344
  have h_ne_zero_hyp_840 : ιM matrix_linear_eq_lem_5414 = discrMatrixDef τ := by
    have h1 : ιM matrix_linear_eq_lem_5414 = ι (algebraMap K L (jInv W)) := RingHom.congr_fun h_step_hyp_62016 _
    have h_step_hyp_55418 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, abelian_heights_eq_lem_1470 hT.zmodDef_170 _ h_step_hyp_55418 Λ hΛ τ h_step_hyp_29034]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_step_hyp_2880 : V matrix_linear_eq_lem_5414 ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [h_step_hyp_38344, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' h_mem_hyp_2638 _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = matrix_linear_eq_lem_5414 - (matrix_linear_eq_lem_5414 - j₀) by ring]
    exact V.map_sub_le h_step_hyp_2880 h_eq_hyp_3334.le
  let _ := zmodDef_66 p
  obtain ⟨H, hH⟩ := hT.symmetric (matrixZmodPrimeDef p) (Fin 3 × (Fin 2 → ZMod p)) p p (IsPrimeZmodZmodExistsPred p)
    (Fact.out : p.Prime).pos (abelian_heights_mem_of_prime_zmod_lem_10 hT.val_fld_4086 p)
    (fun g b τ => zmod_eq_of_prime_lem_26 hT.val_fld_6510 p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with h_step_hyp_46612
  have h_eq_hyp_684 : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let convexMeasureDef_152 : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (abelianHeightsDef_476 b.1 p W (e b.2))
  have hxv : ∀ b, ιM (convexMeasureDef_152 b) = IsPrimeZmodZmodExistsPred p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [convexMeasureDef_152, IsPrimeZmodZmodExistsPred, h]
    · simp only [convexMeasureDef_152, IsPrimeZmodZmodExistsPred, h, ite_false]
      rw [← abelian_heights_prop_of_prime_inj_lem_2 ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun h_step_hyp_62016 _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = IsPrimeZmodZmodExistsPred p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [IsPrimeZmodZmodExistsPred, h]⟩
    · obtain ⟨y, hy⟩ := abs_eq_lem_1044 τ₀ A hA h_mem_hyp_3518 b.1 b.2 h
      exact ⟨y, by simp [IsPrimeZmodZmodExistsPred, h, hy]⟩
  choose artinGaloisDef_864 hyv using hy
  have h_step_hyp_31788 : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = IsPrimeZmodZmodExistsPred p b t) →
      MvPolynomial.map ιM (mvpolyPolyDef_310 E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef t)) H := by
    intro z t hz
    rw [mvpoly_poly_eq_lem_120]
    simp only [hz, mvpolyPolyDef_310]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (mvpolyPolyDef_310 E convexMeasureDef_152).coeff m = ∑ i ∈ (H.coeff m).support, d i * matrix_linear_eq_lem_5414 ^ i ∧
      (mvpolyPolyDef_310 E artinGaloisDef_864).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := poly_supp_mem_of_prime_lem V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, h_ne_zero_hyp_840, ← MvPolynomial.coeff_map, h_step_hyp_31788 convexMeasureDef_152 τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, prop_fld_236, ← MvPolynomial.coeff_map, h_step_hyp_31788 artinGaloisDef_864 τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have h_step_hyp_19872 := abelian_heights_le_of_coeff_lem V E h_eq_hyp_684 convexMeasureDef_152 fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact sum_le_of_fin_place_lem_10 V _ d hd h_step_hyp_2880
  have h_step_hyp_7018 := abelian_heights_le_of_coeff_lem V E h_eq_hyp_684 artinGaloisDef_864 fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact sum_le_of_fin_place_lem_10 V _ d hd hj0
  obtain ⟨σ, hσ, h_step_hyp_12408⟩ := abelian_heights_exists_of_coeff_lem V E h_eq_hyp_684 convexMeasureDef_152 artinGaloisDef_864 h_step_hyp_19872 h_step_hyp_7018 fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact sum_lt_lem_118 V _ d hd h_step_hyp_2880 hj0 h_eq_hyp_3334
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v core_arithmetic_eq_lem_15176 => ⟨artinGaloisDef_864 (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← zmod_eq_of_prime_lem_26 hT.val_fld_6510 p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [IsPrimeZmodZmodExistsPred, core_arithmetic_eq_lem_15176]
  · simpa [convexMeasureDef_152, core_arithmetic_eq_lem_15176] using h_step_hyp_12408 (k, v)

end Corollaries
