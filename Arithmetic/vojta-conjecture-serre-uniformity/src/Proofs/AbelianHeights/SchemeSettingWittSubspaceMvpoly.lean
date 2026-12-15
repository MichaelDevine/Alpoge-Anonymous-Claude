module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves790
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves184

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm SchemesCurvesNs610

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {g g' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : Exceptional g t) : Exceptional g' t := by
  obtain ⟨H, hH, hb, he⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem artin_galois_prop_lem_1126 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, he⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, coeff_ne_zero_of_val_lem, he⟩

private theorem abelian_heights_prop_lem_648 {g g' : ℕ} {P : AbcStatement.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => abelian_heights_prop_lem_178 h (hP.2.2.1 b),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

private theorem abelian_heights_prop_of_ideal_lem {k : Type} [Field k] [NumberField k] {V : SchemesCurvesNs610 k}
    {D : V.X.IdealSheafData} {g g' : ℕ} {d : V.CoreArithmeticNs244 D} {T : Fin V.dim → Fin (V.M + 1)}
    {N : ℕ} {ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]} (h : g ≤ g') (hs : IsSchemesCurvesPropPred112 g d T ω) :
    IsSchemesCurvesPropPred112 g' d T ω := by
  obtain ⟨h₁, h₂, ⟨t, ht, u, hu, hD⟩, h₄⟩ := hs
  refine ⟨abelian_heights_prop_lem_648 h h₁, h₂.trans h,
    ⟨t, ht.trans h, u, fun l => artin_galois_prop_lem_1126 h (hu l), hD⟩, fun i => ?_⟩
  obtain ⟨f, hf, he⟩ := h₄ i
  exact ⟨f, artin_galois_prop_lem_1126 h hf, he⟩

private theorem mvpoly_poly_abs_eq_lem_76 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let f : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ :=
    fun H m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  refine Set.Finite.of_finite_image (f := f)
    ((Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    rw [Set.mem_univ_pi]
    intro m
    set c := H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc : c.natAbs ≤ 2 ^ e := by
      by_cases hm : (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hH.2
      · simp [c, MvPolynomial.notMem_support_iff.mp hm]
    have habs : |c| ≤ 2 ^ e := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
    exact Set.mem_Icc.2 (abs_le.1 habs)
  · intro H₁ h₁ H₂ h₂ heq
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun heq fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      simpa [f] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have hlt : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → H.coeff m = 0 := fun H hH =>
        coeff_eq_zero_of_totalDegree_lt (hH.1.trans_lt (hi.trans_le
          (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 (by omega)))))
      rw [hlt _ h₁, hlt _ h₂]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  intro h
  have mvpoly_poly_coeff_eq_lem_106 : H.map (algebraMap ℤ ℚ) = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [aeval_map_algebraMap]; exact h)
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [mvpoly_poly_coeff_eq_lem_106]; simp))

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : σ → A) (H : MvPolynomial σ ℤ) : f (aeval x H) = aeval (fun i => f (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem abelian_heights_eq_of_ideal_lem_2 {k : Type} [Field k] [NumberField k]
    {V : SchemesCurvesNs610 k} {D : V.X.IdealSheafData} (d : V.CoreArithmeticNs244 D)
    (T : Fin V.dim → Fin (V.M + 1)) :
    (d.idealDef_2.x ∘ fun l => schemesCurvesDef_606 (T l)) = fun l => V.coord (T l) / V.coord 0 := by
  funext l
  have h₁ : (⟨2 * (T l : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = T l :=
    Fin.ext (by change 2 * (T l : ℕ) / 2 = _; omega)
  have h₂ : 2 * (T l : ℕ) % 2 = 0 := by omega
  simp only [Function.comp, CoreArithmeticNs244.idealDef_2, schemesCurvesDef_318, schemesCurvesDef_662, schemesCurvesDef_606, h₂, pow_zero, mul_one]
  rw [h₁]

theorem abelian_heights_eq_lem_514 : IsSchemesCurvesEqPred198 := by
  classical
  intro hS G hG k _ _ V D hD a N ω hω r ε hε
  obtain ⟨g₀, d, T, h_step_hyp_62266⟩ := hS k V D hD (N + 1) ω
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  set g := g₀ + a + n with hg
  have log_height_finrank_log_le_lem_8 : IsSchemesCurvesPropPred112 g d T ω := abelian_heights_prop_of_ideal_lem (by omega) h_step_hyp_62266
  set E : ℕ := ∑ j ∈ Finset.range (r + 1), G (g + j) with hE
  have hGE : ∀ j ≤ r, G (g + j) ≤ E := fun j hj =>
    Finset.single_le_sum (f := fun j => G (g + j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hind : AlgebraicIndependent ℚ fun l => V.coord (T l) / V.coord 0 := by
    rw [← abelian_heights_eq_of_ideal_lem_2 d T]
    exact log_height_finrank_log_le_lem_8.1.2.1
  set S := (mvpoly_poly_abs_eq_lem_76 E (Fin V.dim)).toFinset.filter (· ≠ 0) with h_step_hyp_43226
  set Φ : V.K := ∏ H ∈ S, aeval (fun l => V.coord (T l) / V.coord 0) H with h_step_hyp_9482
  have hΦ : Φ ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 hind (Finset.mem_filter.1 hH).2
  set A : Set V.K := insert Φ⁻¹ (Set.range fun i => V.coord i / V.coord 0) with h_step_hyp_60346
  have h_eq_hyp_1480 : (Algebra.adjoin ℚ A).FG :=
    ⟨insert Φ⁻¹ (Finset.univ.image fun i => V.coord i / V.coord 0), by simp [h_step_hyp_60346]⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82, hreg⟩ := schemes_curves_eq_lem_352 k V _ h_eq_hyp_1480
  refine ⟨Z, E, IsConvexMeasureExistsPred82, ?_⟩
  intro F _ _ _ hr P h_le_hyp_2190 h_step_hyp_56208 y z hy hz
  have h_le_hyp_3174 : ∀ f ∈ A, PolynomialRingsNs314 P.pt f := fun f hf => hreg P.pt h_le_hyp_2190 f (Algebra.subset_adjoin hf)
  choose s hs using fun i => h_le_hyp_3174 _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := h_le_hyp_3174 Φ⁻¹ (Set.mem_insert _ _)
  obtain ⟨w, c, hw, hc, ⟨j, hj⟩, hyc⟩ := id hy
  have inj := IsFractionRing.injective (V.X.presheaf.stalk P.pt) V.K
  have hc₀ : algebraMap _ V.K (c 0) ≠ 0 := fun h => V.core_arithmetic_ne_zero_lem_780 0 (by rw [hc 0, h, zero_smul])
  have hcs : ∀ i, c i = s i * c 0 := fun i => inj (by
    rw [map_mul, hs i]
    change _ = V.coord i / V.coord 0 * _
    rw [hc i, hc 0, smul_eq_mul, smul_eq_mul]
    field_simp)
  have h_ne_zero_hyp_810 : IsUnit (c 0) := isUnit_of_mul_isUnit_right (hcs j ▸ hj)
  set ψ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
    with h_step_hyp_45494
  have h_step_hyp_63132 : ∀ i, y i = ψ (c i) := fun i => hyc i
  have hy₀ : y 0 ≠ 0 := by
    rw [h_step_hyp_63132 0]
    exact (map_ne_zero P.iso).2 (h_ne_zero_hyp_810.map (V.X.residue P.pt).hom).ne_zero
  have core_arithmetic_eq_lem_9086 : ∀ i, ψ (s i) = y i / y 0 := fun i => by
    rw [eq_div_iff hy₀, h_step_hyp_63132 i, h_step_hyp_63132 0, hcs i, map_mul]
  have hr₀ : 0 < finrank k F := Module.finrank_pos
  rcases hG g k V D d T a N ω hD hω (by omega) ⟨log_height_finrank_log_le_lem_8.1, log_height_finrank_log_le_lem_8.2.1, log_height_finrank_log_le_lem_8.2.2.2⟩ F P h_step_hyp_56208 y z hy hz hy₀
    with hex | hle
  · exfalso
    obtain ⟨H, h_step_hyp_334, h_step_hyp_60686, h_step_hyp_24646⟩ := hex
    have h_step_hyp_10084 : H ∈ S := Finset.mem_filter.2
      ⟨(mvpoly_poly_abs_eq_lem_76 _ _).mem_toFinset.2 (witt_subspace_prop_of_mvpoly_poly_lem_190 (hGE _ hr) h_step_hyp_60686), h_step_hyp_334⟩
    have h_step_hyp_31122 : Φ = algebraMap _ V.K (∏ H ∈ S, aeval (fun l => s (T l)) H) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun H _ => ?_
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_440]
      simp only [hs]
    have hq : ψ (aeval (fun l => s (T l)) H) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_440]
      simp only [core_arithmetic_eq_lem_9086]
      exact h_step_hyp_24646
    have hQ : ¬ IsUnit (∏ H ∈ S, aeval (fun l => s (T l)) H) := fun hu =>
      ((isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ h_step_hyp_10084) hu).map ψ).ne_zero hq
    apply hQ
    refine isUnit_iff_exists_inv.2 ⟨p, inj ?_⟩
    rw [map_mul, ← h_step_hyp_31122, hp, mul_inv_cancel₀ hΦ, map_one]
  · beta_reduce at hle
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      have h₁ : 1 < (n : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hn
      have h₂ : (n : ℝ) ≤ g + 1 := by exact_mod_cast (by omega : n ≤ g + 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hh : 0 ≤ Height.logHeight y / finrank k F :=
      div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    have h_mem_hyp_3442 : (G (g + finrank k F) : ℝ) ≤ E := by exact_mod_cast hGE _ hr
    have := mul_le_mul_of_nonneg_right (add_le_add_left hε' (a : ℝ)) hh
    linarith

end Arithmetic2.V.SchemeSetting
