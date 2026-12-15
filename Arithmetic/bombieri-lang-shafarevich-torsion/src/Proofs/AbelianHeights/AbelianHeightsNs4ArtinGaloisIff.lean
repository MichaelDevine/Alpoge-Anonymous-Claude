import Proofs.AbelianHeights.AbelianHeightsNs140SchemesCurvesEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module CategoryTheory AlgebraicGeometry PolynomialRingsNs1366 Filter MonObj
open AbelianSetting (Ground AbelianVariety)
open AbelianSetting.AbelianVariety

namespace AbelianHeightsNs140

variable {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}

private def artin_galois_iff_of_mvpoly_poly_lem_72 (c : A.WittSubspaceNs1084 m) : WittSubspaceNs1084 A.coreArithmeticDef_1620.abelianHeightsDef_818.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def IsAbelianHeightsExistsPred68 (P : A.WittSubspaceNs60) : ArtinGaloisNs1088 A.coreArithmeticDef_1620.abelianHeightsDef_818 (RingHom.id K) := Additive.ofMul P

private theorem abelian_heights_exists_lem_152 (A : AbelianVariety K) : ∃ (ε : AlgebraicNumbers →+* ℂ) (U : _) (t : Fin (dim A.coreArithmeticDef_1620.abelianHeightsDef_818) → _)
    (u : _ →+ ArtinGaloisNs1088 _ (ε.comp (algebraMap K AlgebraicNumbers))), SchemesCurvesStruct78 (X := A.coreArithmeticDef_1620.abelianHeightsDef_818) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AbelianSetting.IsCombinatoricsGraphIffPred16.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K AlgebraicNumbers))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem abs_le_lem_784 {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem polynomial_rings_prop_lem_1832 (un : MatrixLinearNs1326) (rules : AbelianHeightsNs248) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : PolynomialRingsNs1366 g k Γ} {a : V (Fin g)} (fixed : Y.ConvexMeasureFixedNs a) (j : ℕ) : Y.ConvexMeasureFixedNs (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : linear_recurrence_eq_of_computable_lem (0 : PolynomialRingsStruct384 (Fin g)) = 0 := by ext <;> simp [linear_recurrence_eq_of_computable_lem]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem abelian_heights_exists_lem_64 (un : MatrixLinearNs1326) (field : CoreArithmeticNs3852) (free : ArtinGaloisNs808) (compare : CoreArithmeticNs152)
    (rules : AbelianHeightsNs248) (lift : SchemesCurvesNs854) (law : CoreArithmeticNs3638) (prop_fld_2166 : SchemesCurvesNs230) (point : SchemesCurvesNs98)
    (limit : CoreArithmeticNs298) (X : A.WittSubspaceNs1084 m) (P : A.WittSubspaceNs60) : ∃ q, X.IsTendstoEqPred22 P q := by
  obtain ⟨ε, U, t, u, hu⟩ := abelian_heights_exists_lem_152 A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (artin_galois_iff_of_mvpoly_poly_lem_72 X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨nat_deg_ne_zero_of_coeff_lem, ne, -⟩ := prop_fld_2166 K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (IsAbelianHeightsExistsPred68 P) hY
  have index := finrank_ne_zero_lem_16 (K := K) (e := ε)
  have artin_galois_mem_lem_604 := polynomial_rings_prop_lem_1832 un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, PolynomialRingsRepresentsNs (ε.comp (algebraMap K AlgebraicNumbers)) w (Z.artin_galois_prop_lem_18 · (j • a)) ∧
      X.height_2 (P ^ j) + X.height_2 (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := abelian_heights_exists_lem_48 X (P ^ j)
    obtain ⟨x', hx'⟩ := abelian_heights_exists_lem_48 X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [log_height_finrank_eq_lem_56 X hx, log_height_finrank_eq_lem_56 X hx', e]
    field_simp
  choose w hw h_step_hyp_18508 using key
  obtain ⟨primeDef_224, artin_galois_eq_lem_7742, mvpoly_poly_le_of_submodule_lem⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := mvpoly_poly_le_of_submodule_lem _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (artin_galois_mem_lem_604 j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.absDef_314 (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [matrixDef_834]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.artin_galois_prop_lem_18 (matrixDef_834 4 Y.Ω) index.1 nat_deg_ne_zero_of_coeff_lem primeDef_224 ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (matrixDef_834 4 Y.Ω) Z.artin_galois_prop_lem_18 index.1 primeDef_224 nat_deg_ne_zero_of_coeff_lem artin_galois_eq_lem_7742
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (artin_galois_mem_lem_604 j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (artin_galois_mem_lem_604 j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := abs_le_lem_784 d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := abs_le_lem_784 d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [h_step_hyp_18508 j, hD]
  ring

end AbelianHeightsNs140

theorem IsCombinatoricsGraphIffPred16 : MatrixLinearNs1326 → CoreArithmeticNs3852 → ArtinGaloisNs808 → CoreArithmeticNs152 → AbelianHeightsNs248 → SchemesCurvesNs854 → CoreArithmeticNs3638 → SchemesCurvesNs230 →
    SchemesCurvesNs98 → CoreArithmeticNs298 → AbelianSetting.AbelianHeightsNs140 :=
  fun un field free compare rules lift law prop_fld_2166 point limit =>
    ⟨fun _ _ A => ⟨AbelianHeightsNs140.schemes_curves_eq_lem_1968 A, fun P => ⟨AbelianHeightsNs140.abelian_heights_subset_lem_8 P, fun _ X =>
      ⟨AbelianHeightsNs140.abelian_heights_exists_lem_48 X P, fun _ hy => AbelianHeightsNs140.log_height_finrank_eq_lem_56 X hy,
        AbelianHeightsNs140.abelian_heights_exists_lem_64 un field free compare rules lift law prop_fld_2166 point limit X P⟩⟩⟩,
      AbelianHeightsNs140.core_arithmetic_eq_lem_9504⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
