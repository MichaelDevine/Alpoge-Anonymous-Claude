import Proofs.PolynomialRings.ArtinGaloisNs678PolynomialRingsLt
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem artin_galois_eq_zero_lem_838 (η : ArtinGaloisFramesNs g) (j : Fin r) : matrix_det_eq_lem η (.inr (Fin.natAdd g j)) = 0 := by simp [matrix_det_eq_lem, matrix_linear_eq_lem_9940]
theorem artin_galois_eq_lem_10094 {L : ℕ} {a : ArtinGaloisFramesNs (g + r)} (h : CoreArithmeticNs1946 L a) (k : ℤ) (η : ArtinGaloisFramesNs g) : MatrixLinearNs2108 L ((4 : ℤ) • a + k • matrix_det_eq_lem η) :=
  ⟨a, h, fun j => by simp [artin_galois_eq_zero_lem_838]⟩
theorem artin_galois_eq_lem_5876 {L : ℕ} {a : AbelianHeightsNs14 (g + r) ℤ} (h : MatrixLinearNs16 L a) (x : ArtinGaloisFramesNs (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem artin_galois_iff_lem_830 (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : AbelianHeightsNs16 M γ) {L : ℕ} {x : ArtinGaloisFramesNs (g + r)} :
    MatrixLinearNs2108 L (γ.1 *ᵥ x) ↔ MatrixLinearNs2108 L x := by
  have := (hA g r M lw (fun _ => ⟨0, polynomial_rings_lt_lem_180 lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [MatrixLinearNs2108, artin_galois_eq_lem_5876 this]
theorem matrix_linear_mem_lem_1888 {l : ℕ} (q : ℕ) {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 l a) : MatrixLinearNs2108 (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem artin_galois_eq_lem_4276 (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (a : ArtinGaloisFramesNs (g + r)) :
    matrix_linear_le_lem_562 (l * q) c₀ T ((q : ℤ) • a) = matrix_linear_le_lem_562 l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [matrix_linear_le_lem_562, matrix_linear_le_lem_562]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem val_exists_lem_34 : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem artin_galois_prop_lem_2420 (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) {L : ℕ} {𝓗 : AbelianHeightsNs14 (g + r) ℤ → Prop} (ω z : E) {U U' : ArtinGaloisFramesNs (g + r) → F}
    {V V' : ArtinGaloisFramesNs (g + r) → F'} (hU : ∀ x, MatrixLinearNs2108 L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : MatrixLinearSizeNs2 g r M} (p : CoreArithmeticNs170 L 𝓗 (ι ω) (ι z) U U' O t) : CoreArithmeticNs170 L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := val_exists_lem_34 ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (hU _ ((artin_galois_iff_lem_830 hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← mvpoly_poly_eq_lem_1986, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← polynomial_rings_eq_lem_4406, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (hU _ (artin_galois_eq_lem_10094 ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← mvpoly_poly_eq_lem_1986, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← polynomial_rings_eq_lem_4406, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : AbelianHeightsNs14 G ℤ}
theorem coprime_zmod_eq_lem_2 : CoreArithmeticNs1194 l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ CoreArithmeticNs4000.rho l x = (s : ZMod l) • CoreArithmeticNs4000.rho l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => CoreArithmeticNs4000.matrix_zmod_iff_lem_18.trans (by rw [CoreArithmeticNs4000.matrix_zmod_iff_lem])
theorem coprime_eq_lem_14 : CoreArithmeticNs1194 l b x x := coprime_zmod_eq_lem_2.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem artin_galois_eq_lem_2188 (h : CoreArithmeticNs1194 l b x y) (h' : CoreArithmeticNs1194 l b y z) : CoreArithmeticNs1194 l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := coprime_zmod_eq_lem_2.1 h
  obtain ⟨s', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := coprime_zmod_eq_lem_2.1 h'
  exact coprime_zmod_eq_lem_2.2 ⟨s * s', a1.mul_left mvpoly_poly_eq_lem_1986, fun e => by rw [a2 e, polynomial_rings_eq_lem_4406 e, mul_one], by rw [a3, polynomial_rings_eq_lem_3516, smul_smul, Int.cast_mul]⟩
theorem artin_galois_eq_lem_9672 (h : CoreArithmeticNs1194 l b x y) : CoreArithmeticNs1194 l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := coprime_zmod_eq_lem_2.1 h
  cases b
  · refine coprime_zmod_eq_lem_2.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact coprime_zmod_eq_lem_2.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem artin_galois_eq_lem_4528 (h : CoreArithmeticNs1194 l b x y) (A B : AbelianHeightsNs14 G ℤ) : CoreArithmeticNs1194 l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := coprime_zmod_eq_lem_2.1 h
  exact coprime_zmod_eq_lem_2.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem artin_galois_prop_lem_2730 {L : ℕ} {𝔲 : Sub r} {T T' : ArtinGaloisNs1088 (g + r)} {t : MatrixLinearSizeNs2 g r M} (a b : AbelianHeightsNs14 (g + r) ℤ) (h : CoreArithmeticNs1194 L t.isLeft a b)
    (p : submoduleMatrixDef L 𝔲 T T' t b) : submoduleMatrixDef L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := coprime_zmod_eq_lem_2.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := p A hA <;> replace polynomial_rings_eq_lem_4406 := CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 polynomial_rings_eq_lem_4406
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, mvpoly_poly_eq_lem_1986, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 ?_⟩
    · rw [show combinatoricsGraphDef_32 (s • B) = (s : ℚ) • combinatoricsGraphDef_32 B by
        ext i j; simp only [combinatoricsGraphDef_32, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ mvpoly_poly_eq_lem_1986
    · rw [CoreArithmeticNs4000.matrix_zmod_iff_lem, ← polynomial_rings_eq_lem_4406]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem artin_galois_exists_lem_674 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)) (t : MatrixLinearSizeNs2 g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    IsIntegralExistsPred ρ κ R (x * γ) t = A * IsIntegralExistsPred ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [IsIntegralExistsPred, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [IsIntegralExistsPred, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem poly_eq_of_sum_lem {Γ : Type} [Group Γ] {K c : ℕ} {lam h_step_hyp_60558 : Γ → Prop} (h : ArtinGaloisClosureNs K c lam) (d : Γ)
    (e : ∀ γ, h_step_hyp_60558 γ → lam (γ * d)) : ArtinGaloisClosureNs K c h_step_hyp_60558 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem mvpoly_poly_tot_deg_le_lem_88 {MatrixLinearNs904 : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ MatrixLinearNs904) : MatrixLinearNs904.totalDegree ≤ (mvpolyPolyMvpolyDef_4 MatrixLinearNs904).totalDegree := by
  have : MvPolynomial.X 0 * MatrixLinearNs904 = MvPolynomial.rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_4 MatrixLinearNs904) := by
    rw [mvpolyPolyMvpolyDef_4, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left MatrixLinearNs904 (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem artin_galois_prop_lem_1366 {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : ArtinGaloisNs1088 (g + r)} {t : MatrixLinearSizeNs2 g r M} (h : CoreArithmeticNs96 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    CoreArithmeticNs96 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : MatrixLinearNs1768 g r M m} {c₀ : MatrixLinearNs1568 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem artin_galois_prop_of_mvpoly_poly_lem_388 {c Y Y' : ℕ} {MatrixLinearNs904 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))}
    {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)} (h : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (hY : Y ≤ Y') : CoreArithmeticNs1612 I c₀ T ξ c Y' MatrixLinearNs904 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with IsNormLePred22 := { h.IsNormLePred22 with
    size := ⟨h.IsNormLePred22.size.1.trans hR, h.IsNormLePred22.size.2.trans (Real.exp_le_exp.2 hR)⟩
    val_fld_2222 := fun w => let ⟨A, a, b⟩ := h.IsNormLePred22.val_fld_2222 w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    artin_galois_eq_lem_3910 := fun Z IsConvexMeasureExistsPred82 p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.IsNormLePred22.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.IsNormLePred22.artin_galois_eq_lem_3910 Z IsConvexMeasureExistsPred82 p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a3 j
      ⟨α, mvpoly_poly_eq_lem_1986, fun x y => (polynomial_rings_eq_lem_4406 x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : CoreArithmeticNs3620 g r 𝕃)
def MatrixLinearNs1510 (c₀ : MatrixLinearNs1568 g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃) (q : TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = coreArithmeticDef_2886 (2 * l) k) ∧
    ∀ j a, MatrixLinearNs2108 l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃} {l : ℕ} {q q' : TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m)}
theorem artin_galois_eq_lem_7270 {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : CoreArithmeticNs1252 G c₀ e l T ξ (fun a => G.j (σ a)) p) : MatrixLinearNs1510 G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem artin_galois_eq_lem_7514 {k : ℕ} (ok : G.ConvexMeasureSitesNs2 I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : MatrixLinearNs1510 G c₀ ξ (l * k) σ q) : MatrixLinearNs1510 G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have linear_recurrence_eq_lem_476 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : coreArithmeticDef_2886 (2 * (l * k)) (k ^ 2 * i) = coreArithmeticDef_2886 (2 * l) i := by
      rw [coreArithmeticDef_2886, coreArithmeticDef_2886]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ linear_recurrence_eq_lem_476)]
    rw [G.j.injective ((a1 i).trans ((mvpoly_poly_eq_lem_1986 _).trans e).symm), h.2.1, e]
  · rw [← artin_galois_eq_lem_4276 l hk.pos, ← h.2.2 j _ (matrix_linear_mem_lem_1888 k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((polynomial_rings_eq_lem_4406 _).1.trans (artin_galois_eq_lem_4276 l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((polynomial_rings_eq_lem_4406 _).2.trans (artin_galois_eq_lem_4276 l hk.pos _ _ a)).symm)]
theorem artin_galois_mem_lem_1146 (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem artin_galois_iff_lem_616 (j : Bool) {a : ArtinGaloisFramesNs (g + r)} (h : MatrixLinearNs2108 l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem mvpoly_poly_val_iff_lem_6 (h : MatrixLinearNs1510 G c₀ ξ l σ q) (h' : MatrixLinearNs1510 G c₀ ξ l σ' q') : tensor_liouville_le_lem_2 (G.K l T ξ) σ = tensor_liouville_le_lem_2 (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, MatrixLinearNs2108 l a → matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 j q.1) a = matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (artin_galois_mem_lem_1146 i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (artin_galois_iff_lem_616 j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (CoreArithmeticNs98 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem val_iff_lem_60 (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) (I : MatrixLinearNs1768 g r M m) {O : ValuationSubring ℂ} (h : MatrixLinearNs1510 G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : MatrixLinearSizeNs2 g r M),
      CoreArithmeticNs170 l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem (O.comap G.j) σ') t ↔
        CoreArithmeticNs170 l 𝓗 (q.2 I.ζ) (q.2 I.z) (matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 false q.1)) (matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 true q.1)) O t := by
  let ι := G.j.comp (tensor_liouville_le_lem_2 (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(val_exists_lem_34 (tensor_liouville_le_lem_2 (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, artin_galois_mem_lem_1146 I.z⟩), fun 𝓗 t =>
    ⟨artin_galois_prop_lem_2420 (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, artin_galois_mem_lem_1146 I.ζ⟩ ⟨_, artin_galois_mem_lem_1146 I.z⟩ fun x hx =>
      ⟨⟨⟨_, artin_galois_iff_lem_616 false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, artin_galois_iff_lem_616 true hx⟩, rfl, h.2.2 true x hx⟩,
    artin_galois_prop_lem_2420 ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, artin_galois_mem_lem_1146 I.ζ⟩ ⟨_, artin_galois_mem_lem_1146 I.z⟩ fun x hx =>
      ⟨⟨⟨_, artin_galois_iff_lem_616 false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, artin_galois_iff_lem_616 true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
