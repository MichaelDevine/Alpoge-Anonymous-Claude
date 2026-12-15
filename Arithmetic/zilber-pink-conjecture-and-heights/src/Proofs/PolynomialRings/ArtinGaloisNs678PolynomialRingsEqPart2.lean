import Proofs.ArtinGalois.ArtinGaloisNs678ArtinGaloisEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}

theorem polynomial_rings_eq_lem_1976 (hA : IsArtinGaloisExistsPred200) (lw : Lw g M) {c₀ : MatrixLinearNs1568 g M} {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : AbelianHeightsNs16 M γ) {l : ℕ} (hl : 0 < l)
    {T T' : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) (h' : T' ∈ absDef_574 g r)
    (h_deriv_hyp_28 : OptimalSubvarieties.co M T' (none, c₀) ≠ 0) (e : ∀ a, MatrixLinearNs2108 l a → matrix_linear_le_lem_562 l c₀ T a = matrix_linear_le_lem_562 l c₀ T' a) (b : ArtinGaloisFramesNs (g + r)) (hb : MatrixLinearNs2108 l b) :
    matrix_linear_le_lem_562 l c₀ (arithmeticAction γ.1 T) b = matrix_linear_le_lem_562 l c₀ (arithmeticAction γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' h_deriv_hyp_28 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((artin_galois_iff_lem_830 hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : MatrixLinearNs1768 g r M m} {c₀ : MatrixLinearNs1568 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {MatrixLinearNs904 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))}
  {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)} {G : CoreArithmeticNs3620 g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃}
theorem ncard_le_lem_110 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (artin_galois_le_lem_818 : IsMatrixLinearIffPred48) (hA : IsArtinGaloisExistsPred200) (h_eq_hyp_1224 : MatrixLinearNs2372.ComplexAnalyticNs108.NcardStruct14) (h_le_hyp_10746 : MatrixLinearNs2372.ComplexAnalyticNs108.DisjointNcardStruct) (lw : Lw g M)
    (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (CoreArithmeticNs98 T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (polynomial_rings_eq_lem_1228 : ∀ i γ, MatrixLinearNs1510 G c₀ ξ l (σ i γ) (IsAbsEqPred26 γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[CoreArithmeticNs98 T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, ArtinGaloisClosureNs K c' fun γ => tensor_liouville_le_lem_2 (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => tensor_liouville_le_lem_2 (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => tensor_liouville_le_lem_2 (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := polynomial_rings_lt_lem_180 lw
  have mem : ∀ i (γ : Γ), (w, IsAbsEqPred26 γ.1 (q i)) ∈ 𝒮 := fun i γ => C.IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, norm_abs_exists_lem_4 j (IsAbsEqPred26 (x * a).1 (q i)).1 = arithmeticAction (ρ j x).1 (norm_abs_exists_lem_4 j (IsAbsEqPred26 a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m) => norm_abs_exists_lem_4 j y.1) (matrix_eq_lem_114 h_step_hyp_16924 C x a (hq i))).trans (polynomial_rings_eq_lem_264 h_step_hyp_16924 artin_galois_le_lem_818 C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), tensor_liouville_le_lem_2 (G.K l T ξ) (σ i a) = tensor_liouville_le_lem_2 (G.K l T ξ) (σ i' b) →
      tensor_liouville_le_lem_2 (G.K l T ξ) (σ i (x * a)) = tensor_liouville_le_lem_2 (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [mvpoly_poly_val_iff_lem_6 (polynomial_rings_eq_lem_1228 _ _) (polynomial_rings_eq_lem_1228 _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact polynomial_rings_eq_lem_1976 hA lw (C.st j x) hl (polynomial_rings_ne_zero_lem_224 C j (mem i a)).1 (polynomial_rings_ne_zero_lem_224 C j (mem i a)).2.1 (polynomial_rings_ne_zero_lem_224 C j (mem i' b)).1
      (polynomial_rings_ne_zero_lem_224 C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, MatrixLinearNs1458⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.convex_measure_eq_lem_6736 ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine h_le_hyp_10746 _ k K c' (fun i => Set.range fun γ => tensor_liouville_le_lem_2 (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    h_eq_hyp_1224 Γ _ (fun γ => tensor_liouville_le_lem_2 (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (mvpoly_poly_val_iff_lem_6 (polynomial_rings_eq_lem_1228 _ _) (polynomial_rings_eq_lem_1228 _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (polynomial_rings_mem_lem_370 C j h)
    rw [mul]
    exact congrFun ((a1 _ (polynomial_rings_ne_zero_lem_224 C j (mem i a)).1 (polynomial_rings_ne_zero_lem_224 C j (mem i a)).2.1 l hl).2 (MatrixLinearNs1458 h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem polynomial_rings_eq_lem_2142 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (artin_galois_le_lem_818 : IsMatrixLinearIffPred48) (val_fld_6038 : MatrixLinearNs1428.MatrixZmodStruct) : IsArtinGaloisEqPred1448 := by
  intro h_step_hyp_54846 h_step_hyp_38036 h_step_hyp_39622 h_step_hyp_63408 h_step_hyp_1770 val_fld_2644 h_step_hyp_36030 hA h_step_hyp_21178 h_step_hyp_45604 h_step_hyp_13296 h_eq_hyp_1224 h_le_hyp_10746 g r M m n lw
  classical
  have M0 := polynomial_rings_lt_lem_180 lw
  obtain ⟨C', c1, h_step_hyp_38036⟩ := h_step_hyp_38036 g r M m n lw
  obtain ⟨matrix_linear_eq_lem_12938, h_step_hyp_54846⟩ := h_step_hyp_54846 g r M c1 (Fin n)
  obtain ⟨cH, h_step_hyp_39622⟩ := h_step_hyp_39622 g r M m n lw
  refine ⟨C', (c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + M + matrix_linear_eq_lem_12938 + 1, fun X => ?_⟩
  by_cases PolynomialRingsNs1210 : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (PolynomialRingsNs1210 hD.two).elim⟩
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_le_hyp_7826 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_step_hyp_54846⟩ := h_step_hyp_54846 (X ^ (c1 + 1)) (PolynomialRingsNs1210.trans h_le_hyp_7826)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_le_hyp_8720 IsConvexMeasureExistsPred82 hu hrk => ?_⟩
  obtain ⟨MatrixLinearNs904, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, witt_subspace_eq_lem_3180⟩ :=
    h_step_hyp_38036 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD h_le_hyp_8720 ((tensorPower (by omega)).trans IsConvexMeasureExistsPred82)
  replace hC := artin_galois_prop_of_mvpoly_poly_lem_388 hC (tensorPower (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, convex_measure_exists_lem_240, R, hP, hG⟩ := h_step_hyp_54846 (Fin m) (mvpolyPolyMvpolyDef_4 MatrixLinearNs904) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) MatrixLinearNs904, by simp [mvpolyPolyMvpolyDef_4]⟩ hC.IsNormLePred22
  have hL := val_fld_2644 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixLinearNs904 𝒮 Γ ρ s₀ y k β convex_measure_exists_lem_240 R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) q) → CoreArithmeticNs3758 ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨CoreArithmeticNs1070, h_step_hyp_13798, h_step_hyp_52570, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (artin_galois_prop_lem_1366 ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have artinGaloisDef_1498 : MatrixLinearNs904.totalDegree ≤ X ^ (c1 + 1) := (mvpoly_poly_tot_deg_le_lem_88 hC.nd).trans (by exact_mod_cast hC.IsNormLePred22.size.1)
  refine .inr ⟨MatrixLinearNs904, CoreArithmeticNs1070, hC.nd, artinGaloisDef_1498.trans (tensorPower (by omega)), h_step_hyp_13798, (MatrixLinearNs2372.ComplexAnalyticNs108.artin_galois_le_of_exp_lem PolynomialRingsNs1210 h_step_hyp_52570).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp idealNormIdealDiscrDef_2 val_fld_4726 => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp idealNormIdealDiscrDef_2
  have MvpolyPolyIdealStruct146 : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (tensorPower (Nat.le_add_right M (c1 + 1)))
    have b := tensorPower (Nat.le_add_left (c1 + 1) M)
    have d := tensorPower (show M + (c1 + 1) + 1 ≤ (c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + M + matrix_linear_eq_lem_12938 + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have CoreArithmeticNs3500 : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have MatrixLinearNs2180 : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, tensor_liouville_eq_lem_620, IsMatrixLinearEqPred1310, h_step_hyp_27448, h_eq_hyp_2228⟩ := h_step_hyp_13296 n s₀ y hP.pos hP.ind
  have uH := h_eq_hyp_2228.1
  obtain ⟨q₀, hq₀⟩ := val_fld_6038 _ _ _ _ 𝒮 Γ hC.IsNormLePred22.polynomial_rings_iff_lem_290 hC.IsNormLePred22.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, ideal_prime_val_lt_lem, mvpoly_poly_submodule_exists_lem_6⟩ := h_step_hyp_1770 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixLinearNs904 𝒮 Γ ρ hD hC _ hq₀ tensor_liouville_eq_lem_620
  obtain ⟨hφ, hσ, hst⟩ := mvpoly_poly_submodule_exists_lem_6 _ CoreArithmeticNs3500 (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, e1⟩ := hφ s hs
  have eT : (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) = fun j => val ev (T j) := funext fun j =>
    (mvpoly_poly_le_lem_312 (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) j).symm.trans (by rw [← e1.1, s1, mvpoly_poly_le_lem_312])
  obtain ⟨-, iU, fL, -, sub, -⟩ := h_step_hyp_39622 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD CoreArithmeticNs3500 ok
  obtain ⟨-, -, fl, -⟩ := h_step_hyp_39622 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have matrix_linear_eventually_lem_124 : CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) (IsMatrixLinearEqPred1310.comap G.j) := fun x => by
    have e : G.j (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 (fun i => convex_measure_eq_lem_4730 s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvpolyPolyDef_146 T) = mvpolyPolyDef_146 fun i => convex_measure_eq_lem_4730 s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun ideal_prime_val_lt_lem (finSuccEquiv n i)
        rw [mvpoly_poly_le_lem_312] at this
        simpa [mvpolyPolyDef_146] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (h_step_hyp_27448 x).1), ?_⟩
    rw [← (h_step_hyp_27448 x).2, ← e]
    exact (val_exists_lem_34 (RingHom.id 𝕃) G.j (O := IsMatrixLinearEqPred1310.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (convex_measure_eq_lem_4730 s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH
  choose σ σa h_step_hyp_22800 using fun i (γ : Γ) => hσ _ (hC.IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃} {q}, MatrixLinearNs1510 G c₀ ξ (l ^ n₀) s' q → MatrixLinearNs1510 G c₀ ξ l s' q := fun h =>
    artin_galois_eq_lem_7514 (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have zmodDef_206 : ∀ i γ, MatrixLinearNs1510 G c₀ ξ (l ^ n₀) (σ i γ) (IsAbsEqPred26 γ.1 (β i u₀)) := fun i γ => artin_galois_eq_lem_7270 MatrixLinearNs2180 (h_step_hyp_22800 i γ)
  have abelian_heights_le_lem_94 : ∀ s' : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, MatrixLinearNs1510 G c₀ ξ (l ^ n₀) s' (IsAbsEqPred26 γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : convex_measure_eq_lem_4730 s₀ y u₀ = w := ideal_prime_val_lt_lem.trans (by simpa only [CurveReduction.artin_galois_eq_lem_5568] using up.1.symm)
    obtain ⟨β', mvpoly_poly_eq_lem_1986, rfl⟩ := hP.monoAbsDef u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' mvpoly_poly_eq_lem_1986
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ artin_galois_eq_lem_7270 MatrixLinearNs2180 up⟩
  have matrix_linear_le_of_matrix_lem_2 : ∀ i, IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1 → CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have polynomial_rings_eq_lem_3548 := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := h_step_hyp_45604 _ s₀ y _ polynomial_rings_eq_lem_3548 ⟨u₀, uH, fun e => polynomial_rings_ne_zero_lem_406 hC (hq i) (by
      rw [(mvpoly_poly_eq_lem_2044 hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_eq_hyp_2228.2.2 _ _ _ _ (MatrixLinearNs2372.ComplexAnalyticNs108.poly_exp_le_lem s₀ y).1 polynomial_rings_eq_lem_3548 (MatrixLinearNs2372.ComplexAnalyticNs108.poly_exp_le_lem s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have core_arithmetic_eq_lem_12530 := fun i (γ : Γ) n₁ 𝓗 (h : IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_hyp_36030 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixLinearNs904 𝒮 Γ ρ s₀ y k β convex_measure_exists_lem_240 R i γ (κ i) u₀ IsMatrixLinearEqPred1310 l n₁ 𝓗 hD hC hP h_eq_hyp_2228 h
      (matrix_linear_le_of_matrix_lem_2 i h) lp MvpolyPolyIdealStruct146
  have h_eq_hyp_4510 := fun i γ => core_arithmetic_eq_lem_12530 i γ 1
  simp only [pow_one] at h_eq_hyp_4510
  let 𝓗 : Fin k → AbelianHeightsNs14 (g + r) ℤ → Prop := fun i a => IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', CoreArithmeticNs1194 l t.isLeft a
    (IsIntegralExistsPred ρ (κ i) (R i) γ' t) ∧ submoduleMatrixDef (l ^ n₀) 𝔲 (norm_abs_exists_lem_4 false s.2.1) (norm_abs_exists_lem_4 true s.2.1) t (IsIntegralExistsPred ρ (κ i) (R i) γ' t)
  have h_step_hyp_49222 : ∀ i a b, CoreArithmeticNs1194 l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', artin_galois_eq_lem_2188 h h2, h3⟩
  choose 𝓑 h_finite_hyp_156 using fun i => MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_exists_lem_2 fun ι : G.K l T ξ →ₐ[CoreArithmeticNs98 T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ IsMatrixLinearEqPred1310.comap G.j ↔ ι a ∈ IsMatrixLinearEqPred1310.comap G.j) ∧ (IsMatrixLinearEqPred1310.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      CoreArithmeticNs170 l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem (IsMatrixLinearEqPred1310.comap G.j) s') t
  have sat : ∀ i, IsSaturated (IsMatrixLinearEqPred1310.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (h_finite_hyp_156 i ι).1 h
    exact (h_finite_hyp_156 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_exists_lem_2 fun ι : G.K l T ξ →ₐ[CoreArithmeticNs98 T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = tensor_liouville_le_lem_2 _ σ
  have hI' : (⋃ i, Set.range fun γ => tensor_liouville_le_lem_2 (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := abelian_heights_le_lem_94 s' h1
      exact ⟨i, γ, (mvpoly_poly_val_iff_lem_6 (down (zmodDef_206 i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have card_le_of_mvpoly_poly_lem_20 : ∀ i, (𝓑 i).card * K ≤ matrix_linear_eq_lem_12938 * Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := fun i => by
    have h_step_hyp_10374 : ∀ i' γ, tensor_liouville_le_lem_2 (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (IsIntegralExistsPred ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (h_finite_hyp_156 i _).1 h
      have b := val_iff_lem_60 hA lw I (down (zmodDef_206 i' γ)) a1
      exact (h_eq_hyp_4510 i' γ _ (b.1.1 a2) (h_step_hyp_49222 i)).1 ((b.2 _ _).1 a3)
    have u := ncard_le_lem_110 (K := K) (c' := matrix_linear_eq_lem_12938) h_step_hyp_16924 artin_galois_le_lem_818 hA h_eq_hyp_1224 h_le_hyp_10746 lw hC lp.pos hq (fun i γ => down (zmodDef_206 i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, tensor_liouville_le_lem_2 (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := h_step_hyp_10374 i' a ha
        refine poly_eq_of_sum_lem (hF i (matrix_linear_le_of_matrix_lem_2 i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h_step_hyp_10374 i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := artin_galois_exists_lem_674 ρ t (γ * a⁻¹)
        have := artin_galois_eq_lem_4528 a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', artin_galois_eq_lem_2188 (artin_galois_eq_lem_9672 this) polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (h_step_hyp_21178 n 𝕃 T hb (G.K l T ξ) _ I₀ matrix_linear_eventually_lem_124 hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ matrix_linear_eq_lem_12938 * I₀.card * Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, IsMatrixLinearEqPred1310.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      mvpoly_poly_eq_lem_994 := fun i => by rw [← e1.2.1 i, witt_subspace_eq_lem_3180]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    h_step_hyp_63408 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixLinearNs904 𝒮 Γ ρ G l hD hC lo ok, matrix_linear_eventually_lem_124, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨witt_subspace_mem_lem_138 p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      witt_subspace_mem_lem_138 p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => card_le_of_mvpoly_poly_lem_20 i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact tensorPower (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_exists_lem_2 fun ι : G.K (l ^ n₀) T ξ →ₐ[CoreArithmeticNs98 T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = tensor_liouville_le_lem_2 _ σ
    obtain ⟨ι, h1, h2⟩ := (h_step_hyp_21178 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ matrix_linear_eventually_lem_124 hI₁).1 (tensor_liouville_le_lem_2 _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := abelian_heights_le_lem_94 s₁ h3
    have b := val_iff_lem_60 hA lw I v h2
    have b' := val_iff_lem_60 (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun IsMatrixLinearExistsPred212 => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (h_finite_hyp_156 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((h_eq_hyp_4510 i γ _ ac (h_step_hyp_49222 i)).2 ⟨ac, γ, coprime_eq_lem_14, (core_arithmetic_eq_lem_12530 i γ n₀ _ ac artin_galois_prop_lem_2730).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((core_arithmetic_eq_lem_12530 i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 IsMatrixLinearExistsPred212
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
