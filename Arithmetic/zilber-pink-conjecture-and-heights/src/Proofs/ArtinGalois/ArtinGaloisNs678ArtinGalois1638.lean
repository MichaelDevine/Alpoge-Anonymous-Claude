import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.PolynomialRings.ComplexAnalyticNs108MvpolyPolyExists
import Proofs.CoreArithmetic.ComplexAnalyticNs108PrimeExistsPred194
import Proofs.PolynomialRings.CurveReductionPolynomialRingsExists
import Proofs.PolynomialRings.ArtinGaloisNs678PolynomialRingsEqPart2
import Proofs.ArtinGalois.KArtinGalois1366
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_1638 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (artin_galois_le_lem_818 : IsMatrixLinearIffPred48) (val_fld_6038 : MatrixLinearNs1428.MatrixZmodStruct) : IsMvpolyPolyExpExistsPred2 → IsFinrankExistsPred162 → IsMvpolyPolyEqPred38 → IsArtinGaloisExistsPred150 → IsArtinGaloisExistsPred322 → IsPrimeValLtPred2 → IsArtinGaloisExistsPred200 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyFinrankIffPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyValIffPred4 →
  MatrixLinearNs2372.ComplexAnalyticNs108.NcardStruct14 → MatrixLinearNs2372.ComplexAnalyticNs108.DisjointNcardStruct → IsMvpolyPolyFinrankExistsPred84 := by
  intro h_step_hyp_54846 h_step_hyp_39622 h_step_hyp_63408 h_step_hyp_1770 val_fld_2644 h_step_hyp_36030 hA h_step_hyp_21178 h_step_hyp_45604 h_step_hyp_13296 h_eq_hyp_1224 h_le_hyp_10746 g r M m n lw R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀ hn₀ h_step_hyp_38036
  classical
  have M0 := polynomial_rings_lt_lem_180 lw
  obtain ⟨C', c1, h_step_hyp_25192, h_step_hyp_43520, h_step_hyp_38036⟩ := h_step_hyp_38036 m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨matrix_linear_eq_lem_12938, h_step_hyp_15840, h_step_hyp_54846⟩ := h_step_hyp_54846 g r M c1 (Fin n) _ (hB₀.E 10) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 hg₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 hr₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 h_step_hyp_8892) h_step_hyp_43520
    (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_15840 h_step_hyp_54846
  obtain ⟨cH, h_step_hyp_39622⟩ := h_step_hyp_39622 g r M m n lw
  refine ⟨C', (c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + M + matrix_linear_eq_lem_12938 + 1, h_step_hyp_25192, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun X => ?_⟩
  by_cases PolynomialRingsNs1210 : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (PolynomialRingsNs1210 hD.two).elim⟩
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_le_hyp_7826 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_step_hyp_22658, h_step_hyp_54846⟩ := h_step_hyp_54846 (X ^ (c1 + 1)) (PolynomialRingsNs1210.trans h_le_hyp_7826)
  refine ⟨B₀, ArtinGaloisNs298.R.shift (c := c1 + 1) (hB₀.E 54) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _) (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
    Nat.lt_two_pow_self.le h_step_hyp_22658, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_le_hyp_8720 IsConvexMeasureExistsPred82 hu hrk => ?_⟩
  clear h_step_hyp_22658 h_step_hyp_25192 h_step_hyp_43520 h_step_hyp_15840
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
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548 MvPolynomial
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108.I (card_prod_mem_lem_46)
variable {g r M m : ℕ}
theorem combinatorics_graph_eq_lem_6300 (h : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_step_hyp_8892 : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : MatrixLinearNs1768 g r M m) t, ArtinGaloisNs80 S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, h_le_hyp_3574, H⟩ := h m R₀ hB₀ hm₀
  have h_eq_hyp_8764 := ArtinGaloisNs298.R.card_le_lem_370 hB₀ hg₀ hr₀ h_step_hyp_8892
  obtain ⟨c', h_step_hyp_29458, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add (CoreArithmeticNs1418.ArtinGaloisNs394.const (Fintype.card (tensorLiouvilleDef_74 g r M) + 1))).pow c)
  refine ⟨c', (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_hyp_29458]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h core_arithmetic_le_lem_5742 IsConvexMeasureExistsPred82 => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, h_val_hyp_172⟩ : ∃ Y, Y = X + (Fintype.card (tensorLiouvilleDef_74 g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X core_arithmetic_le_lem_5742).trans IsConvexMeasureExistsPred82⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, MatrixLinearNs1270 f D B → MatrixLinearNs1270 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_val_hyp_172 _ (((p.mono d le_rfl).core_arithmetic_prop_lem_12 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := MatrixLinearNs1270.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (card_prod_mem_lem_46 T I.u)) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (card_prod_mem_lem_46 T I.u')) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).core_arithmetic_prop_lem_12 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).core_arithmetic_prop_lem_12 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, h1, h2, h3, h4, q⟩
    refine ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (MatrixLinearNs1270.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := matrix_linear_ne_zero_lem_334 c
      have := matrix_linear_ne_zero_lem_334 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) MatrixLinearNs1270.mvpoly_poly_eq_lem (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem artin_galois_le_lem_3616 (n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : matrix_linear_eq_lem_12938 ≤ R₀) (h_le_hyp_11920 : combinatoricsGraphDef_290 ≤ R₀)
    (b₆ : polynomial_rings_prop_lem_1164 ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164 → N ≤ (X + l) ^ matrix_linear_eq_lem_12938 →
    diffOnDiffProdDef n c2 combinatoricsGraphDef_290 X l ((X + l) ^ matrix_linear_eq_lem_12938) N ≤ X ^ c := by
  have hR : CoreArithmeticNs1418.ArtinGaloisNs394 _ (artinGaloisDef_1580 n) := ((CoreArithmeticNs1418.ArtinGaloisNs394.const _).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have hK : CoreArithmeticNs1418.ArtinGaloisNs394 _ (convexMeasureDef_680 n c2) := ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2).mul (hR.mul (((CoreArithmeticNs1418.ArtinGaloisNs394.const (n + 4)).add
    (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).mul hR)).pow n))).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)
  have hY : CoreArithmeticNs1418.ArtinGaloisNs394 _ (mvpolyPolyDef_312 n c2) := (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add hK).pow c2).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2)).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6
  have hl : CoreArithmeticNs1418.ArtinGaloisNs394 _ fun X => mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164 := hY.pow polynomial_rings_prop_lem_1164
  have hW := (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add hl).pow matrix_linear_eq_lem_12938
  obtain ⟨coreArithmeticDef_1054, h_step_hyp_17892, hW⟩ : ∃ c, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧ CoreArithmeticNs1418.ArtinGaloisNs394 c fun X => (X + mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164) ^ matrix_linear_eq_lem_12938 := by
    refine ⟨_, ?_, hW⟩
    exact (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 2)).pow combinatoricsGraphDef_290
  have hD := (CoreArithmeticNs1418.ArtinGaloisNs394.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, h_step_hyp_29458, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((hW.mul hD).add (hW.mul (hE.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)))).add
    (((hE.add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul hD)).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)).add hl)).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow c2)
  refine ⟨c, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_hyp_29458]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ matrix_linear_eq_lem_12938 ≤ (X + mvpolyPolyDef_312 n c2 X ^ polynomial_rings_prop_lem_1164) ^ matrix_linear_eq_lem_12938 := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at h4
  unfold diffOnDiffProdDef artinGaloisDef_1418
  beta_reduce
  gcongr
theorem artin_galois_le_lem_46 (h_log_hyp_334 : CurveReduction.IsMvpolyPolyFinrankExistsPred52) (hST : CurveReduction.PolynomialRingsStruct424) (h_step_hyp_53104 : IsMvpolyPolyFinrankExistsPred84) (hH : IsArtinGaloisExistsPred312) (h_step_hyp_34814 : IsValNeZeroPred2) (h_step_hyp_12670 : MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78) (h_step_hyp_4426 : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred)
    (h_step_hyp_20466 : IsValNormNeZeroPred) (hW : CoreArithmeticNs3752) (hP : MatrixLinearNs2372.ComplexAnalyticNs108.IsPrimeExistsPred194) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (h_step_hyp_8892 : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (h_step_hyp_9956 : MatrixLinearNs952 g r M R₀) :
    ∃ C c : ℕ, C ≤ CoreArithmeticNs1418.E 10 R₀ ∧ c ≤ CoreArithmeticNs1418.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ CoreArithmeticNs1418.E 22 (CoreArithmeticNs1418.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) (t : MatrixLinearSizeNs2 g r M)
    (T₁ T₂ : ArtinGaloisNs1088 (g + r)) (𝔲 : Sub r) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : mvpolyPolyDef_588 T →+* ℂ) (N : ℕ), PolynomialRingsNs280 I C t (fun i => y i) X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → PolynomialRingsNs2078 𝔲 → Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₁) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₂) → CoreArithmeticNs96 𝔲 (X ^ c) B T₁ T₂ t ∨
    ConvexMeasureNs1494 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → CoreArithmeticNs3660 (l ^ n) (submoduleMatrixDef (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (matrix_linear_le_lem_562 (l ^ n) c₀ T₁)
          (matrix_linear_le_lem_562 (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_step_hyp_25192, h_step_hyp_10628, h_step_hyp_53104⟩ := h_step_hyp_53104 g r M m n lv R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀ hn₀ h_step_hyp_9956
  obtain ⟨matrix_linear_eq_lem_12938, h_step_hyp_15840, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀ hn₀
  obtain ⟨combinatoricsGraphDef_290, h_step_hyp_6648, h_log_hyp_334⟩ := h_log_hyp_334 n R₀ hB₀ hn₀
  obtain ⟨polynomial_rings_prop_lem_1164, h_step_hyp_43938, hP⟩ := hP R₀ hB₀
  obtain ⟨c, h_le_hyp_3574, hc⟩ := artin_galois_le_lem_3616 n c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 _ (hB₀.E 54) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 54 hn₀) h_step_hyp_10628 (CoreArithmeticNs1418.up h_step_hyp_15840) (CoreArithmeticNs1418.up h_step_hyp_6648) (CoreArithmeticNs1418.up h_step_hyp_43938)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_3574
  refine ⟨C, c, h_step_hyp_25192, h_le_hyp_3574, fun X => ?_⟩
  obtain ⟨B₀, h_step_hyp_22658, h_step_hyp_53104⟩ := h_step_hyp_53104 X
  refine ⟨B₀, h_step_hyp_22658, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat IsConvexMeasureExistsPred82 MX IsMatrixSumEqPred2 rk => ?_⟩
  clear h_step_hyp_22658 h_step_hyp_25192 h_le_hyp_3574 h_step_hyp_10628 h_step_hyp_15840 h_step_hyp_6648 h_step_hyp_43938
  have PolynomialRingsNs1210 := hd.two
  have norm_le_lem_26 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X PolynomialRingsNs1210 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_hyp_53104 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (convexMeasureDef_680 n c2 X) hd hat (norm_le_lem_26.trans IsConvexMeasureExistsPred82) IsMatrixSumEqPred2 rk with h | ⟨J, CoreArithmeticNs1070, matrix_eq_zero_lem_168, h_disjoint_hyp_26, h_step_hyp_13798, h_le_hyp_4398, hl⟩
  · exact .inl (artin_galois_prop_lem_1366 h (by exact_mod_cast norm_le_lem_26) le_rfl)
  right
  obtain ⟨l, lp, abelianHeightsDef_498, val_fld_2586, idealNormIdealDiscrDef_2⟩ := hP (mvpolyPolyDef_312 n c2 X) CoreArithmeticNs1070 (PolynomialRingsNs1210.trans (Nat.le_add_left _ _)) h_step_hyp_13798
    (h_le_hyp_4398.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have prop_fld_274 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) abelianHeightsDef_498
  obtain ⟨n₀, e, G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, O, B, n0, hd', ok, hto, hU, sep, matrix_linear_eventually_lem_124, hBc, sat, hB⟩ := hl l lp idealNormIdealDiscrDef_2
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) abelianHeightsDef_498)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N G l hd' odd ok
  obtain ⟨-, -, h_finite_hyp_108, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X PolynomialRingsNs1210 l _ val_fld_2586 hN
  have MatrixLinearNs996 : 0 < Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := Module.finrank_pos
  have CoreArithmeticNs2152 : 0 < (X + l) ^ matrix_linear_eq_lem_12938 := pow_pos (by omega) _
  have TensorLiouvilleNs132 : X ^ matrix_linear_eq_lem_12938 ≤ (X + l) ^ matrix_linear_eq_lem_12938 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, hψ, h_step_hyp_15252⟩ := h_log_hyp_334 L T hd'.mod.basis κ x ((X + l) ^ matrix_linear_eq_lem_12938) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono TensorLiouvilleNs132 (pow_le_pow_right₀ one_le_two TensorLiouvilleNs132)) matrix_eq_zero_lem_168 h_disjoint_hyp_26 sep matrix_linear_eventually_lem_124 sat
    (artin_galois_lt_lem_474 MatrixLinearNs996 CoreArithmeticNs2152 hBc)
  have IsPolyCoeffNatDegLePred6 : CurveReduction.deg_ne_lem T (ψ : L) ≤ Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) := convex_measure_le_lem_1108 _ ψ
  generalize Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) = N₁ at hF MatrixLinearNs996 hψ h_step_hyp_15252 IsPolyCoeffNatDegLePred6
  generalize (X + l) ^ matrix_linear_eq_lem_12938 = W at hF CoreArithmeticNs2152 hψ h_step_hyp_15252
  have coreArithmeticDef_430 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have core_arithmetic_le_lem_5014 : N₁ * W * artinGaloisDef_1580 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold artinGaloisDef_1580; ring
  rw [coreArithmeticDef_430] at hψ
  change CoreArithmeticNs1650 T (ψ : L) _ (2 ^ artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁) at hψ
  rw [core_arithmetic_le_lem_5014] at h_step_hyp_15252
  unfold diffOnDiffProdDef at hF
  have CoreArithmeticNs646 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_hyp_15252 CoreArithmeticNs646
  generalize artinGaloisDef_1418 n combinatoricsGraphDef_290 X W N₁ = E at hF hψ
  have x0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (ψ : L) ≠ 0 := fun e => polynomial_rings_eq_lem_1186 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ D E N₁ Z hd'.mod.indep hψ IsPolyCoeffNatDegLePred6 (by omega) (by omega) e))
  have z0 : val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((MatrixLinearNs1270.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have WittSubspaceNs1172 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_hyp_4426 m _ L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ψ D _ hd'.mod WittSubspaceNs1172 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_lt_hyp_310 : 0 < X * D := Nat.mul_pos (by omega) CoreArithmeticNs646
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 hW ((hW k).2.1 _ p0) (h_step_hyp_20466 k (Fin m) y (y I.z) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le WittSubspaceNs1172 (one_le_pow₀ one_le_two)) (Nat.mul_pos h_lt_hyp_310 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_step_hyp_54108 ⟨wittSubspaceDef_1018, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← val_iff_lem_312, e, val_iff_lem_312, map_natCast] at this
    have h_step_hyp_40882 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ wittSubspaceDef_1018 i)
    refine h_step_hyp_12670 m n L _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 matrix_linear_eventually_lem_124
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_step_hyp_40882 fun σ h1 h2 => ?_
    exact h_step_hyp_15252 _ ((hB σ h1).2 (h_step_hyp_34814 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N (l ^ n₀) _ G _ O' (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_step_hyp_40882
      (hM O' e l n₀ lp prop_fld_274 n0 (u l (Dvd.intro_left _ rfl))) (polynomial_rings_prop_lem_1022 matrix_linear_eventually_lem_124 σ) ((val_iff_lem_312 _ O _).2 h1) h2 (hB σ h1).1))
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sqrtNormIntegralDef
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_lt_hyp_310
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := artin_galois_le_lem_3794 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have witt_subspace_eq_lem_2272 := log_le_lem_1356 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have witt_subspace_eq_lem_3180 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem artin_galois_prop_lem_188 : CurveReduction.IsMvpolyPolyAbsExistsPred50 → CurveReduction.IsMvpolyPolyFinrankExistsPred52 → CurveReduction.PolynomialRingsStruct424 → MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238 → IsMvpolyPolyFinrankExistsPred84 → IsArtinGaloisExistsPred312 → IsValNeZeroPred2 → MatrixLinearNs2372.ComplexAnalyticNs108.IsValExistsPred78 → MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankLogAbsExistsPred → IsValNormNeZeroPred → CoreArithmeticNs3752 →
  MatrixLinearNs2372.ComplexAnalyticNs108.IsPrimeExistsPred194 → IsFinrankExistsPred := by
  intro h2 h_log_hyp_334 hST h_step_hyp_28308 h_step_hyp_53104 hH h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_20466 hW hP g r M m lv R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀ h_step_hyp_9956
  obtain ⟨c1, h_step_hyp_43520, hR⟩ := combinatorics_graph_eq_lem_6300 h_step_hyp_28308 g r M m R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀
  obtain ⟨C, val_fld_5610, h_step_hyp_25192, h_le_hyp_1272⟩ : ∃ C, c1 ≤ C ∧ C ≤ CoreArithmeticNs1418.E 56 R₀ ∧ CoreArithmeticNs1418.E 56 R₀ ≤ C := ⟨_, CoreArithmeticNs1418.up h_step_hyp_43520, le_rfl, le_rfl⟩
  obtain ⟨C', h_step_hyp_58258, h2⟩ := h2 m C _ (hB₀.E 56) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 56 hm₀) h_step_hyp_25192
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_58258
  obtain ⟨c, h_step_hyp_29458, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.add (CoreArithmeticNs1418.ArtinGaloisNs394.const M)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const (2 * (g + r)))).pow C').pow (C + 1)
  have h_le_hyp_3574 : c ≤ CoreArithmeticNs1418.E 66 R₀ := (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 61) hB₀ ?_) (by norm_num); rw [h_step_hyp_29458]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
  clear h_step_hyp_29458
  refine ⟨CoreArithmeticNs1418.E 10 R₀, c, CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _, h_le_hyp_3574, fun P BinaryPolynomial => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz IsMatrixSumEqPred2 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P BinaryPolynomial
  have h0 := log_height_le_lem_88 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, MatrixLinearNs1222, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, complexAnalyticDef_64, MatrixLinearNs2232, mod, log_height_le_lem_26⟩
  · have CoreArithmeticNs3954 : 0 < G.natAbs := Int.natAbs_pos.2 MatrixLinearNs1222
    refine .inr (combinatorics_graph_le_lem_994 ((hW k).2.1 _ CoreArithmeticNs3954) (fun O ⟨wittSubspaceDef_1018, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 O wittSubspaceDef_1018 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_lem_1356 (a := P ^ c) CoreArithmeticNs3954 (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have PolynomialRingsNs1210 : 2 ≤ X := by omega
  obtain ⟨ArtinGaloisNs2926, cn, h_step_hyp_978, h_step_hyp_50210, core_arithmetic_mem_lem_832⟩ := artin_galois_le_lem_46 h_log_hyp_334 hST h_step_hyp_53104 hH h_step_hyp_34814 h_step_hyp_12670 h_step_hyp_4426 h_step_hyp_20466 hW hP g r M m n lv (polynomial_rings_lt_lem_180 lv) R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀
    (nm.le.trans hm₀) h_step_hyp_9956
  obtain ⟨ArtinGaloisNs2372, h_step_hyp_39020, core_arithmetic_mem_lem_832⟩ := core_arithmetic_mem_lem_832 X
  have hC := h_step_hyp_50210.trans h_le_hyp_1272
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left MatrixLinearNs2232 _)).trans hc
  rcases core_arithmetic_mem_lem_832 L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨PolynomialRingsNs1210, mod, log_height_le_lem_26, hR _ L _ _ X _ T ξ ev N' I t mod PolynomialRingsNs1210 (up _ val_fld_5610)
    (polynomial_rings_eq_lem_4416 (algebraMap k ℂ) his h_step_hyp_978 (by omega)), z0⟩ hat
    (up _ hC) (by omega) IsMatrixSumEqPred2 rk with h | h
  · exact .inl (artin_galois_prop_lem_1366 h top (CoreArithmeticNs1418.up (ArtinGaloisNs298.R.shift (hB₀.E 66) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _) h_le_hyp_3574
      ((MatrixLinearNs2232.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) h_step_hyp_39020)))
  · exact .inr (combinatorics_graph_le_lem_994 h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt complexAnalyticDef_64 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end OptimalSubvarieties.MatrixLinearNs1842.K
end
