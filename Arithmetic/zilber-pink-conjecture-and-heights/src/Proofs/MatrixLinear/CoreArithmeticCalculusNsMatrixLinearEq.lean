import Proofs.ArtinGalois.MixedShimuraArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1886MatrixLinearLe
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticCalculusNs
open Matrix Module PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806
open OptimalSubvarieties.MatrixLinearNs1842 (IsMvpolyPolyCoeffNeZeroPred)

variable {D : PolynomialRingsNs280} {x y x' y' : IsPolynomialRingsEqPred490 D.n ℝ} {U b : MatrixLinearNs1520 D.n}

theorem matrix_linear_eq_lem_156 (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.cen b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_linear_iff_lem_1120.1 (c hz') a ha, matrix_eq_lem_1910 z a', matrix_linear_iff_lem_1120.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem matrix_linear_le_lem_430 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {t : IsPolynomialRingsEqPred490 D.n ℤ} (nb : D.ArtinGaloisNs1668 b x) (p : MatrixLinearNs946 D b t x) (hU : U ≤ D.submoduleDef_14 x) : D.deriv_sum_eq_of_coeff_lem U ≤ D.cen b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, core_arithmetic_le_lem_4224, am, -⟩ := core_arithmetic_le_lem_6338 D b x nb
  have nm := (core_arithmetic_le_lem_6338 D _ x (abelian_heights_eq_lem_404 am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _)
    have h2 := matrix_linear_iff_lem_1038.1 hz _ (submodule_iff_lem_144 p.1)
    rwa [matrix_eq_lem_1910, matrix_linear_eq_lem_7996, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.submoduleDef_14 x ≤ (b ⊓ D.cen (D.submoduleDef_14 x)) ⊔ D.cen b := sInf_le ⟨matrix_linear_eq_lem_156 (matrix_linear_mem_lem_2098 nb nm).2.1 core_arithmetic_le_lem_4224.2.1 fun z hz =>
      matrix_linear_iff_lem_1120.2 fun a ha => matrix_linear_iff_lem_1120.1 hz a ha.1, by
    rw [matrix_linear_eq_lem_5590]
    refine Submodule.mem_sup.2 ⟨a, matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 ha φ, (ArtinGaloisNs1886.matrix_linear_iff_lem_232 nb.1).2 (p.2 _ (matrix_linear_iff_lem_1258.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← submodule_mem_lem_92, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, matrix_linear_iff_lem_1120.1 ha'.2 m (hU hm), zero_add, ← e, matrix_linear_eq_lem_7480, add_mulVec, matrix_linear_iff_lem_1120.1 hz' a ha.1, zero_add]
  exact core_arithmetic_le_lem_4224.2.1 z hz z' hz'

theorem matrix_linear_eq_lem_192 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) {t : IsPolynomialRingsEqPred490 D.n ℤ} {N N' : ℕ} (tb : D.CoreArithmeticNs236 b y) (lb : b ≤ D.submoduleDef_14 y)
    (w : x ∈ D.submoduleAbsDef b y) (p : MatrixLinearNs946 D b t x) (h_mem_hyp_1832 : D.CoreArithmeticNs236 U x) (h_eq_hyp_106 : U ≤ D.submoduleDef_14 x) (ne : U ≠ ⊥) (cont_sum_eq_lem_2 : D.SchemesCurvesNs30 b N) (matrix_linear_eq_lem_1834 : D.SchemesCurvesNs30 U N') :
    D.CoreArithmeticNs236 (b ⊔ U) y ∧ b ⊔ U ≤ D.submoduleDef_14 y ∧ b < b ⊔ U ∧ D.SchemesCurvesNs30 (b ⊔ U) (N * N') := by
  obtain ⟨core_arithmetic_eq_lem_9912, artin_galois_le_lem_2990, -⟩ := (val_fld_3346 D b y).2 tb
  replace core_arithmetic_eq_lem_9912 := core_arithmetic_eq_lem_9912 x w
  have c : U ≤ D.cen b := ((val_fld_3346 D U x).2 h_mem_hyp_1832).2.1.ge.trans (matrix_linear_le_lem_430 core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_9912.1 p h_eq_hyp_106)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((prod_mem_of_submodule_lem_12 D).2 x w.1).2.2 b artin_galois_le_lem_2990 _ (submodule_iff_lem_144 ha) _ (submodule_iff_lem_144 (c hz))
    rw [matrixLinearDef_2, WittSubspaceNs26.matrix_linear_mem_lem_958] at this
    exact_mod_cast this
  have core_arithmetic_eq_lem_17954 : D.CoreArithmeticNs236 (b ⊔ U) x := ⟨⟨w.1, matrix_linear_eq_lem_156 core_arithmetic_eq_lem_9912.1.2.1 h_mem_hyp_1832.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [matrix_linear_eq_lem_13676, mulVec_add, matrix_linear_eq_lem_5590]
      exact Submodule.add_mem_sup (core_arithmetic_eq_lem_9912.1.2.2 a ha) (h_mem_hyp_1832.1.2.2 z hz)⟩, fun V s h => sup_le
    (core_arithmetic_eq_lem_9912.2 V s ((inf_le_inf_right _ (matrix_linear_iff_lem_238.2 le_sup_left)).trans h))
    (h_mem_hyp_1832.2 V s ((inf_le_inf_right _ (matrix_linear_iff_lem_238.2 le_sup_right)).trans h))⟩
  refine ⟨((val_fld_3346 D _ x).2 core_arithmetic_eq_lem_17954).1 y ⟨tb.1.1, matrix_linear_iff_lem_238.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (h_eq_hyp_106.trans (sInf_le ⟨(matrix_linear_eq_lem_13516 tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos cont_sum_eq_lem_2.1 matrix_linear_eq_lem_1834.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (matrix_linear_iff_lem_238.2 lb w.2) (matrix_linear_eq_lem_13516 tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h_mem_hyp_1832.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, matrix_linear_le_lem_2040⟩ := cont_sum_eq_lem_2.2 a
    obtain ⟨p2, log_sum_prod_exists_lem, polynomial_rings_le_lem_1078⟩ := matrix_linear_eq_lem_1834.2 a
    have e : submoduleDef_248 ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • submoduleDef_248 p1 + (N : ℚ) • submoduleDef_248 p2 := by ext i; simp [submoduleDef_248]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ log_sum_prod_exists_lem), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := matrix_linear_le_lem_2040 r hr
    have a2 := polynomial_rings_le_lem_1078 z hz
    have a3 := o _ m1 z hz
    have polynomial_rings_le_lem_1128 := (matrix_linear_eq_lem_2948 _ _).trans (o r hr _ log_sum_prod_exists_lem)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * polynomial_rings_le_lem_1128

theorem core_arithmetic_eq_lem_13896 (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (m0 : MatrixLinearNs14) (pt : IsNormExistsPred54) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : PolynomialRingsNs1402) (C : D.LinearRecurrenceNs6) :
    ∃ (κ : ℕ) (R : Set (IsPolynomialRingsEqPred490 D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.CoreArithmeticNs236 U y → D.SchemesCurvesNs30 U X →
      ∃ x ∈ D.submoduleAbsDef U y, ∃ t, MatrixLinearNs946 D U t x ∧ ∃ Q : Finset (IsPolynomialRingsEqPred490 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.SchemesCurvesNs244 σ y y u → ∃ x' ∈ Q, ∃ v, C.SchemesCurvesNs244 σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E artin_galois_le_lem_820 using fun P => artin_galois_le_lem_820 D P c c0
  choose κ matrix_linear_le_lem_2088 using fun P P' => matrix_linear_le_lem_2088 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := ArtinGaloisNs1886.abs_le_lem_2110 D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.PolynomialRingsNs6 P c y}, re, fun y ⟨P, hP, hr⟩ U X convexMeasureDef_126 de => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := artin_galois_le_lem_820 P U y X hr convexMeasureDef_126.1 de
  obtain ⟨y₁, w, core_arithmetic_eq_lem_13896⟩ := t1 D t U y X v pt convexMeasureDef_126.1 ⟨de.1, coreArithmeticDef_584⟩
  choose Q IsZmodLePred10 hQ using fun P' => matrix_linear_le_lem_2088 P P' y U X (B * (A * X ^ 2) ^ 2) hr convexMeasureDef_126 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (core_arithmetic_eq_lem_15176 p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, core_arithmetic_eq_lem_13896, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (IsZmodLePred10 P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (ArtinGaloisNs1886.card_le_of_matrix_lem_2 le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := t2 D _ σ y u U _ y₁ mk convexMeasureDef_126 w core_arithmetic_eq_lem_13896
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (polynomial_rings_le_lem_1128 ▸ tr) r'⟩, _, ((m0 D (matrixLinearDef_1564 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem combinatorics_graph_le_lem_1486 (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {X : ℝ} : CoreArithmeticNs1070 D X y y' → CoreArithmeticNs1070 D X (arithmeticAction γ y) y' := by
  rintro ⟨U, N, convexMeasureDef_126, le, de, hN, δ, hδ, w, hw, rfl⟩
  have artinGaloisDef_260 := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := complex_analytic_eq_lem_634 D D _ U y ((lv D 3).2 γ artinGaloisDef_260) convexMeasureDef_126.1
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at im cm t
  exact ⟨_, N, t convexMeasureDef_126, (Submodule.map_mono le).trans cm.ge, WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩

variable {C : D.LinearRecurrenceNs6} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem matrix_linear_iff_lem_146 (h : σ (C.ζ 3) = C.ζ 3) (m : C.SchemesCurvesNs244 σ x x' u) : IsMvpolyPolyCoeffNeZeroPred (C.θ 3 x') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 x) i) :=
  funext fun _ => (ArtinGaloisNs1886.core_arithmetic_eq_lem_20128 ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem artin_galois_iff_lem_52 (hx : x ∈ D.X) (hy : y ∈ D.X) : IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) = IsMvpolyPolyCoeffNeZeroPred (C.θ 3 x) ↔ y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => ArtinGaloisNs1886.core_arithmetic_eq_lem_20128 ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have ideal_zmod_eventually_lem : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero ideal_zmod_eventually_lem hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ ideal_zmod_eventually_lem]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem core_arithmetic_eq_lem_14220 (m0 : MatrixLinearNs14) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y) = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 x) i)) :
    ∃ u, C.SchemesCurvesNs244 σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (artin_galois_iff_lem_52 (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (matrix_linear_iff_lem_146 h m).symm)
  exact ⟨_, ((m0 D (matrixLinearDef_1564 C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem core_arithmetic_prop_of_tendsto_lem_2 (val_lt_lem_128 : IsFinrankExistsPred106) (m0 : MatrixLinearNs14) (hK : K) (mkPlacedTensor : IsMatrixLinearEqPred1416) {S : WittSubspaceNs1120} (core_arithmetic_eq_lem_9912 : D.CoreArithmeticNs236 b x) (hy : y ∈ D.submoduleAbsDef b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).SchemesCurvesNs244 σ x x u) (hy' : y' ∈ D.X)
    (e : IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y) i)) : y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef b x) := by
  obtain ⟨V, -, matrix_deriv_coeff_eq_lem, fr, -, H⟩ := (val_lt_lem_128 S D σ x x u m).2.2 b core_arithmetic_eq_lem_9912
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (mkPlacedTensor D _ σ x u b m core_arithmetic_eq_lem_9912)).2.1 b V matrix_deriv_coeff_eq_lem).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, witt_subspace_eq_lem_2366, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (artin_galois_iff_lem_52 hz.1 hy').1 (e.trans (matrix_linear_iff_lem_146 h witt_subspace_eq_lem_2366).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, matrix_linear_iff_lem_238.2 le hz.2⟩, rfl⟩
end MixedShimura.CoreArithmeticCalculusNs
