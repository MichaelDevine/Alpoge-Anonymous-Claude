import Proofs.WittSubspace.PMvpolyPolyExists
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs298.P
open MatrixLinearNs2372 OptimalSubvarieties Matrix Complex MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht IsMvpolyPolyCoeffNeZeroPred absDef_560 CardStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] CoreArithmeticNs1418.E
variable {g r M R : ℕ}

structure PolynomialRingsNs2228 : Prop where
  G : PolynomialRingsStruct232
  l : coreArithmeticDef_1042
  rk : IsFinrankSubmoduleAbsLePred
  coreArithmeticDef_2492 : ConvexMeasureNs1604
  core_arithmetic_eq_lem_23704 : AbsStruct78
  h0 : CardStruct
  good : IsWittSubspaceEqPred1046
  alg : ∀ g M, ConvexMeasureSitesNs 9 g M → ∀ r 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), D.WittSubspaceNs1056
  pair : ∀ g M, ConvexMeasureSitesNs 9 g M → ∀ r (𝔮 𝔟 val_fld_1926 : Lie (g + r)) val_fld_1400 (a a' : ArtinGaloisNs1088 (g + r)), ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 a →
    a' ∈ OptimalSubvarieties.submoduleAbsDef 𝔟 a → OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 a' → ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) (D₁ : TensorLiouvilleNs16 g r M val_fld_1400), subsetEqualIndicator g 𝔲 ≤ 𝔟 → IsComplexAnalyticEqPred292 F.AlgebraicNumbers (D.θ a) (D₁.θ a')

theorem matrix_linear_lt_lem_134 {R' : ℕ} (h : CombinatoricsGraphNs938 g r M R) (l : R ≤ R') : CombinatoricsGraphNs938 g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem submodule_le_lem_28 {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} {R' : ℕ} (h : ArtinGaloisNs1154 D R) (l : R ≤ R') : ArtinGaloisNs1154 D R' :=
  ⟨matrix_linear_lt_lem_134 h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem card_le_lem_282 {k : ℕ} (lv : ConvexMeasureSitesNs k g M) (h : CombinatoricsGraphNs938 g r M R) : ContainsSpecialLinear R ∧ M ≤ R :=
  ⟨((ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g).E k).mono (lv.le.trans ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans h.1)), (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans h.1⟩

theorem mvpoly_poly_card_exists_lem_20 (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (tensorLiouvilleDef_74 g r M)) := by
  have a : Le 0 R r := Le.coreArithmeticDef_56 (by omega)
  have b : Le 0 R g := Le.coreArithmeticDef_56 (by omega)
  refine Le.core_arithmetic_le_lem_78 (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.abelian_heights_le_lem_14).mono.mul ((Le.coreArithmeticDef_56 h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem matrix_linear_mem_of_mvpoly_poly_lem_146 (G : PolynomialRingsStruct232) {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (al : D.WittSubspaceNs1056) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : CoreArithmeticNs1386 R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (hasDerivDef_8 M) = hasDerivDef_8 M) {p p' : ArtinGaloisNs1088 (g + r)} (c : F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ p p') (m : p ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a)
    (IsAbsExistsPred342 : ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) p) : D.matrixLinearDef_510 (D.coreArithmeticDef_62 p') = D.matrixLinearDef_510 (D.coreArithmeticDef_62 p) ∧ p' ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a ∧
      ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) p' ∧ IsMvpolyPolyCoeffNeZeroPred (D.θ p') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (D.θ p) i) := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨prop_fld_68, prop_fld_1064⟩ := (core_arithmetic_eq_lem_9840 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((artin_galois_prop_of_mvpoly_poly_lem_344 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).submodule_mem_lem_6 subset_rfl)
  exact ⟨mvpolyPolyDef_950, prop_fld_68.1 m, fun k => IsAbsExistsPred342 (prop_fld_1064 k), (artin_galois_eq_lem_1958 c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem tensorPower {U e : ℕ} {y X : ℝ} (hU : ContainsSpecialLinear U) (hX : 2 ≤ X) (sumDef_200 : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ sumDef_200 h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem matrix_linear_le_lem_884 {U : ℕ} (hU : ContainsSpecialLinear U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact abelian_heights_le_lem_14 hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def MatrixLinearNs1690 (g r M s : ℕ) : Prop := ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) R, ArtinGaloisNs1154 D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), CoreArithmeticNs1386 R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a, 0 ≤ t →
    CoreArithmeticNs2000 a t → PolynomialRingsNs64 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (D.θ p))) d → ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) p → D.matrixLinearDef_510 (D.coreArithmeticDef_62 p) < s →
    CoreArithmeticNs2000 (IsMvpolyPolyCoeffNeZeroPred (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem matrix_linear_eq_lem_192 (H : PolynomialRingsNs2228) (tac_step_4 : CoreArithmeticNs2920) (iso : CardStruct2) (core_arithmetic_eq_lem_14142 : IsMvpolyPolyExistsPred112) (artin_galois_eq_lem_3910 : IsMvpolyPolyExistsPred232) (matrix_linear_prop_lem_2304 : IsSubmoduleExistsPred24) (h_step_hyp_10048 : IsMvpolyPolySubmoduleExistsPred8) (lv : ConvexMeasureSitesNs 9 g M) {s : ℕ}
    (ih : MatrixLinearNs1690 g r M s) : MatrixLinearNs1690 g r M (s + 1) := by
  intro 𝔲 D R submoduleDef_50 μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg IsAbsExistsPred342 sd
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, IsMatrixLinearExistsPred124⟩ := card_le_lem_282 lv submoduleDef_50.1
  have h_le_hyp_10958 := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M h_le_hyp_10958).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, CoreArithmeticNs1418.abs_le_lem_1444]
    exact CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 190 _).trans_eq hb.symm
  have convexMeasureDef_642 : E 350 R ≤ b := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _).trans l1
  have lR : R ≤ b := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _).trans convexMeasureDef_642
  have matrix_det_ne_zero_of_lin_indep_lem_4 := matrix_linear_mem_of_mvpoly_poly_lem_134.mono lR
  have artinGaloisDef_738 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ h).trans_eq hU.symm
  have h_step_hyp_5776 : b ≤ U := artinGaloisDef_738 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)
  have h_eq_hyp_4538 : (b : ℝ) ≤ U := Nat.cast_le.2 h_step_hyp_5776
  have h_step_hyp_25160 := matrix_det_ne_zero_of_lin_indep_lem_4.mono h_step_hyp_5776
  have core_arithmetic_eq_lem_20322 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_hyp_25160
  rcases artin_galois_eq_lem_3910 g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R submoduleDef_50 μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (artin_galois_eq_of_card_lem_6 H.h0 (dg.convexMeasureDef_16 le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (sum_eq_lem_998 H.h0 dg) IsAbsExistsPred342 with
    h | ⟨σ, p', 𝔫, s1, s2, val_lt_lem_128, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩
  · refine fun i => (((artin_galois_le_lem_1020 H.h0 h).2.1 (.inr i)).trans (matrix_linear_le_lem_884 h_step_hyp_25160 PolynomialRingsNs1210 ?_)).trans fin
    exact (tensorPower h_step_hyp_25160 PolynomialRingsNs1210 (by positivity) (by nlinarith) (convexMeasureDef_642.trans h_step_hyp_5776)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, h_step_hyp_4350⟩ := matrix_linear_mem_of_mvpoly_poly_lem_146 H.G (al 𝔲 D) h𝒢 s1 s2 val_lt_lem_128 hp IsAbsExistsPred342
  have finrank_exists_lem_2 : PolynomialRingsNs64 (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred (D.θ p'))) d := (dg.map σ).convexMeasureDef_16 le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [h_step_hyp_4350]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, val_fld_1926, val_fld_1400, D₁, γ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824⟩ := matrix_linear_prop_lem_2304 g M h_le_hyp_10958 r _ (matrix_linear_lt_lem_134 submoduleDef_50.1 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)) 𝔲 𝔫 p' n1 polynomial_rings_not_lem_24 polynomial_rings_le_lem_1756
  obtain ⟨q, w, artin_galois_le_lem_2152, -⟩ := core_arithmetic_exists_lem_1208.ex p' witt_subspace_eq_lem_336
  obtain ⟨ν, hν, ρ, 𝒬, tensorLiouvilleDef_136, tensorLiouvilleDef_94, h_step_hyp_2264⟩ := h_step_hyp_10048 g M lv r _ polynomial_rings_eq_lem_2634.1 𝔮 𝔟 val_fld_1926 val_fld_1400 γ p' core_arithmetic_exists_lem_1208 witt_subspace_eq_lem_336 core_arithmetic_eq_lem_8902 h_le_hyp_9824
  rw [← hb] at hν tensorLiouvilleDef_136 tensorLiouvilleDef_94
  obtain ⟨h_step_hyp_18308, matrix_linear_eq_zero_lem_828, -⟩ := artin_galois_le_lem_1020 H.h0 tensorLiouvilleDef_94
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_of_poly_lem H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = MatrixLinearNs1842.hasDerivDef_8 M by rw [MatrixLinearNs1842.hasDerivDef_8]; push_cast; rfl] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, complexAnalyticDef_58, polynomial_rings_iff_lem_290⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = MatrixLinearNs1842.hasDerivDef_8 M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (MatrixLinearNs1842.hasDerivDef_8 M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (MatrixLinearNs1842.hasDerivDef_8 M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.coreArithmeticDef_2492 g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' witt_subspace_eq_lem_336.1).2 none
  obtain ⟨c', hc'⟩ := (off q artin_galois_le_lem_2152.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.matrix_linear_ne_zero_of_matrix_lem_2 witt_subspace_eq_lem_336.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.matrix_linear_ne_zero_of_matrix_lem_2 artin_galois_le_lem_2152.1)
  have nb : OptimalSubvarieties.ArtinGaloisNs1668 𝔟 p' := (((H.l.val_fld_3830 g r).2.2 p' witt_subspace_eq_lem_336.1).2.2.2.1 𝔟 fun A h => witt_subspace_eq_lem_336.2.1 A (core_arithmetic_exists_lem_1208.le.1 h)).2
    ((witt_subspace_eq_lem_336.matrix_linear_le_lem_1848 H.l).trans core_arithmetic_exists_lem_1208.le.2.1)
  have full := tensor_liouville_le_lem_246 H.l nb ((((H.l.val_fld_3830 g r).2.2 p' witt_subspace_eq_lem_336.1).2.2.2.2.2 𝔲 D.symm).1.matrix_linear_prop_lem_2132 H.l) (matrix_linear_ne_zero_lem_334.subset.trans convexMeasureDef_106)
  have pos := (tensor_liouville_le_lem_246 H.l n1 nb matrix_linear_ne_zero_lem_334.superset).trans (finrank_submodule_le_lem_6 inf_le_right p')
  have polyPrimeDef_4 : Le 0 b b := Le.coreArithmeticDef_56 le_rfl
  have f1 := submodule_le_lem_28 submoduleDef_50 lR
  have f2 := submodule_le_lem_28 polynomial_rings_eq_lem_2634 l1
  have polynomial_rings_exists_lem_690 : 4 * b ≤ E 1 b := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_det_ne_zero_of_lin_indep_lem_4 (Le.mul Le.abelian_heights_le_lem_14 polyPrimeDef_4).mono
  have h_le_hyp_5950 : 65536 ≤ b := matrix_det_ne_zero_of_lin_indep_lem_4
  have n0 := f1.2.1
  have h_ne_zero_hyp_1888 := f2.2.1
  have card_le_lem_444 : Fintype.card (tensorLiouvilleDef_74 g r M ⊕ tensorLiouvilleDef_74 g r M) + b ≤ E 1 b := by
    have k := mvpoly_poly_card_exists_lem_20 (IsMatrixLinearExistsPred124.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_det_ne_zero_of_lin_indep_lem_4 ((k.add k).add (Le.coreArithmeticDef_56 le_rfl)).mono
  let S : ConvexMeasureNs860 g r M (E 1 b) :=
    { 𝔲 := 𝔲, val_fld_1400 := val_fld_1400, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, val_fld_1926 := val_fld_1926, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (core_arithmetic_eq_lem_14142 g M h_le_hyp_10958 r R submoduleDef_50.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R).trans convexMeasureDef_642)
        ⟨artin_galois_prop_of_mvpoly_poly_lem_40 (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      mvpolyPolyIdealDef_142 := fun T h => ⟨(((H.core_arithmetic_eq_lem_23704 g r M _ _ go 𝔲 D).2.1 F.AlgebraicNumbers).2.2 T h).2.2.1 inferInstance,
        (((H.core_arithmetic_eq_lem_23704 g r M _ _ go val_fld_1400 D₁).2.1 F.AlgebraicNumbers).2.2 T h).2.2.1 inferInstance⟩
      matrix_linear_eventually_lem_124 := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' core_arithmetic_exists_lem_1208 x y z 𝔲 D D₁ core_arithmetic_exists_lem_182
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := core_arithmetic_exists_lem_1208, hu := core_arithmetic_exists_lem_182, hp := witt_subspace_eq_lem_336, hq := artin_galois_le_lem_2152, polynomialRingsDef_1072 := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨artin_galois_prop_of_mvpoly_poly_lem_40 (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      val_fld_2712 := tensorLiouvilleDef_136, pair := h_step_hyp_2264
      alg := polynomial_rings_iff_lem_290 (· ∈ F.AlgebraicNumbers) (fun j => dg.mvpoly_poly_exists_of_ideal_prime_lem (.inl j)) h_step_hyp_18308.mvpoly_poly_exists_of_ideal_prime_lem (matrix_linear_mem_lem_1776.mvpoly_poly_exists_of_ideal_prime_lem ())
      hasDerivDef_8 := complexAnalyticDef_58, mem := core_arithmetic_eq_lem_9840, IsAbsExistsPred342 := prop_fld_68, ne := ⟨hc, hc', hi, hi'⟩ }
  have h_le_hyp_9428 := matrix_det_ne_zero_of_lin_indep_lem_4.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have matrix_linear_eq_lem_12938 : ∀ n ≤ b, Fintype.card ((tensorLiouvilleDef_74 g r M ⊕ tensorLiouvilleDef_74 g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : PolynomialRingsNs64 (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((finrank_exists_lem_2.elim h_step_hyp_18308).elim matrix_linear_mem_lem_1776).convexMeasureDef_16 le_rfl fun k h => by
    rintro (j | j)
    exacts [polynomial_rings_iff_lem_290 (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have matrix_linear_eq_lem_8308 : E 4 (E 1 b) = E 5 b := CoreArithmeticNs1418.abs_le_lem_1444 4 1 b
  have D2 : PolynomialRingsNs64 (Sum.elim a' S.y') (U * d) := (artin_galois_le_lem_1020 H.h0 (iso _ _ _ _ h_le_hyp_9428 c1 (matrix_linear_eq_lem_12938 _ h_ne_zero_hyp_1888)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (sum_eq_lem_998 H.h0 D1)
    fun I hI IsAbelianHeightsLePred24 j => S.witt_subspace_mem_lem_12 (fun j => D1.mvpoly_poly_exists_of_ideal_prime_lem (.inr j)) hI IsAbelianHeightsLePred24 j)).1.convexMeasureDef_16 (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := artinGaloisDef_738 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 matrix_det_ne_zero_of_lin_indep_lem_4 (Le.mono (j := 5) (Le.mul (Le.coreArithmeticDef_56 le_rfl)
        (Le.mul (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 5 b)) (Le.mul Le.abelian_heights_le_lem_14 (Le.pow (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 5 (IsMatrixLinearExistsPred124.trans lR))) Le.abelian_heights_le_lem_14))))))
      rw [matrix_linear_eq_lem_8308]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : CoreArithmeticNs2000 a' (t + U) := polynomial_rings_iff_lem_290 (complexAnalyticDef_2 · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (matrix_linear_eq_zero_lem_828 j).trans (by linarith)) (by rw [matrix_linear_ne_zero_lem_38]; linarith)
  have H2 := ih val_fld_1400 D₁ (E 3 (E 1 b)) (submodule_le_lem_28 f2 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 b))) m' (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 (by omega)) (S.mvpoly_poly_exists_lem_6 _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨artin_galois_le_lem_2152.1, fun _ h => h.2⟩ (by linarith) H1 (D2.convexMeasureDef_16 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (artin_galois_eq_lem_1958 (mvpoly_poly_iff_lem_150 hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift tac_step_4 h_le_hyp_9428 c2 (matrix_linear_eq_lem_12938 _ n0)) (by
      have m1 := (H.l.val_fld_3704 g r _ _ _ _ _ _ _ core_arithmetic_exists_lem_1208 core_arithmetic_exists_lem_182 witt_subspace_eq_lem_336 w artin_galois_le_lem_2152).1
      have log_sum_prod_exists_lem := TensorLiouvilleNs16.finrank_eq_lem_24 H.l (al 𝔲 D) witt_subspace_eq_lem_336.1
      have abelian_heights_eq_lem_2914 := TensorLiouvilleNs16.finrank_eq_lem_24 H.l (al val_fld_1400 D₁) artin_galois_le_lem_2152.1
      omega)
  have MatrixLinearNs1458 : CoreArithmeticNs2000 (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (tensorPower h_step_hyp_25160 PolynomialRingsNs1210 (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (tensorPower h_step_hyp_25160 PolynomialRingsNs1210 (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, CoreArithmeticNs1418.abs_le_lem_1444 3]
      exact CoreArithmeticNs1418.matrix_linear_le_lem_1746 _ (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) b)
  obtain ⟨WittSubspaceNs1172, SchemesCurvesNs650, -⟩ := artin_galois_le_lem_1020 H.h0 (iso _ _ _ _ h_le_hyp_9428 c2 (matrix_linear_eq_lem_12938 _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (artin_galois_eq_of_card_lem_6 H.h0 D2 MatrixLinearNs1458 (by positivity) (artinGaloisDef_738 (CoreArithmeticNs1418.up c2))) fun I hI IsAbelianHeightsLePred24 j => S.witt_subspace_mem_lem_92 hI IsAbelianHeightsLePred24 j)
  have CoreArithmeticNs626 := artin_galois_eq_lem_8114 H.h0 (x := S.y) (WittSubspaceNs1172.convexMeasureDef_16 le_rfl fun k h j => h (.inr j)) fun j => SchemesCurvesNs650 (.inr j)
  rw [show IsMvpolyPolyCoeffNeZeroPred S.y = _ from (artin_galois_eq_lem_1958 (mvpoly_poly_iff_lem_150 hi)).trans h_step_hyp_4350, matrix_linear_eq_lem_8308] at CoreArithmeticNs626
  have core_arithmetic_eq_lem_18972 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (artinGaloisDef_738 (CoreArithmeticNs1418.up le_rfl))
  exact fun j => ((artin_galois_le_lem_342 H.h0 σ _).ge.trans (abelian_heights_le_lem_14 h_step_hyp_25160 PolynomialRingsNs1210 ((CoreArithmeticNs626 j).trans (by gcongr)))).trans fin

end ArtinGaloisNs298.P
