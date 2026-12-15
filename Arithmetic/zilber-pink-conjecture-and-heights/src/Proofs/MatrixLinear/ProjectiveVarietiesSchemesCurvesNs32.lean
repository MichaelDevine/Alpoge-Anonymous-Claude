import Proofs.MatrixLinear.ProjectiveVarietiesCoreArithmeticLt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties
open Matrix Complex PureShimura PureShimura.L MixedShimura.S
open MatrixLinearNs2372 (artinGaloisDef_1040 PolynomialRingsNs660 AbelianHeightsNs14 artinGaloisDef_132 combinatoricsGraphDef_32 IsMultiplicativeSpectrumPoint ConvexMeasureNs412)
open OptimalSubvarieties (matrix_linear_eq_lem_9940 tau_2 MatrixLinearNs1276 IsMatrixLinearMemPred2)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)

theorem SchemesCurvesNs32 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem combinatorics_graph_eq_of_coprime_lem_2 {N : ℕ} {γ γ' : matrixLinearDef_768 n} (h : artinGaloisDef_1108 (ZMod N) γ = artinGaloisDef_1108 (ZMod N) γ') : MatrixLinearNs774 N (γ⁻¹ * γ').1 1 := fun i j => by
  have := matrix_eq_lem_940 (R := ZMod N) γ⁻¹ γ'
  rw [← h, (matrix_linear_eq_lem_8980 γ).2, ← matrix_eq_lem_1670] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem matrix_linear_prop_lem_500 {γ γ' : matrixLinearDef_768 n} (h : IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast)) (h' : IsMatrixLinearEqPred634 D μ₀ (γ'.1.map Int.cast)) :
    IsMatrixLinearEqPred634 D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := matrix_linear_eq_lem_8980 (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from matrix_eq_lem_940 γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : CoreArithmeticNs1920 n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (artinGaloisDef_1108 ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def polynomialRingsDef_1168 (M : ℕ) : Subgroup (matrixLinearDef_768 n) where
  carrier := {γ | ∃ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [matrix_linear_eq_lem_1886, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [matrix_linear_eq_lem_3598, show submoduleDef_162 _ = _ from matrix_eq_lem_1670, show submoduleDef_162 _ = _ from matrix_eq_lem_1670]; exact PrimeStruct136 e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_11394 β).2 (core_arithmetic_eq_lem_376 δ).2 (core_arithmetic_eq_lem_376 _).1⟩
variable (a : CoreArithmeticStruct268) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include a
theorem matrix_linear_iff_lem_1022 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) {z} : z ∈ CoreArithmeticNs3622.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)), μ + s ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := polynomial_rings_nonempty_lem e m
  have k : ∀ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)), mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ (I • (μ + s)) = mvpoly_poly_eq_lem_10 (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, polynomial_rings_le_lem_2 e (matrix_linear_exists_lem_330 o), add_zero]
  constructor
  · rintro ⟨⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -, matrix_linear_mem_lem_616⟩
    obtain ⟨s, o, hs⟩ := (submodule_eq_lem_280 e).le matrix_linear_ne_zero_lem_38
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have polynomialRingsDef_754 : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.IsMatrixLinearLePred z - B.IsMatrixLinearLePred (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) matrix_linear_mem_lem_616
      simpa [CoreArithmeticNs3622.IsMatrixLinearLePred, MatrixLinearNs806.card_abs_prod_le_lem, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (matrix_mem_of_det_val_lem e).2 ⟨⟨matrix_linear_mem_lem_1776, polynomialRingsDef_754 ▸ x.2⟩, by rw [k _ o, polynomialRingsDef_754], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := polynomial_rings_nonempty_lem e m'
    have w : (e.σ (μ + s)).1 ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (submodule_eq_lem_280 e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.val_fld_3830 g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.IsMatrixSumEqPred2.1).2.2.2.subset w
    refine ⟨w, (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [CoreArithmeticNs3622.IsMatrixLinearLePred, CoreArithmeticNs3622.IsMatrixLinearLePred, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show tau_2 (e.σ (μ + s)).1 = tau_2 (e.σ μ).1 by rw [hS]; ext; simp [tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred], sub_self]
    exact zero_mem _
theorem combinatorics_graph_eq_lem_20 (x : CoreArithmeticStruct38) : IsMatrixLinearExistsPred648 := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (a.b.val_fld_284 g) (finrank_exists_of_card_abs_lem e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.val_fld_5832 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M → MatrixLinearNs1276 β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.polynomial_rings_prop_of_mvpoly_poly_lem_702 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := artinGaloisDef_752 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.polynomial_rings_prop_of_mvpoly_poly_lem_702 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ' ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M {e.σ μ} ↔ ∃ γ ∈ polynomialRingsDef_1168 e M, μ' = mvpolyPolyMvpolyDef_106 ℂ (submoduleDef_162 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.val_fld_346 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.val_fld_4024 _).1]
        rw [← ((a.l.val_fld_5166 g r _ (polynomial_rings_nonempty_lem e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (matrix_linear_eq_lem_11394 β).2, ((a.G.f.val_fld_4024 _).2.2.1 _).1])
        (by simp only [w, arithmeticAction]; rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 δ).2, one_mulVec]))
      have := R.mul R'
      rw [(matrix_linear_eq_lem_11394 β).1, (core_arithmetic_eq_lem_376 δ).1] at this
      obtain ⟨γ, rfl⟩ := matrix_linear_eq_lem_13412 i i' this.mvpoly_poly_eq_lem
      have v := R.polynomial_rings_eq_lem_5700 a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, matrix_linear_eq_lem_12552 e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.polynomial_rings_eq_lem_5700 a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨polynomialRingsDef_1168 e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.polynomial_rings_eq_lem_90 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := SchemesCurvesNs32 (Q := fun γ => ∃ (β : IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧
      MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)) (fun γ _ => artinGaloisDef_1108 (ZMod N) γ) fun γ i γ' i' h => l _ (matrix_linear_prop_lem_500 i i') (by simpa using matrix_linear_prop_lem_500 i' i) (combinatorics_graph_eq_of_coprime_lem_2 h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 core_arithmetic_ne_zero_lem_70 using fun (γ : matrixLinearDef_768 n) (h : ∃ (β : IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧
      MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := SchemesCurvesNs32 (Q := (· ∈ polynomialRingsDef_1168 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), artinGaloisDef_1108 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, combinatorics_graph_eq_of_coprime_lem_2 (congrArg Prod.snd h)⟩, by
        rw [matrix_linear_eq_lem_1886, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _]
        exact ((core_arithmetic_ne_zero_lem_70 γ i).core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_11394 _).2 (core_arithmetic_eq_lem_376 _).2 (core_arithmetic_eq_lem_376 _).1).mul (core_arithmetic_ne_zero_lem_70 γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [matrix_eq_lem_2276]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [sum_eq_zero_lem_176, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      sum_eq_zero_lem_176, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (matrix_linear_iff_lem_1022 e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, matrix_linear_eq_zero_lem_320 e a m h₀ (matrix_linear_exists_lem_330 o), ← matrix_eq_lem_2276]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, matrix_linear_eq_zero_lem_320 e a m h₀ (matrix_linear_exists_lem_330 o), ← matrix_eq_lem_2276] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.polynomial_rings_eq_lem_5700 a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← matrix_eq_lem_2100, (core_arithmetic_eq_lem_376 γ).2, matrix_eq_lem_1778, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (matrix_linear_iff_lem_1022 e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end MixedShimura.ProjectiveVarieties
