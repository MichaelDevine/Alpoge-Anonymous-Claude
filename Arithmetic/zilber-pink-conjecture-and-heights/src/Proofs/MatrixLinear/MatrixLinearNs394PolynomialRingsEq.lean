import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.MatrixLinear.ComplexAnalyticNs40MkPlacedTensor
import Proofs.MatrixLinear.TPolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.H.MatrixLinearNs394
open PureShimura PureShimura.L MixedShimura MixedShimura.L MixedShimura.CoreArithmeticNs3622 Matrix
open PureShimura.MatrixLinearNs806.MatrixLinearNs1610 (tendstoDef_18 coreArithmeticDef_2656 core_arithmetic_iff_lem_196 core_arithmetic_iff_lem_994)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (mono propIndicator)
open PureShimura.MatrixLinearNs806.MatrixLinearNs812 (core_arithmetic_le_lem_14 matrix_linear_exists_lem_520 matrix_linear_eq_lem_8846 core_arithmetic_exists_lem_626)
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 ArtinGaloisNs818)
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040 combinatoricsGraphDef_32 CoreArithmeticNs3204)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : CoreArithmeticNs3622 g} {F : ℕ → ℕ}

theorem polynomial_rings_eq_lem {n : ℕ} (γ : matrixLinearDef_768 n) (U : MatrixLinearNs1520 n) : (U.map (submoduleDef_162 γ).mulVecLin).map (submoduleDef_162 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : matrixLinearDef_768 n) : Function.Injective (submoduleDef_162 γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((polynomial_rings_eq_lem γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem submodule_abs_exists_lem_52 {G : ℕ} (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G) {𝔩 h_step_hyp_27536 : MatrixLinearNs2372.Lie G} (c : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : AbelianHeightsNs14 G ℤ, (∀ i j, |C i j| ≤ R) ∧ combinatoricsGraphDef_32 C = combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1}) :
    h_step_hyp_27536.toSubmodule ≤ Submodule.span ℚ {A ∈ h_step_hyp_27536 | ∃ C : AbelianHeightsNs14 G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = combinatoricsGraphDef_32 C} := fun A hA => by
  have e : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := by
    rw [← OptimalSubvarieties.matrix_eq_lem_772, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((OptimalSubvarieties.artin_galois_eq_lem_822 γ c A).1 hA)
  rw [← OptimalSubvarieties.matrix_mem_lem_264, inv_inv] at h1
  have e' : A = combinatoricsGraphDef_32 γ.1 * (combinatoricsGraphDef_32 γ⁻¹.1 * A * combinatoricsGraphDef_32 γ.1) * combinatoricsGraphDef_32 γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize combinatoricsGraphDef_32 γ⁻¹.1 * A * combinatoricsGraphDef_32 γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [OptimalSubvarieties.matrix_mem_lem_264]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem abelian_heights_le_lem_14 {n : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := PureShimuraBounds.ArtinGaloisNs2270.ad (j := 0) abs_lt_lem_418 hg hg
  PureShimuraBounds.ArtinGaloisNs2270.up (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 4) abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred hn)) (PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 a a)
    (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred hn)))

theorem matrix_linear_prop_of_submodule_abs_lem_2 (a : CoreArithmeticStruct268) (s : MatrixLinearNs2200 B R) (l : g ≤ R) {𝔩 : MatrixLinearNs2372.Lie (g + r)} (p : ∀ A ∈ 𝔩, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : AbelianHeightsNs14 (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = combinatoricsGraphDef_32 C}) :
    MatrixLinearNs806.MatrixLinearNs1724 (matrix_det_eq_lem B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  intro w hw
  obtain ⟨C, c1, c2⟩ := (matrix_linear_iff_lem_1106 a p).1 hw
  have matrix_linear_eq_lem_12938 := h c1
  have k : OptimalSubvarieties.artin_galois_mem_lem_1100 C ∈ (Submodule.span ℚ {x ∈ matrix_det_eq_lem B 𝔩 | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction matrix_linear_eq_lem_12938 using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, matrix_linear_mem_lem_1776, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.sum_prod_eq_lem_184.2.1 _).1 (matrix_linear_eq_lem_10482 a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.sum_prod_eq_lem_184.2.2.1 u).2 ⟨OptimalSubvarieties.artin_galois_mem_lem_1100 Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(matrix_linear_iff_lem_1106 a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : core_arithmetic_le_lem_14 ℤ b t = OptimalSubvarieties.artin_galois_mem_lem_1100 Z := core_arithmetic_exists_lem_626 (by rw [matrix_linear_eq_lem_8846, ← ρ]; exact hu)
      have q (t : IsPolynomialRingsEqPred490 B.CoreArithmeticNs3580.n ℤ) (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) : (of (fun (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) j => b j p.1 p.2) *ᵥ t) p = core_arithmetic_le_lem_14 ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.matrix_abs_sum_le_lem b t p.1 p.2).symm
      refine (T.artin_galois_eq_lem_6500 (X := R) (M := of fun (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.abs_le_lem_802 s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact matrix_linear_mem_lem_1776 _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact abelian_heights_le_lem_14 s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.sum_prod_eq_lem_184.1 (h2.trans c2) ▸ h1

theorem matrix_linear_prop_lem_168 {D D' E : PolynomialRingsNs280} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : MatrixLinearNs1520 D.n} {X : ℕ} (o : 1 ≤ X) (h : MatrixLinearNs806.MatrixLinearNs1724 V X) :
    MatrixLinearNs806.MatrixLinearNs1724 (matrixLinearDef_962 (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e z
  have m : ∀ a b, tendstoDef_18 e a b ∈ matrixLinearDef_962 (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show MatrixLinearNs806.card_abs_prod_le_lem e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [tensorLiouvilleDef_136]
  let W := (Submodule.span ℚ {x ∈ matrixLinearDef_962 (e ∘ .inl) V | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ X}).comap (coreArithmeticDef_2656 ℚ e)
  have k : ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (b : IsPolynomialRingsEqPred490 D'.n ℤ), submoduleDef_248 a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (submoduleDef_248 a, submoduleDef_248 b) ∈ W :=
    fun a b linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 => Submodule.subset_span ⟨(m _ _).2 linear_recurrence_eq_lem_486, tendstoDef_18 e a b, by rw [core_arithmetic_iff_lem_994]; rfl, (T.core_arithmetic_prop_lem_2150 (|·| ≤ (X : ℤ))).2 ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩⟩
  have z0 : ∀ n, submoduleDef_248 (0 : IsPolynomialRingsEqPred490 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have linear_recurrence_eq_lem_486 : (a, 0) ∈ W := propIndicator (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have linear_recurrence_eq_lem_320 : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show submoduleDef_248 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [submoduleDef_248, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem matrix_linear_exists_lem_1380 (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (g : PolynomialRingsNs712 F) (re : PureShimuraBounds.IsArtinGaloisExistsPred504 F) {E : PolynomialRingsNs280} (s : ArtinGaloisNs818 E R) {U V : MatrixLinearNs1520 E.n} {y} (n : E.ArtinGaloisNs1668 U y)
    (n' : E.ArtinGaloisNs1668 V y) {N N' : ℕ} (d : E.SchemesCurvesNs30 U N) (d' : E.SchemesCurvesNs30 V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.SchemesCurvesNs30 (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have artinGaloisDef_260 := (((x.lv E 3).1 γ).1 hγ).1
  have b : ContainsSpecialLinear (F^[5] R) := le_trans s.1 (core_arithmetic_le_lem_5572 g (Nat.zero_le 5) R)
  have k : ∀ U N, E.ArtinGaloisNs1668 U y → E.SchemesCurvesNs30 U N → N ≤ F^[5] R → MatrixLinearNs806.MatrixLinearNs1724 (U.map (submoduleDef_162 γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 artinGaloisDef_260 n).1
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((x.core_arithmetic_le_lem_6338 E _ _ n').2.1 N).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := ComplexAnalyticNs40.matrix_linear_le_lem_32 g s.1 (j := 5) (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (core_arithmetic_le_lem_5572 g (m := 2) (by decide) R))
      (PureShimuraBounds.ArtinGaloisNs2270.tensorPower (j := 0) b l (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide))))
    exact MatrixLinearNs806.MatrixLinearNs160.computable_le_lem_16 core_arithmetic_eq_lem_15176 n' fun i => Submodule.subset_span ⟨(core_arithmetic_eq_lem_15176.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (ComplexAnalyticNs40.matrix_linear_le_lem_2262 s (core_arithmetic_le_lem_4074 g R).le)).2.1 _ _ N v r n' core_arithmetic_eq_lem_15176 j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((ComplexAnalyticNs40.matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := (ComplexAnalyticNs40.matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s (j := 7) (by decide) s1).1 _ (matrix_linear_mem_lem_2098 (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 artinGaloisDef_260 n).1 (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 artinGaloisDef_260 n').1)
  refine ⟨m, m1, ?_⟩
  have := WittSubspaceNs26.matrix_linear_eq_lem_7278 (((x.lv E 3).1 _).1 (inv_mem hγ)).1 log_sum_prod_exists_lem
  rwa [← Submodule.map_inf _ (inj γ), polynomial_rings_eq_lem] at this

theorem matrix_linear_eq_lem_1622 (a : CoreArithmeticStruct268) (tr : IsComplexAnalyticExistsPred34) {γ} (i : OptimalSubvarieties.MatrixLinearNs1276 γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 h_step_hyp_27536} (n : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 x.1) (c : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) :
    OptimalSubvarieties.finrankDef_12 (h_step_hyp_27536 ⊓ polynomial_rings_eq_lem_2 g r) (MatrixLinearNs2372.arithmeticAction γ.1 x.1) = OptimalSubvarieties.finrankDef_12 (𝔩 ⊓ polynomial_rings_eq_lem_2 g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, submodule_eq_zero_lem_40 (matrix_linear_mem_lem_328 m)⟩
  obtain rfl : h_step_hyp_27536 = l'.1 := LieSubalgebra.ext _ _ fun A => (OptimalSubvarieties.artin_galois_eq_lem_822 γ c A).trans (OptimalSubvarieties.artin_galois_eq_lem_822 γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [submodule_mem_lem_382 a n'.1.2.1, submodule_mem_lem_382 a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [mvpoly_poly_le_of_submodule_lem, e, bot_inf_eq, finrank_eq_zero_lem_8, add_zero] at h
  exact h

theorem matrix_linear_mem_lem_1262 (a : CoreArithmeticStruct268) (d : IsAbsIffPred12) {l : B.L r} {x} (h : ConvexMeasureNs1540 l x) : B.IsMatrixLinearLePred x ∈ matrixLinearDef_666 (mvpoly_poly_le_of_submodule_lem l) := by
  refine submodule_eq_lem_226.ge ⟨h.2.2.2, matrix_linear_iff_lem_1224.2 ?_⟩
  have s : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 (⊥ : OptimalSubvarieties.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : OptimalSubvarieties.tensorLiouvilleDef_70 ⊥ x.1 ≤ l.1 := sup_le (((a.l.val_fld_3830 g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [coreArithmeticDef_2308]
  exact matrix_linear_iff_lem_238.2 ((matrix_linear_exists_lem_1048 a d s h.1.1).ge.trans (matrix_linear_le_lem_552 k)) (matrix_linear_eq_lem_13516 (convex_measure_mem_lem_408 h.1.1)).2.2

theorem core_arithmetic_exists_lem_32 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (tr : IsComplexAnalyticExistsPred34) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) : IsCoreArithmeticEqPred1558 := fun F matrixLinearDef_1292 re g r B R l x s convexMeasureDef_662 ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, WittSubspaceWeightNs10, N2⟩ := sz
  have n : ArtinGaloisNs1668 l x := ⟨ad.1.matrix_linear_prop_lem_2132 a.l, abelian_heights_eq_lem_404 ad.2⟩
  have m : x ∈ B.X r := matrix_linear_mem_lem_1662 ad.1.1 ad.2.1
  obtain ⟨h_eq_hyp_66, artinGaloisDef_260, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', core_arithmetic_le_lem_4580, w', md', -⟩ := t2 x n
  have h_mem_hyp_4186 : PureShimura.IsMatrixLinearEqPred634 B.E.L B.E.y₀ h_eq_hyp_66⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨artinGaloisDef_260, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := matrix_linear_exists_lem_1524 a d n'
  have fx : ∀ z ∈ B.X r, arithmeticAction h_eq_hyp_66⁻¹ (B.IsMatrixLinearLePred (matrix_linear_eq_lem_120 γ₀ 1 z)) = B.IsMatrixLinearLePred z := fun z u => by rw [(t1 z u).2, ComplexAnalyticNs40.polynomial_rings_eq_lem_3548]
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 y.lv y.complex_analytic_eq_lem_634 h_mem_hyp_4186 f1
  have u4 := WittSubspaceNs26.matrix_linear_mem_lem_124 (γ := h_eq_hyp_66⁻¹) (matrix_linear_mem_lem_1262 a d (core_arithmetic_le_lem_4580 ad))
  rw [fx x m] at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4
  have ul : (mvpoly_poly_le_of_submodule_lem l').map (submoduleDef_162 h_eq_hyp_66⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (polynomial_rings_eq_lem h_eq_hyp_66 _).le
  have polynomial_rings_eq_lem_2330 := s.2.2.1
  have matrixDef_726 := (matrix_linear_eq_lem_8366 B.card_prod_le_lem_40).matrix_linear_prop_lem_2132 n'.2.1 (V := matrix_det_eq_lem B l'.1) (by rw [coreArithmeticDef_2308]; exact (matrix_linear_mem_lem_70 a d n'.1).1)
  obtain ⟨N', MatrixLinearNs328, M2⟩ := (ComplexAnalyticNs40.matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 matrixLinearDef_1292 polynomial_rings_eq_lem_2330 le_rfl (matrix_linear_prop_lem_168 B.e (le_trans (by decide) (le_trans polynomial_rings_eq_lem_2330.1 (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (Nat.zero_le 4) R)))
    (mono (matrix_linear_prop_of_submodule_abs_lem_2 a s (Nat.le_of_add_right_le convexMeasureDef_662) n'.1.2.1 (submodule_abs_exists_lem_52 γ₀ c sp)) ((matrixLinearDef_1292.le R).trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (m := 1) (by decide) R))))).1 _ matrixDef_726
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_1380 y matrix_linear_le_lem_2338 matrixLinearDef_1292 re polynomial_rings_eq_lem_2330 n'.2 matrixDef_726 (e ▸ WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 N2) M2 (WittSubspaceWeightNs10.trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (Nat.zero_le 5) R)) MatrixLinearNs328
  refine ⟨(mvpoly_poly_le_of_submodule_lem l').map (submoduleDef_162 h_eq_hyp_66⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, submodule_exists_lem_20 ul h.2⟩, fun h => ⟨h.1,
    core_arithmetic_eq_lem_20322.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (matrix_linear_mem_lem_1662 h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, linear_recurrence_eq_lem_486.trans (core_arithmetic_le_lem_5572 matrixLinearDef_1292 (n := 99) (by decide) R), WittSubspaceNs26.matrix_linear_eq_lem_7278 h_mem_hyp_4186 linear_recurrence_eq_lem_500⟩, fun γ i η o z matrixMatrixDef_208 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_⟩
  obtain ⟨𝔩, c₁⟩ := OptimalSubvarieties.matrix_linear_exists_lem_996 a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 y.lv y.complex_analytic_eq_lem_634 (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at matrix_linear_mem_lem_1776 ⊢
  rw [core_arithmetic_exists_lem_182] at matrix_linear_ne_zero_lem_38 ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.val_fld_546 g r _ _ (p1 n.1)).2.1 _ matrix_linear_mem_lem_1776
  obtain ⟨matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := (y.val_fld_3436 _ _ _ witt_subspace_eq_lem_336).1 _ matrix_linear_ne_zero_lem_38
  refine ⟨(𝔩, _), ⟨r1, matrix_linear_le_lem_238⟩, ?_, Set.ext fun w => ?_⟩
  · rw [submodule_mem_lem_382 a (l := (𝔩, _)) r1.2.1, ← md', submodule_mem_lem_382 a n'.1.2.1]
    exact add_le_add ((matrix_linear_eq_lem_7320 a (p1 n.1) matrix_linear_mem_lem_1776).trans ((matrix_linear_eq_lem_1622 a tr i m n.1 c₁).trans (matrix_linear_eq_lem_1622 a tr i₀ m n.1 c).symm)).le
      ((finrank_submodule_le_lem_6 inf_le_left).trans (matrix_linear_le_lem_1950.trans (matrix_linear_ne_zero_lem_334.trans wittMvpolyPolyDef_84)).le)
  · have val_fld_864 := WittSubspaceNs26.closed_eq_lem_28 (D := B.E) matrix_linear_ne_zero_lem_38.2
    exact ⟨fun h => ⟨matrix_linear_mem_lem_1662 h.1.1 h.2.1, r2.le h.1, val_fld_864.le h.2⟩, fun h => ⟨r2.ge h.2.1, val_fld_864.ge h.2.2⟩⟩
end MixedShimuraBounds.H.MatrixLinearNs394
