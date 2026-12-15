import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.JMatrixLinearIff
import Proofs.WittSubspace.ArtinGaloisNs2432WittSubspaceIff
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ComplexAnalyticNs40
open PureShimura PureShimura.L MixedShimura MixedShimura.L MixedShimura.CoreArithmeticNs3622 Matrix
open PureShimura.MatrixLinearNs806.MatrixLinearNs1610 (tendstoDef_18 coreArithmeticDef_2656 mvpoly_poly_eq_lem_28 core_arithmetic_iff_lem_100 core_arithmetic_iff_lem_34 core_arithmetic_iff_lem_196 core_arithmetic_eq_lem_11070 core_arithmetic_iff_lem_994 core_arithmetic_iff_lem_788)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (mono propIndicator)
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 ArtinGaloisNs818)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E CoreArithmeticNs3580 E' E₂ : PolynomialRingsNs280} {e' : Fin CoreArithmeticNs3580.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : MatrixLinearNs1520 E.n} {t : IsPolynomialRingsEqPred490 E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem mkPlacedTensor (U V : MatrixLinearNs1520 E.n) : MatrixLinearNs806.matrixLinearDef_916 E U V = norm_integral_eq_of_measurable_lem E U V := Submodule.ext fun a => by
  simp only [MatrixLinearNs806.matrixLinearDef_916, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [matrix_eq_lem_1910, neg_mem_iff]
theorem mvpoly_poly_exists_of_ideal_prime_lem (h : MatrixLinearNs806.MatrixLinearStruct24 e') (q : MatrixLinearNs806.MatrixLinearStruct24 e₂) (s : E.Sub U) {W : MatrixLinearNs1520 E.n} (s' : E.Sub W) (l : W ≤ norm_integral_eq_of_measurable_lem E U U) {X : ℕ} (o : 1 ≤ X) (h1 : MatrixLinearNs806.MatrixLinearNs1724 U X)
    (h2 : MatrixLinearNs806.MatrixLinearNs1724 W X) : ∃ G, E₂.Sub G ∧ MatrixLinearNs806.MatrixLinearNs1724 G X ∧ ∀ a c b, tendstoDef_18 e₂ a (tendstoDef_18 e' c b) ∈ matrixLinearDef_666 G ↔ b ∈ matrixLinearDef_666 W ∧ a - b ∈ matrixLinearDef_666 U := by
  let G := matrixLinearDef_962 ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, tendstoDef_18 e₂ a (tendstoDef_18 e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (MatrixLinearNs806.card_abs_prod_le_lem e₂ a (MatrixLinearNs806.card_abs_prod_le_lem e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      MatrixLinearNs806.card_abs_prod_le_lem e₂ a (MatrixLinearNs806.card_abs_prod_le_lem e' c b) ∘ (e₂ ∘ .inl) - (MatrixLinearNs806.card_abs_prod_le_lem e₂ a (MatrixLinearNs806.card_abs_prod_le_lem e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [tensorLiouvilleDef_136, tensorLiouvilleDef_94, tensorLiouvilleDef_94]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (core_arithmetic_iff_lem_196 e₂ a) (core_arithmetic_iff_lem_196 e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (core_arithmetic_iff_lem_196 e' a') (core_arithmetic_iff_lem_196 e' b')
    rw [m] at u v
    rw [MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_eq_lem_24304 q, MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_eq_lem_24304 h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [matrix_eq_lem_1910 b']
    simp only [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e₂ z
    obtain ⟨c, b, rfl⟩ := core_arithmetic_iff_lem_196 e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ X}).comap (coreArithmeticDef_2656 ℚ e₂ ∘ₗ LinearMap.id.prodMap (coreArithmeticDef_2656 ℚ e'))
    have k : ∀ (a : IsPolynomialRingsEqPred490 E.n ℤ) (c : IsPolynomialRingsEqPred490 CoreArithmeticNs3580.n ℤ) (b : IsPolynomialRingsEqPred490 E.n ℤ), submoduleDef_248 b ∈ W → submoduleDef_248 a - submoduleDef_248 b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (submoduleDef_248 a, submoduleDef_248 c, submoduleDef_248 b) ∈ V :=
      fun a c b linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 => Submodule.subset_span ⟨(m _ _ _).2 ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, tendstoDef_18 e₂ a (tendstoDef_18 e' c b), by rw [core_arithmetic_iff_lem_994, core_arithmetic_iff_lem_994]; rfl,
        N.core_arithmetic_prop_lem_2150 (P := (|·| ≤ (X : ℤ))) linear_recurrence_eq_lem_320 (N.core_arithmetic_prop_lem_2150 (P := (|·| ≤ (X : ℤ))) linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372)⟩
    have z0 : ∀ n, submoduleDef_248 (0 : IsPolynomialRingsEqPred490 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have linear_recurrence_eq_lem_486 : (a - b, 0, 0) ∈ V := propIndicator (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have linear_recurrence_eq_lem_500 : (b, 0, b) ∈ V := propIndicator (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have linear_recurrence_eq_lem_320 : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show submoduleDef_248 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [submoduleDef_248, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_320
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [matrix_linear_iff_lem_1258, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ tendstoDef_18 e₂ a (tendstoDef_18 e' c b) = tendstoDef_18 e₂ (φ ∘ a) (φ ∘ tendstoDef_18 e' c b) from matrix_linear_eq_lem_12088 φ, show φ ∘ tendstoDef_18 e' c b = tendstoDef_18 e' (φ ∘ c) (φ ∘ b) from matrix_linear_eq_lem_12088 φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def SchemesCurvesNs116 (U : MatrixLinearNs1520 E.n) (t : IsPolynomialRingsEqPred490 E.n ℤ) (a b : IsPolynomialRingsEqPred490 E.n ℝ) : Prop := E.ArtinGaloisNs1668 U a ∧ b ∈ E.submoduleAbsDef U a ∧ MatrixLinearNs806.MatrixLinearNs946 E U t b
theorem polynomial_rings_eq_lem_3548 {n : ℕ} (γ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
theorem matrix_linear_le_lem_2262 (s : ArtinGaloisNs818 E R) {R' : ℕ} (l : R ≤ R') : ArtinGaloisNs818 E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrix_linear_le_lem_32 (g : PolynomialRingsNs712 F) (_ : ContainsSpecialLinear R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (core_arithmetic_le_lem_4240 l _)).trans (g.le _)).trans (core_arithmetic_le_lem_6324 g le_rfl)
theorem matrix_linear_exists_lem_1100 (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 E R) {j : ℕ} (l : 4 ≤ j) {U : MatrixLinearNs1520 E.n} (h : MatrixLinearNs806.MatrixLinearNs1724 U (F^[j] R)) :
    (∀ y, E.ArtinGaloisNs1668 U y → ∃ N ≤ F^[j + 1] R, E.SchemesCurvesNs30 U N) ∧ ∀ V, MatrixLinearNs806.MatrixLinearNs1724 V (F^[j] R) → MatrixLinearNs806.MatrixLinearNs1724 (U ⊓ V) (F^[j + 1] R) ∧ MatrixLinearNs806.MatrixLinearNs1724 (norm_integral_eq_of_measurable_lem E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := matrix_linear_le_lem_2338 E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : ContainsSpecialLinear (F^[j] R) := le_trans s.1 (core_arithmetic_le_lem_5572 g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := matrix_linear_le_lem_32 g s.1 (PureShimuraBounds.ArtinGaloisNs2270.tensorPower b (PureShimuraBounds.ArtinGaloisNs2270.ad (j := 0) b le_rfl (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)))
    (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (((c1.trans (core_arithmetic_le_lem_4240 (by decide) R)).trans (artin_galois_le_lem_1066 g 4 R)).trans (core_arithmetic_le_lem_5572 g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, mkPlacedTensor U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : CoreArithmeticStruct38)
include x
theorem SchemesCurvesNs116.matrix_linear_eq_lem_120 {γ : matrixLinearDef_768 E.n} (g : γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 3) {a b} (h : SchemesCurvesNs116 U t a b) : SchemesCurvesNs116 (U.map (submoduleDef_162 γ).mulVecLin) (γ.1 *ᵥ t) (arithmeticAction γ a) (arithmeticAction γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 g h.1).1, (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 g h.1).2.1.le ⟨b, h.2.1, rfl⟩, MatrixLinearNs806.MatrixLinearNs160.matrix_linear_eq_zero_lem_1554 g h.2.2⟩
theorem matrix_linear_prop_lem_452 {γ : matrixLinearDef_768 E.n} (g : γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 3) {a} (h : E.ConvexMeasureNs1540 U a) : E.ConvexMeasureNs1540 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ a) :=
  have n := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 (((x.lv E 3).1 γ).1 g).1 (abelian_heights_eq_lem_404 h)).1
  ⟨n.1, n.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 h.2.2⟩
theorem zmodZmodDef (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (g : PolynomialRingsNs712 F) (h : MatrixLinearNs806.MatrixLinearStruct24 e') (q : MatrixLinearNs806.MatrixLinearStruct24 e₂) (s : ArtinGaloisNs818 E R) (u : E.Sub U) (m : submoduleDef_248 t ∈ U) (h1 : MatrixLinearNs806.MatrixLinearNs1724 U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, MatrixLinearNs806.MatrixLinearNs1724 G (F^[8] R) ∧ ∀ a c b, E₂.ConvexMeasureNs1540 G (tendstoDef_18 e₂ a (tendstoDef_18 e' c b)) ↔ c ∈ CoreArithmeticNs3580.X ∧ SchemesCurvesNs116 U t a b := by
  have matrix_linear_eq_lem_4104 : ∀ X, MatrixLinearNs806.MatrixLinearNs1724 (⊥ : MatrixLinearNs1520 E.n) X := fun _ => show (⊥ : MatrixLinearNs1520 E.n) ≤ _ from bot_le
  have s1 := ((matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s le_rfl (U := Submodule.span ℚ {submoduleDef_248 t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (matrix_linear_eq_lem_4104 _)).2
  have s2 := ((matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s (j := 5) (by decide) (mono h1 (core_arithmetic_le_lem_5572 g (by decide) R))).2 _ s1).1
  have witt_subspace_eq_lem_2272 := ((matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s (j := 6) (by decide) s2).2 _ (matrix_linear_eq_lem_4104 _)).2
  have witt_subspace_eq_lem_3180 := ((matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s (j := 7) (by decide) (mono ((matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s le_rfl h1).2 _ h1).2 (core_arithmetic_le_lem_5572 g (by decide) R))).2 _ witt_subspace_eq_lem_2272).1
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := mvpoly_poly_exists_of_ideal_prime_lem h q u (W := _ ⊓ _) (fun a p b r => ⟨matrix_linear_iff_lem_824 le_rfl a p.1 b r.1, matrix_linear_iff_lem_824 bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (core_arithmetic_le_lem_5572 g (Nat.zero_le 8) R))) (mono h1 (core_arithmetic_le_lem_5572 g (by decide) R)) witt_subspace_eq_lem_3180
  have hC : ∀ a, a ∈ U ⊓ norm_integral_eq_of_measurable_lem E (Submodule.span ℚ {submoduleDef_248 t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ submoduleDef_248 t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := coreArithmeticDef_2204 a c b
  rw [submodule_eq_lem_226, Submodule.mem_inf, matrix_linear_iff_lem_514, matrix_linear_iff_lem_514, submodule_eq_zero_lem_6] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ => ⟨(core_arithmetic_iff_lem_788 q _ _).2 ⟨p2.1, (core_arithmetic_iff_lem_788 h _ _).2 ⟨p1, core_arithmetic_ne_zero_lem_70.1⟩⟩, g1, this.2
    ⟨⟨((x.val_fld_3436 E U a p2).1 b core_arithmetic_ne_zero_lem_70).1.2.2, fun a v => matrix_linear_le_lem_512.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem core_arithmetic_ne_zero_lem_70.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (core_arithmetic_iff_lem_788 q _ _).1 p1
  obtain ⟨r2, matrix_linear_le_lem_238⟩ := (core_arithmetic_iff_lem_788 h _ _).1 r2
  obtain ⟨⟨matrix_linear_le_lem_1950, val_fld_864⟩, prop_fld_2136⟩ := this.1 p2
  exact ⟨r2, ((x.val_fld_3436 E U b ⟨matrix_linear_le_lem_238, u, matrix_linear_le_lem_1950⟩).1 a ⟨r1, prop_fld_2136⟩).1, ⟨matrix_linear_le_lem_238, by simpa using neg_mem prop_fld_2136⟩, m, fun a v w => val_fld_864 a ((hC a).2 ⟨v, w⟩)⟩
theorem convex_measure_le_lem_18 (t1 : MatrixLinearNs806.PolynomialRingsNs120) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (g : PolynomialRingsNs712 F) (re : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (pt : PureShimuraBounds.MatrixLinearNs2236.coreArithmeticDef_1406 F) (h : MatrixLinearNs806.MatrixLinearStruct24 e') (q : MatrixLinearNs806.MatrixLinearStruct24 e₂) (s : ArtinGaloisNs818 E R)
    (s₂ : ArtinGaloisNs818 E₂ R) {y c₀} (n : E.ArtinGaloisNs1668 U y) (c0 : c₀ ∈ CoreArithmeticNs3580.X) {N : ℕ} (l : N ≤ R) (d : E.SchemesCurvesNs30 U N) : ∃ t G, (∀ y, E.ArtinGaloisNs1668 U y → ∃ y', SchemesCurvesNs116 U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.SchemesCurvesNs30 G n) ∧ ∀ a c b, E₂.ConvexMeasureNs1540 G (tendstoDef_18 e₂ a (tendstoDef_18 e' c b)) ↔ c ∈ CoreArithmeticNs3580.X ∧ SchemesCurvesNs116 U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have artinGaloisDef_260 := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 artinGaloisDef_260 n).1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((x.core_arithmetic_le_lem_6338 E _ _ n').2.1 N).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 d)
  obtain ⟨t₀, t2, matrix_linear_le_lem_2088⟩ := pt E R _ s le_rfl
  have b : ∀ j, ContainsSpecialLinear (F^[j] R) := fun j => le_trans s.1 (core_arithmetic_le_lem_5572 g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := matrix_linear_le_lem_32 g s.1 (j := 2) (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (b 2) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (PureShimuraBounds.ArtinGaloisNs2270.tensorPower (j := 0) (b 2)
    (l.trans (core_arithmetic_le_lem_5572 g (Nat.zero_le 2) R)) (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (matrix_linear_le_lem_2262 s (core_arithmetic_le_lem_4074 g R).le)).2.1 _ _ N v r n' core_arithmetic_eq_lem_15176 i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := matrix_linear_le_lem_32 g s.1 (j := 3) (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (b 3) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (s.2.1.1.trans (core_arithmetic_le_lem_5572 g (Nat.zero_le 3) R)))
    (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) (b 3) le_rfl (core_arithmetic_le_lem_5572 g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := zmodZmodDef x matrix_linear_le_lem_2338 g h q s n'.2.1 (core_arithmetic_eq_lem_15176.2 t₀).1 (MatrixLinearNs806.MatrixLinearNs160.computable_le_lem_16 core_arithmetic_eq_lem_15176 n' fun i => Submodule.subset_span ⟨(core_arithmetic_eq_lem_15176.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (core_arithmetic_le_lem_5572 g (by decide) R))⟩) fun i => (MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (core_arithmetic_iff_lem_34 q x.lv dvd_rfl _).2 ⟨_, hγ, _, (core_arithmetic_iff_lem_34 h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, arithmeticAction (mvpoly_poly_eq_lem_28 e₂ γ (mvpoly_poly_eq_lem_28 e' 1 γ)) (tendstoDef_18 e₂ a (tendstoDef_18 e' c b)) = tendstoDef_18 e₂ (arithmeticAction γ a) (tendstoDef_18 e' c (arithmeticAction γ b)) := fun a c b => by
    rw [core_arithmetic_iff_lem_100, core_arithmetic_iff_lem_100, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have matrixLinearDef_962 : ∀ a b, SchemesCurvesNs116 _ (v *ᵥ t₀) (arithmeticAction γ a) b → SchemesCurvesNs116 U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (arithmeticAction γ⁻¹ b) := fun a b w => by
    have := SchemesCurvesNs116.matrix_linear_eq_lem_120 x (U := U.map (submoduleDef_162 γ).mulVecLin) (inv_mem hγ) w
    rwa [artin_galois_eq_lem_118, polynomial_rings_eq_lem_3548] at this
  have ex : ∀ y, E.ArtinGaloisNs1668 U y → ∃ y', SchemesCurvesNs116 _ (v *ᵥ t₀) (arithmeticAction γ y) y' := fun y n =>
    have n' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 artinGaloisDef_260 n).1
    (t1 E t₀ _ _ N v matrix_linear_le_lem_2088 n' core_arithmetic_eq_lem_15176).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (matrix_linear_exists_lem_1100 matrix_linear_le_lem_2338 g s₂ (by decide) g1).1 _ (abelian_heights_eq_lem_404 ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, matrixLinearDef_962 y y' w⟩, ⟨N', d1, WittSubspaceNs26.matrix_linear_eq_lem_7278 (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := matrix_linear_prop_lem_452 x (inv_mem (inv_mem p)) w
    rw [artin_galois_eq_lem_118, inv_inv, e1, g2] at this
    exact ⟨this.1, polynomial_rings_eq_lem_3548 γ b ▸ matrixLinearDef_962 a _ this.2⟩
  · have := SchemesCurvesNs116.matrix_linear_eq_lem_120 x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := matrix_linear_prop_lem_452 x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, polynomial_rings_eq_lem_3548] at this

theorem matrix_linear_prop_lem_1178 (a : CoreArithmeticStruct268) (t1 : MatrixLinearNs806.PolynomialRingsNs120) (sl : ArtinGaloisNs298.IsSubmoduleExistsPred24) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (S : WittSubspaceNs1120) (g : PolynomialRingsNs712 F) (re : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (pt : PureShimuraBounds.MatrixLinearNs2236.coreArithmeticDef_1406 F) :
    IsCoreArithmeticExistsPred444 (IsCombinatoricsGraphLePred60 F) S := by
  intro g₀ M lv b _ R scheme_eq_lem_284 E' E₂ e' h e₂ q _ s₂ l z n u ⟨matrix_linear_mem_lem_1776, N, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩
  obtain ⟨𝔮, 𝔟, val_fld_1926, val_fld_1400, 𝒟, γ, a1, a2, a3, s, artin_galois_mem_lem_526, hγ, hs⟩ := sl g₀ M lv b.r R scheme_eq_lem_284.1.1 b.𝔲 l.1 z.1 n.1 u matrix_linear_mem_lem_1776
  obtain ⟨t, G, p1, ⟨N', p2, core_arithmetic_ne_zero_lem_70⟩, matrix_linear_le_lem_512⟩ := convex_measure_le_lem_18 x t1 matrix_linear_le_lem_2338 g re pt h q scheme_eq_lem_284.2.2.2.1 s₂ n.2 ((b.B.card_prod_le_lem_40.2.1 _ _).1 n.2.1).1 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
  obtain ⟨𝔥, h_step_hyp_47594, h_iff_hyp_74⟩ := OptimalSubvarieties.ArtinGaloisNs2432.witt_subspace_iff_lem_60 a.l.val_fld_5166 𝔮 𝔟 val_fld_1926 a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs val_fld_1926 (.inr (.inr rfl))
  have e1 : CoreArithmeticNs1418.E 20 R ≤ F^[1] R := core_arithmetic_le_lem_354 g (m := 0) s₂.1 le_rfl
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (F^[1] R) := le_trans s₂.1 (core_arithmetic_le_lem_4074 g R).le
  have e2 := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) mvpoly_poly_eq_lem_1986 e1 e1
  have matrix_linear_eq_lem_9940 := (matrix_linear_le_lem_32 g s₂.1 (PureShimuraBounds.ArtinGaloisNs2270.ad mvpoly_poly_eq_lem_1986 e2 e2)).trans (core_arithmetic_le_lem_5572 g (n := 99) (by decide) R)
  replace e1 := e1.trans (core_arithmetic_le_lem_5572 g (n := 99) (by decide) R)
  have nb : ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → OptimalSubvarieties.ArtinGaloisNs1668 𝔟 T := fun T k =>
    (((a.l.val_fld_3830 g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.matrix_linear_le_lem_1848 a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, val_fld_1926, val_fld_1400, 𝒟, t, a1, a2, a3, ⟨⟨artin_galois_mem_lem_526.1.1.trans e1, artin_galois_mem_lem_526.1.2.trans e1⟩, artin_galois_mem_lem_526.2.1.trans e1, fun i => (artin_galois_mem_lem_526.2.2.1 i).trans e1,
    le_trans artin_galois_mem_lem_526.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 ⟨γ, hγ, OptimalSubvarieties.ArtinGaloisNs2432.submodule_abs_mem_lem_56 c1 s1⟩ e1, N, matrix_linear_ne_zero_lem_38.trans (core_arithmetic_le_lem_5572 g (Nat.zero_le 99) R), matrix_linear_mem_lem_616⟩, 𝔥, G,
    OptimalSubvarieties.ArtinGaloisNs2432.witt_subspace_prop_of_submodule_abs_lem a.l hγ a1.2.1 s.le.1 s.le.2.2.1 h_step_hyp_47594 e1 matrix_linear_eq_lem_9940 (OptimalSubvarieties.ArtinGaloisNs2432.submodule_abs_mem_lem_56 c1 s1) (OptimalSubvarieties.ArtinGaloisNs2432.submodule_abs_mem_lem_56 c2 s2),
    ⟨N', p2.trans (core_arithmetic_le_lem_5572 g (by decide) R), core_arithmetic_ne_zero_lem_70⟩, h_iff_hyp_74, fun w w' => ⟨fun ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => ?_, fun ⟨k, r⟩ => ⟨(h_iff_hyp_74 _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (matrix_linear_le_lem_512 _ _ _).2 ⟨((h.2.1 _ _).1 (matrix_linear_mem_lem_328 (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := (h_iff_hyp_74 _).1 linear_recurrence_eq_lem_486
  obtain ⟨rfl, rfl⟩ := matrix_linear_eq_lem_12146 e
  obtain ⟨-, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820⟩ := (matrix_linear_le_lem_512 _ _ _).1 linear_recurrence_eq_lem_500
  exact ⟨linear_recurrence_eq_lem_320, ⟨nb _ linear_recurrence_eq_lem_320, core_arithmetic_le_of_matrix_zmod_lem⟩, linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_844, core_arithmetic_eq_lem_21820⟩
end MixedShimuraBounds.ComplexAnalyticNs40
