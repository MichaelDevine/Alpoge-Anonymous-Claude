import Proofs.CoreArithmetic.XCoreArithmetic792
import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
section
variable {n l p : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : CoreArithmeticNs1920 n A}
theorem core_arithmetic_eq_zero_lem_944 (f : MatrixLinearNs1250 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem core_arithmetic_eq_lem_1262 {φ₀ : A →+* A} {φ : MatrixLinearNs1250 1 A →+* MatrixLinearNs1250 1 A} (p0 : p ≠ 0) (h : IsCoreArithmeticEqPred306 p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := core_arithmetic_eq_zero_lem_944 f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem det_eq_lem_134 (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : artin_galois_exists_of_poly_lem H μ (X' * Y) = artin_galois_exists_of_poly_lem H μ X' * artin_galois_exists_of_poly_lem H μ Y := by
  rw [artin_galois_exists_of_poly_lem, artin_galois_exists_of_poly_lem, artin_galois_exists_of_poly_lem, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem polynomial_rings_eq_lem_3870 (τ : A →+* B) : artin_galois_exists_of_poly_lem H μ (G.map τ) = τ (artin_galois_exists_of_poly_lem H μ G) := (τ.map_det _).symm
theorem core_arithmetic_prop_of_det_abs_lem {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : MatrixLinearNs1720 p A) (c : ConvexMeasureCellNs6 φ G₁ G k) (u : coreArithmeticDef_382 p H μ Λ G₁) (a : IsUnit k.det)
    (f : CoreArithmeticNs3732 H μ k) (h : IsUnit (artin_galois_exists_of_poly_lem H μ G)) : IsUnit (artin_galois_exists_of_poly_lem H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (artin_galois_exists_of_poly_lem H μ k) := .of_mul_eq_one_right (artin_galois_exists_of_poly_lem H μ k⁻¹) (by
    rw [← det_eq_lem_134 z, nonsing_inv_mul _ a, artin_galois_exists_of_poly_lem, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← det_eq_lem_134 z, c, ← polynomial_rings_eq_lem_3870, Matrix.map_mul, det_eq_lem_134, polynomial_rings_eq_lem_3870 (G := G₁)] at this
  · exact val_mem_lem_76 ((Ideal.span_singleton_le_iff_mem _).2 (CoreArithmeticNs2402.matrix_linear_eq_lem_128 P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, coeffDef_30, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
variable (e) in
structure CoreArithmeticNs2114 : Prop extends WittSubspaceNs754 e where
  core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12
  matrix_linear_eq_lem_308 : ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 _ m R), a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, IsCoreArithmeticEqPred306 p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → CoreArithmeticNs2796 p e.H a φ₀ x₀ G₀ →
    coreArithmeticDef_382 p e.H e.μ ⊤ G → IsArtinGaloisNeZeroPred6 e.H ⊤ k₀ → ConvexMeasureCellNs6 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × CoreArithmeticNs1920 _ _,
    IsArtinGaloisNeZeroPred6 e.H ⊤ z.2 ∧ CoreArithmeticNs3732 e.H e.μ z.2 ∧ (∃ G₁, CoreArithmeticNs2796 p e.H a φ z.1 G₁ ∧ ConvexMeasureCellNs6 φ G₁ G z.2) ∧
    ∃ Y, SchemesCurvesNs588 e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  IsMvpolyPolyIdealExistsPred70 : ∀ (r : PolynomialRingsNs1660 e.toLoc) N (𝔞 : MatrixLinearNs2008 r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.CoreArithmeticNs2910 ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.CoreArithmeticNs2910 ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem core_arithmetic_eq_lem_20176 (k : PolynomialRingsNs1928 WittSubspaceNs754) (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred44) : PolynomialRingsNs1928 CoreArithmeticNs2114 := (k.core_arithmetic_eq_lem_264 ((polyDef_58 matrix_linear_eq_lem_308).core_arithmetic_eq_lem_264 (polyDef_58 (IsMvpolyPolyIdealExistsPred70 core_arithmetic_eq_lem_3080)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, core_arithmetic_eq_lem_3080, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.matrix_linear_eq_lem_7568 s).2.2 1 _ _ _ _ r.tensorPower.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : PolynomialRingsNs1660 e.toLoc} {𝔞 : MatrixLinearNs2008 r N} {P P' Q Q' : ArtinGaloisNs1088 e}
theorem core_arithmetic_eq_lem_21494 (r : PolynomialRingsNs1660 e.toLoc) : e.artinGaloisDef_1360.comp constantCoeff = constantCoeff.comp r.φ₁ := core_arithmetic_eq_lem_1262 combinatorics_graph_prop_lem_2.ne_zero r.tensorPower.1
theorem core_arithmetic_dvd_lem_44 (r : PolynomialRingsNs1660 e.toLoc) : ConvexMeasureDynNs e (r.ι.comp C) r.φ := ⟨r.core_arithmetic_dvd_lem_44.1, r.core_arithmetic_dvd_lem_44.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.tensorPower.2.1 (C c)).trans (congrArg r.ι (r.tensorPower.1.2.2.2 c)), r.core_arithmetic_dvd_lem_44.2.2.1⟩
theorem matrixLinearDef_1018 {f} (h : ¬ (p : MatrixLinearNs1250 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.core_arithmetic_dvd_lem_44.2.2.1.exists_inv fun z => h (r.core_arithmetic_dvd_lem_44.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (CoreArithmeticNs3984.matrix_det_le_lem_18 (z := y * r.ι f) r.core_arithmetic_dvd_lem_44.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem core_arithmetic_exists_lem_1228 {a a' : ComplexAnalyticNs64 e.w 𝒞 e.s L} {x x'} (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) :
    (∃ E, a.ArtinGaloisNs2186 (e.ι.comp x) P.y E) ∧ ∃ E, a'.ArtinGaloisNs2186 (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace CoreArithmeticNs2114
variable (κ : CoreArithmeticNs2114 e)
include κ
theorem pS : MatrixLinearNs1720 p (MatrixLinearNs1250 1 e.W) := (κ.core_arithmetic_eq_lem_3080 p 1 _ _ combinatorics_graph_prop_lem_2 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64).2.2.1
theorem inj_eq_lem_382 (r : PolynomialRingsNs1660 e.toLoc) : Lift p r.φ₁ := (κ.core_arithmetic_eq_lem_3080 p 1 _ _ combinatorics_graph_prop_lem_2 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64).2.1 _ r.tensorPower.1
theorem inj_exists_lem_48 (r : PolynomialRingsNs1660 e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  ideal_eq_zero_lem_28 κ.pS fun i => abs_dvd_lem r.core_arithmetic_dvd_lem_44.2.2.2 r.core_arithmetic_dvd_lem_44.1.1 i f (h ▸ dvd_zero _)
section
variable {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} {f : a.R →+* MatrixLinearNs1250 1 e.W}
include ha
theorem monoAbsDef {x k₀} (w : coreArithmeticDef_382 p e.H e.μ ⊤ G) (h : IsIdealExistsPred74 a e.artinGaloisDef_1360 (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* MatrixLinearNs1250 1 e.W) × CoreArithmeticNs1920 _ _,
    IsIdealExistsPred74 a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.ideal_eq_lem_440 ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, cont_eq_zero_lem⟩ := κ.matrix_linear_eq_lem_308 _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) _ 1 _ _ x G₀ G k₀ r.tensorPower.1 this fb w u c
  have i := det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.core_arithmetic_eq_lem_5498 ha (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568) t.1 (ideal_le_lem_14 t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278, G₁, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184⟩ := matrix_linear_iff_lem_1092.1 g
  exact cont_eq_zero_lem z' ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278, ⟨G₁, κ.matrix_linear_eq_lem_11320 ha κ.pS (κ.inj_eq_lem_382 r) artin_galois_eq_lem_1364 l, artin_galois_eq_lem_4184⟩, 1, g1 ▸ κ.k.mvpoly_poly_eq_lem (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568) _, (mul_one _).trans g2⟩
theorem convexMeasureDef_278 {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : MatrixLinearNs1250 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.IsAbelianHeightsLePred24 ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.matrix_eq_lem_36 κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.matrix_linear_eq_lem_7568.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem card_abs_prod_le_lem {y E} (o : a.ArtinGaloisNs2186 (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : MatrixLinearNs1250 1 e.W →+* A} {I π z}
    (P : MatrixLinearNs1610 p I π) (m : TensorLiouvilleNs16 (Ideal.span {π}) (i.comp f) z) : CoreArithmeticInjNs2 e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.IsAbelianHeightsLePred24 ha P m h).symm.trans (congrArg i (κ.convexMeasureDef_278 ha h))⟩⟩
theorem core_arithmetic_exists_lem_1284 (F : IsIdealExistsPred74 a r.φ₁ G f k) (h : ¬ (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G) :
    ∃ G₁, MatrixLinearNs1196 e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := matrix_linear_iff_lem_1092.1 (matrix_linear_prop_lem_2404 F r.ι r.tensorPower.2.1)
  ⟨G₁, s, core_arithmetic_prop_of_det_abs_lem (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658) r.core_arithmetic_dvd_lem_44.1 t (κ.ideal_eq_lem_368 ha r.core_arithmetic_dvd_lem_44.1 r.core_arithmetic_dvd_lem_44.2.1 s) (det_eq_of_matrix_lem_126 u) v (polynomial_rings_eq_lem_3870 r.ι ▸ matrixLinearDef_1018 h)⟩
end
variable {a a' c : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem core_arithmetic_prop_of_coprime_lem_4 (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) {b b' : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ matrix_linear_exists_lem_1216 D p 3) (m' : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3) (u : P'.y = mvpoly_poly_eq_lem_4 α P.y ∧ P'.a = matrix_linear_prop_lem_860 p α * P.a * θ ∧ P'.E * coeff_deg_sum_mem_lem α = P.E)
    (v : Q'.y = mvpoly_poly_eq_lem_4 α' Q.y ∧ Q'.a = matrix_linear_prop_lem_860 p α' * Q.a * θ ∧ Q'.E * coeff_deg_sum_mem_lem α' = Q.E) : 𝔞.CoreArithmeticNs24 b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', matrix_linear_mem_lem_2048, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have core_arithmetic_le_lem_1308 := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.matrix_det_mem_lem_8 ha κ.pS (κ.inj_eq_lem_382 r) hb c h o F,
    by rw [Matrix.map_mul]; exact core_arithmetic_prop_lem_792 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 h o W u.1 u.2.2⟩, ⟨κ.matrix_det_mem_lem_8 ha' κ.pS (κ.inj_eq_lem_382 r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact core_arithmetic_prop_lem_792 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.matrix_linear_eq_lem_10246 ha' (κ.matrix_eq_lem_36 r.core_arithmetic_dvd_lem_44.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := core_arithmetic_prop_of_abs_lem_38 κ.core_arithmetic_eq_lem_106 (matrix_mem_lem_130 mQ (coprime_exists_lem_14 κ.core_arithmetic_eq_lem_106 matrix_linear_mem_lem_2048)) (matrix_mem_lem_130 m' (coprime_exists_lem_14 κ.core_arithmetic_eq_lem_106 m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * matrix_linear_prop_lem_860 p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (matrix_linear_prop_lem_860 p α), core_arithmetic_eq_lem_19636 h, mul_one,
        core_arithmetic_mem_lem_1310 κ.core_arithmetic_eq_lem_106 matrix_linear_mem_lem_2048.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, core_arithmetic_mem_lem_406 κ.core_arithmetic_eq_lem_106 m.1, mul_one, ← mul_assoc, mul_assoc _ _ (matrix_linear_prop_lem_860 p α), core_arithmetic_eq_lem_19636 h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := matrix_linear_eq_lem_2140 (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (matrix_eq_lem_1006 (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem core_arithmetic_eq_lem_10746 (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) {k} (m : k ∈ matrix_linear_exists_lem_1216 D p (3 * L)) : 𝔞.CoreArithmeticNs24 a a' x x' P (Q.core_arithmetic_eq_lem_134 k) :=
  let ⟨ha, ha', matrix_linear_mem_lem_2048, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', matrix_linear_mem_lem_2048, matrix_mem_lem_130 mQ (matrix_linear_mem_lem_2758 m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, polynomial_rings_exists_lem_506 (norm_le_lem_270.2 fun q =>
    (mul_one Q.a ▸ (core_arithmetic_le_lem_1774 (a := Q.a) (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 m.2.1 q).symm (norm_nonneg _) (core_arithmetic_mem_lem_518 mQ) (core_arithmetic_mem_lem_518 m)).matrix_det_eq_zero_lem_2
      (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_mem_lem_518 mQ) (core_arithmetic_iff_lem_468.1 matrix_linear_mem_lem_2048.2.2 q)) ψ⟩
theorem core_arithmetic_prop_of_coprime_lem (abs_lt_lem_178 : IsCoreArithmeticMemPred60 (rfl : IsCoreArithmeticMemPred56 = PolynomialRingsNs1928 _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.ArtinGaloisNs2186 (e.ι.comp x'') Q.y E) (s : 𝔞.CoreArithmeticNs24 a a' x (x''.comp η) P Q) : 𝔞.CoreArithmeticNs24 a c x x'' P Q := by
  obtain ⟨ha, ha', matrix_linear_mem_lem_2048, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have core_arithmetic_le_lem_1308 := dvd_mul_right 3 L
  have wn := prime_eventually_lem_4 (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have artinGaloisDef_144 := matrix_linear_prop_lem_2404 F' constantCoeff (core_arithmetic_eq_lem_21494 r)
  rw [e'] at artinGaloisDef_144 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.monoAbsDef (r := r) hc wn ((κ.matrix_linear_iff_lem_94 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha' c1 complex_analytic_ne_zero_lem_18 o).2 artinGaloisDef_144)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.monoAbsDef ha' wn artinGaloisDef_144).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.matrix_det_mem_lem_8 hc κ.pS (κ.inj_eq_lem_382 r) ha' c1 complex_analytic_ne_zero_lem_18 o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (matrix_eq_lem_1006 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.matrix_eq_lem_36 r.core_arithmetic_dvd_lem_44.1
  obtain ⟨z, m, rfl⟩ := κ.artin_galois_prop_lem_1510 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.core_arithmetic_exists_lem_932 hc pd m
  obtain rfl := κ.matrix_linear_eq_lem_12324 ha' pd (t (.id _)).1 (κ.matrix_linear_eq_lem_10246 hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.core_arithmetic_exists_lem_1284 ha T.1 hs
  refine ⟨ha, hc, matrix_linear_mem_lem_2048, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ core_arithmetic_prop_lem_556 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 o w W'⟩, z, Y₁, t₁,
    abs_lt_lem_178 L cp a ha _ _ _ (core_arithmetic_dvd_lem_44 r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.card_abs_prod_le_lem hc w pd m) ?_⟩
  convert ψ using 1
  have i := matrix_linear_eq_lem_2140 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (matrix_eq_lem_1006 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end CoreArithmeticNs2114
theorem core_arithmetic_eq_lem_1000 (k : PolynomialRingsNs1928 CoreArithmeticNs2114) (abs_lt_lem_178 : IsCoreArithmeticMemPred56) : IsCoprimeMemPred := (k.core_arithmetic_eq_lem_264 abs_lt_lem_178).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.core_arithmetic_prop_of_coprime_lem_4 s hb hb', fun _ hc _ _ _ _ o t w => κ.core_arithmetic_prop_of_coprime_lem u cp hc o w (t ▸ s), fun _ => κ.core_arithmetic_eq_lem_10746 s⟩

end PureShimura.CoreArithmeticNs1734.X
