import Proofs.CombinatoricsGraph.PolynomialRingsNs1210MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.PolynomialRingsNs1210
open PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 Subring
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open ArtinGaloisNs1350.CombinatoricsGraphNs618 (inj_eq_lem_352 matrix_linear_eq_lem_8470 artin_galois_eq_lem_146 artin_galois_exists_lem_764 artin_galois_eq_lem_12 zmod_eq_lem_358 tot_deg_le_of_mvpoly_poly_lem_204 artin_galois_eq_lem_2514 matrix_linear_mem_lem_526 coeff_eq_lem_306 artin_galois_eq_lem_9866 artin_galois_eq_lem_9130 finrank_inj_card_eq_lem polynomial_rings_eq_of_mvpoly_poly_lem_898 SchemesCurvesNs450)
open MatrixLinearNs2048 (Val)
open ConvexMeasureNs1604 (ConvexMeasureCellNs8)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {W : ArtinGaloisNs530 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : IsPolynomialRingsEqPred490 D.n ℝ}

section
open TensorProduct
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (p : A →+* A') (q : B →+* B')
  (c : g.comp p = q.comp f) (ex : ∀ (X : Type) [CommRing X] (u : A' →+* X) (v : B →+* X), u.comp p = v.comp f →
    ∃ w : B' →+* X, w.comp g = u ∧ w.comp q = v) (un : ∀ w : B' →+* B', w.comp g = g → w.comp q = q → w = .id _)
include c ex un
theorem push (h : f.Etale ∧ f.Finite) : g.Etale ∧ g.Finite := by
  let := f.toAlgebra; let := p.toAlgebra; let := g.toAlgebra; let := (g.comp p).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := h.1
  have : Module.Finite A B := h.2
  let l : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨q, fun a => (RingHom.congr_fun c a).symm⟩ fun _ _ => .all _ _
  have e : ∀ a b, l (a ⊗ₜ b) = g a * q b := fun _ _ => rfl
  obtain ⟨w, a, b⟩ := ex (A' ⊗[A] B) _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  replace a : ∀ x, w (g x) = x ⊗ₜ 1 := RingHom.congr_fun a
  replace b : ∀ x, w (q x) = 1 ⊗ₜ x := RingHom.congr_fun b
  let E : A' ⊗[A] B ≃ₐ[A'] B' := .ofBijective l ⟨Function.LeftInverse.injective (g := w) fun x => x.inductionOn (motive := fun x => w (l x) = x)
    (fun x y => by simp [e, a, b]) fun x y r s => by rw [map_add, map_add, r, s], Function.RightInverse.surjective (g := w)
    (RingHom.congr_fun (un (l.toRingHom.comp w) (RingHom.ext fun x => by simp [e, a]) (RingHom.ext fun x => by simp [e, b])))⟩
  exact ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩
theorem schemes_curves_finite_lem_46 {a : A} (i : IsUnit (p a)) (h : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) :
    g.Etale ∧ g.Finite := by
  have i' : IsUnit (q (f a)) := (RingHom.congr_fun c a : g _ = q _) ▸ i.map g
  have r : (Localization.awayMap f a).comp (algebraMap _ _) = (algebraMap _ _).comp f := RingHom.ext (TensorLiouvilleNs16.T.artin_galois_eq_lem_5742 f a)
  have r1 := IsLocalization.Away.lift_comp (S := Localization.Away a) a i
  have r2 := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) (f a) i'
  refine push (IsLocalization.Away.lift a i) (IsLocalization.Away.lift (f a) i') (IsLocalization.ringHom_ext (.powers a) ?_)
    (fun X _ u v k => ?_) (fun w u v => un w u (by rw [← r2, ← RingHom.comp_assoc, v])) h
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, r, r1, ← RingHom.comp_assoc, r2, c]
  · obtain ⟨w, b, b'⟩ := ex X u (v.comp (algebraMap _ _)) (by rw [RingHom.comp_assoc, ← r, ← RingHom.comp_assoc, ← k, RingHom.comp_assoc, r1])
    exact ⟨w, b, IsLocalization.ringHom_ext (.powers (f a)) (by rw [RingHom.comp_assoc, r2, b'])⟩
omit c ex un
theorem schemes_curves_prop_of_surj_lem_2 {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} (p : A →+* Z) (q : B →+* Y) (sp : Function.Surjective p)
    (sq : Function.Surjective q) (surjDef_24 : Z ≤ Y) (c : ∀ a, (q (f a)).1 = p a) (ker : ∀ (X : Type) [CommRing X] (w : B →+* X),
      (∀ a, p a = 1 → w (f a) = 1) → RingHom.ker q ≤ RingHom.ker w) (hz : h ∈ Z) (n : h ≠ 0) (e : S = matrix_linear_iff_lem_906 Z h hz) (e' : S' = matrix_linear_iff_lem_906 Y h (surjDef_24 hz))
    (l : S ≤ S') (IsSchemesCurvesNeZeroPred10 : Z ≤ S) (hu : IsUnit (inclusion IsSchemesCurvesNeZeroPred10 ⟨h, hz⟩)) {a : A} (i : IsUnit (((inclusion IsSchemesCurvesNeZeroPred10).comp p) a))
    (E : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) : (inclusion l).Etale ∧ (inclusion l).Finite := by
  have artinGaloisDef_1116 : Y ≤ S' := e' ▸ schemes_curves_le_lem_84 _
  let := (inclusion IsSchemesCurvesNeZeroPred10).toAlgebra
  let := (inclusion artinGaloisDef_1116).toAlgebra
  have := schemes_curves_prop_lem_1048 hz n e IsSchemesCurvesNeZeroPred10
  have := schemes_curves_prop_lem_1048 _ n e' artinGaloisDef_1116
  refine schemes_curves_finite_lem_46 _ ((inclusion artinGaloisDef_1116).comp q) (RingHom.ext fun a => Subtype.ext (c a).symm) (fun X _ u w r => ?_) (fun w _ r =>
    IsLocalization.ringHom_ext (.powers (⟨h, surjDef_24 hz⟩ : Y)) (RingHom.ext (sq.forall.2 (RingHom.congr_fun r)))) i E
  replace r : ∀ a, u (inclusion IsSchemesCurvesNeZeroPred10 (p a)) = w (f a) := RingHom.congr_fun r
  have k := ker X w fun a k => by rw [← r, k, map_one, map_one]
  obtain ⟨w₀, e₀⟩ : ∃ w₀ : Y →+* X, ∀ b, w₀ (q b) = w b := ⟨q.liftOfSurjective sq ⟨w, k⟩, q.liftOfRightInverse_comp_apply _ _ ⟨w, k⟩⟩
  have e₁ : ∀ a, w₀ (inclusion surjDef_24 a) = u (inclusion IsSchemesCurvesNeZeroPred10 a) := sp.forall.2 fun a => by
    rw [r, ← e₀]; exact congrArg w₀ (Subtype.ext (c a).symm)
  obtain ⟨w₁, r'⟩ := schemes_curves_eq_lem_172 (surjDef_24 hz) n e' artinGaloisDef_1116 w₀ ((e₁ ⟨_, hz⟩ : w₀ ⟨_, surjDef_24 hz⟩ = _).symm ▸ hu.map u)
  exact ⟨w₁, IsLocalization.ringHom_ext (.powers (⟨h, hz⟩ : Z)) (RingHom.ext fun a => (RingHom.congr_fun r' (inclusion surjDef_24 a)).trans (e₁ a)),
    RingHom.ext fun b => (RingHom.congr_fun r' (q b)).trans (e₀ b)⟩
theorem schemes_curves_prop_lem_404 {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} {P Q : Subring A} (e : A →+* F) (le : P ≤ Q)
    (p : ∀ a, a ∈ Z ↔ ∃ b ∈ P, e b = a) (q : ∀ a, a ∈ Y ↔ ∃ b ∈ Q, e b = a) (surjDef_24 : Z ≤ Y) (ker : ∀ (X : Type) [CommRing X] (w : Q →+* X),
      (∀ a k, e a = 1 → w ⟨a, le k⟩ = 1) → ∀ b : Q, e b = 0 → w b = 0) (hz : h ∈ Z) (n : h ≠ 0) (r : S = matrix_linear_iff_lem_906 Z h hz)
    (r' : S' = matrix_linear_iff_lem_906 Y h (surjDef_24 hz)) (l : S ≤ S') (u : P →+* S) (v : ∀ a, (u a).1 = e a) {a : P} (i : IsUnit (u a))
    (E : (Localization.awayMap (inclusion le) a).Etale ∧ (Localization.awayMap (inclusion le) a).Finite) :
    (inclusion l).Etale ∧ (inclusion l).Finite :=
  schemes_curves_prop_of_surj_lem_2 (e.restrict P Z fun a k => (p _).2 ⟨a, k, rfl⟩) (e.restrict Q Y fun a k => (q _).2 ⟨a, k, rfl⟩)
    (fun a => let ⟨b, k, w⟩ := (p _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) (fun a => let ⟨b, k, w⟩ := (q _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) surjDef_24
    (fun _ => rfl) (fun X _ w k b c => ker X w (fun a c c' => k ⟨a, c⟩ (Subtype.ext c')) b (congrArg Subtype.val c)) hz n r r' l
    (r ▸ schemes_curves_le_lem_84 _) (.of_mul_eq_one ⟨_, r ▸ abs_ne_zero_lem_48 hz⟩ (Subtype.ext (mul_inv_cancel₀ n))) ((congrArg IsUnit (Subtype.ext (v a))).mp i) E
end
open MvPolynomial NumberField
theorem schemes_curves_mem_lem_280 (h : ∀ (a : 𝓞 K) (c : AlgebraicNumbers), c.1 = (a : K) → W.κ a = algebraMap _ _ c) (a : 𝓞 K) : W.κ a ∈ IsAbelianHeightsLePred24 W.F V.toSubring := by
  have k : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  obtain ⟨w, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (k.tower_top (A := V))
  rw [h a ⟨_, mem_algebraicClosure_iff'.2 k.tower_top⟩ rfl]
  exact matrix_linear_mem_lem_932 ((congrArg (· ∈ V) r).mp w.2)
theorem matrix_linear_eq_lem_3344 {N : ℕ} (n : V.valuation N = 1) : (N : W.F)⁻¹ ∈ IsAbelianHeightsLePred24 W.F V.toSubring :=
  ⟨(N : AlgebraicNumbers)⁻¹, (V.valuation_le_one_iff _).1 (by simp [n]), by simp⟩
theorem mvpoly_poly_eq_lem_74 (c : m.κ →₀ ℕ) : (∏ l ∈ c.support, (⟨_, m.core_arithmetic_mem_lem_880 V l⟩ : m.A V ⊤) ^ c l).1 = m.prod_eq_lem_2 c := by simp; rfl
theorem finrank_submodule_le_of_coeff_lem (h : CoreArithmeticNs578 ψ (m.z (ε.symm i)) e) {X : Type} [CommRing X] (w : m.B V A →+* X) (k) (r : w ⟨m.z (ε.symm i), k⟩ = 1)
    (b : m.B V A) (u : e b = 0) : w b = 0 := by
  obtain ⟨N, b', d, r'⟩ := IsMvpolyPolySuppLePred16 (fun _ => ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.coeff_mem_lem_16) ⟨_, k⟩ (m.matrix_linear_mem_lem_1776 _) b
  obtain rfl : b' = 0 := Subtype.ext (inj_eq_lem_352 (((h.iff d).2 ((r' _ (e.comp (Subring.subtype _)) (h.mvpoly_poly_eq_lem (m.matrix_linear_mem_lem_1776 _))).trans u)).symm.trans (by simp)))
  rw [← r' _ w r, map_zero]
theorem measurableDef_2 (t : CoreArithmeticNs1994 o m ε W ψ) {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (fin : SchemesCurvesNs588 (SchemesCurvesNs726.fin (W := W) (H := H) (N := N)))
    (gen : SchemesCurvesNs588 (SchemesCurvesNs726.gen (W := W) (H := H) (N := N))) (v : ConvexMeasureNs412 M) (n : V.valuation N = 1) (L : ConvexMeasureCellNs8 (D' := D) o 1 M A) (E : m.SchemesCurvesNs856 V A) :
    W.SchemesCurvesNs856 V.toSubring M := fun j => by
  obtain ⟨g1, g2, -, T₀, hT, val_iff_lem_160⟩ := gen j
  obtain ⟨le, E⟩ := E
  have sl : ∀ {S}, W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
    intro S
    rw [g1, closure_le]
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have s0 := sl.1 le_rfl
  generalize W.i j = i at *
  have val_iff_lem_160 : ∀ l, l = i ∨ l ∈ T₀ → X l ∣ W.U j := fun l k => k.elim (fun k => k ▸ (dvd_mul_right _ _).trans val_iff_lem_160) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans val_iff_lem_160
  obtain ⟨e, h⟩ := expDef_4 (i := i) t fun k => let ⟨_, u⟩ := val_iff_lem_160 _ (.inl rfl); g2 (by simp [ArtinGaloisNs530.h, u, k])
  have submoduleDef_248 : IsAbelianHeightsLePred24 W.F V.toSubring ≤ W.Z V.toSubring i := le_sup_left
  have matrix_le_lem_204 : ∀ a, W.κ a ∈ W.Z V.toSubring i := fun a => submoduleDef_248 (schemes_curves_mem_lem_280 fin.2.2.2 a)
  have hz : W.h i j 1 ∈ W.Z V.toSubring i := core_arithmetic_le_lem_10 matrix_le_lem_204 schemes_curves_le_lem_324 _
  have surjDef_24 : W.Z V.toSubring i ≤ W.B V.toSubring M i := fun a u => let ⟨_, f, p, _, r⟩ := core_arithmetic_exists_lem_1032 t h u; r ▸ core_arithmetic_exists_lem_606 t h v L f (le p)
  have IsSchemesCurvesNeZeroPred10 : W.Z V.toSubring i ≤ W.S j ⊔ IsAbelianHeightsLePred24 W.F V.toSubring := schemes_curves_le_lem_160 le_sup_right fun l => le_sup_left (a := W.S j) (s0.1.2 l)
  have polynomialRingsDef_692 : W.S j ≤ matrix_linear_iff_lem_906 _ _ hz := sl.2 ⟨⟨fun a => schemes_curves_le_lem_84 _ (matrix_le_lem_204 a), fun l => schemes_curves_le_lem_84 _ (schemes_curves_le_lem_324 l)⟩,
    schemes_curves_le_lem_84 _ (submoduleDef_248 (matrix_linear_eq_lem_3344 n)), abs_ne_zero_lem_48 _⟩
  have e1 := le_antisymm (sup_le polynomialRingsDef_692 (submoduleDef_248.trans (schemes_curves_le_lem_84 hz))) (schemes_curves_ne_zero_lem_34 _ g2 IsSchemesCurvesNeZeroPred10 (le_sup_left (a := W.S j) s0.2.2))
  have e2 := le_antisymm (sup_le (fun _ k => (polynomialRingsDef_692 k).imp fun _ => @surjDef_24 _) (schemes_curves_le_lem_84 (surjDef_24 hz)))
    (schemes_curves_ne_zero_lem_34 _ g2 le_sup_right (le_sup_left (a := W.S j) s0.2.2))
  obtain ⟨p, tensor_liouville_eq_lem⟩ : ∃ p : m.A V ⊤ →+* ↥(W.S j ⊔ IsAbelianHeightsLePred24 W.F V.toSubring), ∀ a, (p a).1 = e a :=
    ⟨e.restrict _ _ fun a k => IsSchemesCurvesNeZeroPred10 (core_arithmetic_mem_lem_244 t h a k), fun _ => rfl⟩
  obtain ⟨c, k, u⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 t hT i (m.A V ⊤).subtype Subtype.val_injective (⟨_, m.core_arithmetic_mem_lem_880 V ·⟩) (fun _ => rfl) p fun l k => by
    obtain ⟨P, r⟩ := val_iff_lem_160 l k
    refine .of_mul_eq_one ⟨_, mul_mem (IsSchemesCurvesNeZeroPred10 (core_arithmetic_le_lem_10 matrix_le_lem_204 schemes_curves_le_lem_324 P)) (le_sup_left (a := W.S j) s0.2.2)⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, tensor_liouville_eq_lem, core_arithmetic_mem_lem_562 t h, ← mul_assoc, Subring.coe_one, mul_inv_eq_one₀ g2, ArtinGaloisNs530.h, r, eval₂_mul, eval₂_X]; rfl
  refine ⟨sup_le_sup_left (submoduleDef_248.trans surjDef_24) _, schemes_curves_prop_lem_404 e le
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := core_arithmetic_exists_lem_1032 t h k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ core_arithmetic_mem_lem_244 t h f b⟩)
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := core_arithmetic_exists_lem_332 t h v L k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ core_arithmetic_exists_lem_606 t h v L f b⟩) surjDef_24
    (fun X _ w r => finrank_submodule_le_of_coeff_lem h w _ (r _ (m.core_arithmetic_mem_lem_880 V _) (h.mvpoly_poly_eq_lem (m.matrix_linear_mem_lem_1776 _)))) hz g2 e1 e2 _ p tensor_liouville_eq_lem ?_ (E c k _ (mvpoly_poly_eq_lem_74 c))⟩
  rw [map_prod]
  exact IsUnit.prod_iff.2 fun l k => by rw [map_pow]; exact (u l k).pow _
theorem polynomial_rings_le_lem_16 : MatrixLinearNs2338 := fun _ _ _ _ _ o _ _ _ _ _ H N t fin gen =>
  ⟨fun M v => let ⟨_, L⟩ := matrix_abs_exists_lem_16 o M; measurableDef_2 (V := ⊤) (H := H) t fin gen v (((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1
    (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fin.2.2.1.ne'))))) L (core_arithmetic_eq_lem_20876 t.is.1 v L).artin_galois_eq_lem_10162,
    fun _ _ _ => measurableDef_2 (H := H) t fin gen⟩

end PureShimura.PolynomialRingsNs526.PolynomialRingsNs1210
