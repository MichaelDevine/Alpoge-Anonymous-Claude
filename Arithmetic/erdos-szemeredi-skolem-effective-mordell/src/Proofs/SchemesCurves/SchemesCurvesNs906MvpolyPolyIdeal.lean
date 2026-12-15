import Proofs.SchemesCurves.SchemesCurvesNs906MatrixLinearEq

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs906
open CategoryTheory Limits AlgebraicGeometry MvPolynomial CoreArithmeticNs2522

variable {O ι F : Type} [CommRing O] [Field F] {f : MvPolynomial ι O} (M : SchemesCurvesNs446 (Ideal.span {f}))

abbrev MvpolyPolyIdealStruct (k : ι) (q : MvPolynomial ι O) : Type := Localization.Away (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k q)

def polynomial_rings_eq_lem_4130 (k : ι) (p : ι → MvPolynomial ι O) (i : ι) : MvPolynomial ι O →+* MvpolyPolyIdealStruct M k (p i) :=
  eval₂Hom ((algebraMap (M.ring k) (MvpolyPolyIdealStruct M k (p i))).comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C))
    fun j => IsLocalization.Away.invSelf (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (p i)) * algebraMap _ _ (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (p j))

abbrev abs_exists_lem_108 (k : ι) (q : MvPolynomial ι O) : Spec (.of (MvpolyPolyIdealStruct M k q)) ⟶ M.space.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (M.ring k) (MvpolyPolyIdealStruct M k q))) ≫ M.artin_galois_eq_lem_7100 k

theorem schemes_curves_eq_of_mvpoly_poly_lem_146 {k : ι} (a : M.ring k →+* F) (q : MvPolynomial ι O) :
    a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k q) = eval₂ (a.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)) (fun i => a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i))) q :=
  RingHom.congr_fun (show a.comp (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k) = eval₂Hom _ _ from ringHom_ext (by simp) (by simp)) q

theorem schemes_curves_exists_of_mvpoly_poly_lem_14 {k i : ι} {p : ι → MvPolynomial ι O} (t : MvpolyPolyIdealStruct M k (p i) →+* F) :
    ∃ e y, IsCoeffNeZeroPred4 M (Spec.map (CommRingCat.ofHom t) ≫ abs_exists_lem_108 M k (p i)) e y ∧ eval₂ e y (p i) ≠ 0 ∧
      t.comp (polynomial_rings_eq_lem_4130 M k p i) = eval₂Hom e ((eval₂ e y (p i))⁻¹ • fun j => eval₂ e y (p j)) := by
  have one := congrArg t (IsLocalization.Away.mul_invSelf (S := MvpolyPolyIdealStruct M k (p i)) (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (p i)))
  rw [map_mul, map_one] at one
  refine ⟨_, _, ⟨k, 1, t.comp (algebraMap _ _), by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc],
    fun _ => (RingHom.comp_apply _ ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C) _).symm, fun _ => (one_mul _).symm⟩, ?_, ?_⟩
  · rw [← schemes_curves_eq_of_mvpoly_poly_lem_146]
    exact left_ne_zero_of_mul_eq_one one
  · simp only [← schemes_curves_eq_of_mvpoly_poly_lem_146]
    exact ringHom_ext (by simp [polynomial_rings_eq_lem_4130]) fun j => by simp [polynomial_rings_eq_lem_4130, eq_inv_of_mul_eq_one_right one]

theorem schemes_curves_prop_lem_1208 {Q : Spec (.of F) ⟶ M.space.left} {e : O →+* F} {y : ι → F} (h : IsCoeffNeZeroPred4 M Q e y) {c : F} (hc : c ≠ 0) :
    IsCoeffNeZeroPred4 M Q e (c • y) := by
  obtain ⟨k, u, α, h₁, h₂, h₃⟩ := h
  exact ⟨k, Units.mk0 c hc * u, α, h₁, h₂, fun i => by simp [h₃, mul_assoc]⟩

theorem combinatorics_graph_exists_lem_4 : PolynomialRingsNs4 := by
  intro O ι _ f d₀ M hf hP N d p red hp h
  have := M.proper
  have matrix_det_eq_lem_252 : ∀ k α i, polynomial_rings_eq_lem_4130 M k (p α) i f = 0 := fun k α i => by
    have : IsReduced (Spec (.of (MvpolyPolyIdealStruct M k (p α i)))) := isReduced_of_isOpenImmersion (abs_exists_lem_108 M k (p α i))
    have : _root_.IsReduced (MvpolyPolyIdealStruct M k (p α i)) := (affine_isReduced_iff (.of _)).1 this
    refine (nilpotent_iff_mem_prime.2 fun J matrix_eq_zero_lem_168 => ?_).eq_zero
    obtain ⟨e, y, h_step_hyp_26704, -, q⟩ := schemes_curves_exists_of_mvpoly_poly_lem_14 M (algebraMap (MvpolyPolyIdealStruct M k (p α i)) J.ResidueField)
    obtain ⟨y₀, polynomial_rings_eq_lem_7266, -⟩ := (hP _ _).2 e y h_step_hyp_26704
    obtain ⟨⟨z, abelianHeightsDef_16, hz⟩, -⟩ := h _ e y y₀ polynomial_rings_eq_lem_7266
    obtain ⟨t, ht⟩ := hz α
    rw [← Ideal.algebraMap_residueField_eq_zero, ← RingHom.comp_apply, q, ht, smul_smul, coe_eval₂Hom,
      PolynomialRingsNs410.witt_subspace_eq_of_mvpoly_poly_lem_324 e hf, abelianHeightsDef_16, mul_zero]
  choose u hu using fun k α i => M.lift i _ (polynomial_rings_eq_lem_4130 M k (p α) i)
    (by rw [polynomial_rings_eq_lem_4130, eval₂Hom_X', mul_comm, IsLocalization.Away.mul_invSelf]) fun q hq =>
      (Ideal.span_le (I := RingHom.ker _)).2 (Set.singleton_subset_iff.2 (matrix_det_eq_lem_252 k α i)) hq
  have val : ∀ (F : Type) [Field F] k α i (t : Spec (.of F) ⟶ Spec (.of (MvpolyPolyIdealStruct M k (p α i)))) e y β,
      IsCoeffNeZeroPred4 M (t ≫ abs_exists_lem_108 M k (p α i)) e y → (fun j => eval₂ e y (p β j)) ≠ 0 →
        IsCoeffNeZeroPred4 M (t ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.artin_galois_eq_lem_7100 i) e fun j => eval₂ e y (p β j) := by
    intro F _ k α i t e y β h_step_hyp_47002 ne
    obtain ⟨t, rfl⟩ := Spec.map_surjective t
    obtain ⟨e', y', h_step_hyp_26704, n, q⟩ := schemes_curves_exists_of_mvpoly_poly_lem_14 M t.hom
    obtain ⟨y₀, polynomial_rings_eq_lem_7266, b₀, pr⟩ := (hP _ _).2 e y h_step_hyp_47002
    obtain rfl : e' = e := congrArg CommRingCat.Hom.hom (Spec.map_injective (((hP _ _).2 e' y' h_step_hyp_26704).2.2.1.symm.trans b₀))
    obtain ⟨c, rfl⟩ := (pr _ _ h_step_hyp_26704).1 rfl
    obtain ⟨⟨z, -, hz⟩, -⟩ := h _ e' y y₀ polynomial_rings_eq_lem_7266
    obtain ⟨s, hs⟩ := hz α
    obtain ⟨r, hr⟩ := hz β
    have v : ∀ j, eval₂ e' (c • y) (p α j) = c ^ d α * s * z j := fun j => by
      rw [PolynomialRingsNs410.witt_subspace_eq_of_mvpoly_poly_lem_324 e' (hp α j), congrFun hs j, mul_assoc]
      rfl
    have z₀ := right_ne_zero_of_mul (v i ▸ n)
    have a₀ := left_ne_zero_of_mul (v i ▸ n)
    rw [← hu] at q
    rw [hr] at ne ⊢
    refine schemes_curves_prop_lem_1208 M ⟨i, Units.mk0 _ z₀, t.hom.comp (u k α i), by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl, fun o => ?_, fun j => ?_⟩ (left_ne_zero_of_smul ne)
    · exact (RingHom.congr_fun q _).trans (eval₂Hom_C _ _ _)
    · rw [show (t.hom.comp (u k α i)) _ = _ from RingHom.congr_fun q _, eval₂Hom_X', Pi.smul_apply, v, v, smul_eq_mul,
        Units.val_mk0, inv_mul_eq_div, mul_div_mul_left _ _ a₀, mul_div_cancel₀ _ z₀]
  have fac : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left) e y α, IsCoeffNeZeroPred4 M Q e y →
      (fun j => eval₂ e y (p α j)) ≠ 0 → ∃ k i t, Q = t ≫ abs_exists_lem_108 M k (p α i) := by
    rintro F _ _ e y α ⟨k, c, a, rfl, h₂, h₃⟩ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    obtain rfl : a.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C) = e := RingHom.ext h₂
    rw [show y = (c : F) • fun i => a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)) from _root_.funext h₃, PolynomialRingsNs410.witt_subspace_eq_of_mvpoly_poly_lem_324 _ (hp α i), ← schemes_curves_eq_of_mvpoly_poly_lem_146] at hi
    exact ⟨k, i, Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift _ (right_ne_zero_of_mul hi).isUnit)), by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]⟩
  have some : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), ∃ e y α, IsCoeffNeZeroPred4 M Q e y ∧
      (fun j => eval₂ e y (p α j)) ≠ 0 := fun F _ Q => by
    obtain ⟨e, y, h_step_hyp_47002⟩ := (hP F Q).1
    obtain ⟨y₀, polynomial_rings_eq_lem_7266, -⟩ := (hP F Q).2 e y h_step_hyp_47002
    obtain ⟨α, hα⟩ := (h F e y y₀ polynomial_rings_eq_lem_7266).2
    exact ⟨e, y, α, h_step_hyp_47002, Function.ne_iff.2 hα⟩
  have base : ∀ k α i, (Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.artin_galois_eq_lem_7100 i) ≫ M.space.hom =
      abs_exists_lem_108 M k (p α i) ≫ M.space.hom := fun k α i => by
    rw [Category.assoc, Category.assoc, M.prop_fld_1150, M.prop_fld_1150, SchemesCurvesGaloisNs4.specMap, SchemesCurvesGaloisNs4.specMap, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hu, polynomial_rings_eq_lem_4130,
      eval₂Hom_comp_C]
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (ι × Fin N × ι) _ (fun a => abs_exists_lem_108 M a.1 (p a.2.1 a.2.2))
    fun x => by
      obtain ⟨e, y, α, h_step_hyp_47002, ne⟩ := some _ (M.space.left.fromSpecResidueField x)
      obtain ⟨k, i, t, ht⟩ := fac _ _ e y α h_step_hyp_47002 ne
      exact ⟨(k, α, i), t default, by
        rw [← Scheme.Hom.comp_apply, ← ht]
        exact Scheme.fromSpecResidueField_apply _ _⟩
  have agree : ∀ k α i l β j, pullback.fst (abs_exists_lem_108 M k (p α i)) (abs_exists_lem_108 M l (p β j)) ≫
      Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.artin_galois_eq_lem_7100 i =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.artin_galois_eq_lem_7100 j := fun k α i l β j => by
    have := isReduced_of_isOpenImmersion (pullback.fst (abs_exists_lem_108 M k (p α i)) (abs_exists_lem_108 M l (p β j)) ≫ abs_exists_lem_108 M k (p α i))
    refine ext_of_fromSpecResidueField_eq _ _ M.space.hom _ dense_univ (fun x _ => ?_) ?_
    · have key : ∀ (F : Type) [Field F] (t : Spec (.of F) ⟶ pullback (abs_exists_lem_108 M k (p α i)) (abs_exists_lem_108 M l (p β j))),
          (t ≫ pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.artin_galois_eq_lem_7100 i =
            (t ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.artin_galois_eq_lem_7100 j := fun F _ t => by
        obtain ⟨e, y, γ, h_step_hyp_47002, ne⟩ := some F ((t ≫ pullback.fst _ _) ≫ abs_exists_lem_108 M k (p α i))
        have v₁ := val F k α i _ e y γ h_step_hyp_47002 ne
        rw [Category.assoc t, pullback.condition, ← Category.assoc t] at h_step_hyp_47002
        exact (((hP F _).2 _ _ (val F l β j _ e y γ h_step_hyp_47002 ne)).2.2.2 _ _ v₁).2 ⟨1, (one_smul _ _).symm⟩
      exact (Category.assoc _ _ _).symm.trans ((key _ (Scheme.fromSpecResidueField _ x)).trans (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc (pullback.snd _ _), base, base, pullback.condition_assoc]
  obtain ⟨g, hg⟩ : ∃ g : M.space.left ⟶ M.space.left, ∀ k α i,
      abs_exists_lem_108 M k (p α i) ≫ g = Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.artin_galois_eq_lem_7100 i :=
    ⟨𝒰.glueMorphisms (fun a => Spec.map (CommRingCat.ofHom (u a.1 a.2.1 a.2.2)) ≫ M.artin_galois_eq_lem_7100 a.2.2)
      fun a b => agree a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2, fun k α i => 𝒰.ι_glueMorphisms _ _ (k, α, i)⟩
  refine ⟨Over.homMk g (𝒰.hom_ext _ _ fun a => (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M.space.hom) (hg a.1 a.2.1 a.2.2)).trans (base a.1 a.2.1 a.2.2))), fun F _ Q e y α h_step_hyp_47002 ne => ?_⟩
  obtain ⟨k, i, t, rfl⟩ := fac F Q e y α h_step_hyp_47002 ne
  change IsCoeffNeZeroPred4 M (_ ≫ g) e _
  rw [Category.assoc t, hg]
  exact val F k α i t e y α h_step_hyp_47002 ne

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs906
