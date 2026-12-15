import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2078
import Proofs.MatrixLinear.CoreArithmeticNs2522DiscrFinrankDvd
import Proofs.CoreArithmetic.CoreArithmeticNs2522InjEqPred4
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsPred152

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CategoryTheory

variable {K : AlgClosureLoc10} [NumberField K] {A A' : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type}

section
open Matrix

omit [NumberField K] in
private theorem SchemesCurvesNs684.matrix_eq_lem_1502 (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : ConvexMeasureNs60 g => (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

private theorem MatrixLinearNs2484.schemes_curves_eq_of_matrix_lem {P : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ} {j : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ} (p : MatrixLinearNs2484 P j)
    {c : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i => ((1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
private theorem SchemesCurvesNs684.schemes_curves_eq_lem_80 (F : SchemesCurvesNs684 A e g) (N : ℕ+) (m : ConvexMeasureNs60 g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (ArtinGaloisNs1088.map A e rfl : CoreArithmeticNs1034 A →+ _) := SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem SchemesCurvesNs18.schemes_curves_prop_lem_950 (h : SchemesCurvesNs18) (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : CoreArithmeticNs92 K) (P : CoreArithmeticNs1034 A) (P' : CoreArithmeticNs1034 A') z w, IsOfFinAddOrder P → ArtinGaloisNs1088.map A e rfl P = F.exp z →
      ArtinGaloisNs1088.map A' e rfl P' = F'.exp (T z) → ArtinGaloisNs1088.map A e rfl (s • P) = F.exp w → ArtinGaloisNs1088.map A' e rfl (s • P') = F'.exp (T w)) :
    Isomorphic A A' := by
  obtain ⟨a, ha⟩ := F.matrix_eq_lem_1502 F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.matrix_eq_lem_1502 F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.val_fld_1082.schemes_curves_eq_of_matrix_lem ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.core_arithmetic_exists_lem_774 F' linear
  have value : ∀ q, ArtinGaloisNs1088.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (ArtinGaloisNs1088.map A' e rfl : CoreArithmeticNs1034 A' →+ _) := SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.prop_fld_370 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.schemes_curves_eq_lem_80 N m) (F.map_torsion _) (value _) (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

private theorem schemes_curves_eq_of_scheme_lem_1028 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : ev P (f ⁻¹ᵁ U) (f.app U s) = ev (P ≫ f) U s := by
  unfold ev
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : WittSubspaceNs1084 Y ι) (f : X ≅ Y)

private instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

private noncomputable def WittSubspaceNs1084.tensorLiouvilleDef_10 : WittSubspaceNs1084 X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  ratio_self j := by rw [c.ratio_self, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [schemes_curves_eq_of_scheme_lem_1028, schemes_curves_eq_of_scheme_lem_1028, schemes_curves_eq_of_scheme_lem_1028]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [schemes_curves_eq_of_scheme_lem_1028]
    exact hp R e (P ≫ f.hom) hP

private theorem WittSubspaceNs1084.schemes_curves_iff_lem_212 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) :
    (c.tensorLiouvilleDef_10 f).SchemesCurvesNs414 P x ↔ c.SchemesCurvesNs414 (P ≫ f.hom.left) x := by
  simp only [WittSubspaceNs1084.SchemesCurvesNs414, WittSubspaceNs1084.tensorLiouvilleDef_10, schemes_curves_eq_of_scheme_lem_1028]
  rfl

end

omit [NumberField K] in
theorem SchemesCurvesNs802.schemes_curves_prop_lem_350 {H : ℕ} {p : K → Prop} (h : SchemesCurvesNs802 H p A') (i : Isomorphic A A') :
    SchemesCurvesNs802 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : CoreArithmeticNs1034 A, (φ P).artinGaloisDef_16 = P.artinGaloisDef_16 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.tensorLiouvilleDef_10 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.schemes_curves_iff_lem_212, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.schemes_curves_iff_lem_212 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (c.schemes_curves_iff_lem_212 f _ y).2 ?_⟩
    have : P.artinGaloisDef_16 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end CoreArithmeticNs2522
