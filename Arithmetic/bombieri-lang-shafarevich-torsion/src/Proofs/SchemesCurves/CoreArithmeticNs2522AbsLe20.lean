import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart2

namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry SchemesCurvesGaloisNs4 Limits

private theorem abs_le_lem_20 {F : Type} [Field F] (A : SchemesCurvesNs602 F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem schemes_curves_eq_lem_1290 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : SchemesCurvesNs602 F) :
    dim (schemesCurvesDef_38 φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (specMap φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (specMap φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem ncard_abs_le_of_inj_lem {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem ncard_abs_le_lem_66 {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (specMap j)] (A : SchemesCurvesNs602 F) :
    {P : ArtinGaloisNs1088 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : ArtinGaloisNs1088 (schemesCurvesDef_38 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := schemes_curves_eq_lem_2656 j A (RingHom.id K)
  refine le_trans (ncard_abs_le_of_inj_lem
    (ArtinGaloisNs1088.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => ArtinGaloisNs1088.ext ?_) (ncard_abs_le_of_inj_lem u.toAddMonoidHom u.injective)
  have k : specMap j ≫ P.artinGaloisDef_16 = specMap j ≫ Q.artinGaloisDef_16 := congrArg ArtinGaloisNs1088.artinGaloisDef_16 e
  exact (cancel_epi _).1 k

private theorem ncard_abs_le_lem_24 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : SchemesCurvesNs602 F) :
    {P : ArtinGaloisNs1088 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : ArtinGaloisNs1088 (schemesCurvesDef_38 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact ncard_abs_le_lem_66 φ.toRingHom A

theorem SchemesCurvesNs338.ncard_abs_le_of_finrank_lem {g d t : ℕ} (h : SchemesCurvesNs338 g d t) (F : Type) [Field F] [NumberField F] (A : SchemesCurvesNs602 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : ArtinGaloisNs1088 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : AlgClosureLoc10, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicNumbers).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicNumbers)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (ncard_abs_le_lem_24 φ.toRingEquiv A).trans
    (h K _ hK ((schemes_curves_eq_lem_1290 φ.toRingEquiv A).trans_le (abs_le_lem_20 A hg))).1

end CoreArithmeticNs2522
