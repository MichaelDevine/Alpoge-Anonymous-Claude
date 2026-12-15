import Proofs.ArtinGalois.CoreArithmeticNs1384ArtinGalois944
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace CoreArithmeticNs1384

open CategoryTheory AlgebraicGeometry MonObj NumberField Module SchemesCurvesGaloisNs4 CoreArithmeticNs2522 CoreArithmeticNs1526

def WellDefined (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (SearchProcedure (Fin n → ℚ)))) : Prop :=
  ∀ (K : Ground) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, CombinatoricsGraphNs914 β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : AbelianVariety K, A.AbsStruct18 b δ ∧ CoreArithmeticNs3336 (β.equivFun.symm ·) x A

def SchemesCurvesStruct246 : Prop :=
  (∀ (F : Type) [Field F] (A : AbelianVariety F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : Ground) (A : AbelianVariety K), topologicalKrullDim A.X.left = A.primeSpectrumDef_2 ∧ ∀ (B : AbelianVariety K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.ConvexMeasureConeNs22 o Z → A.ConvexMeasureConeNs22 o Z) ∧
    ∀ e C, WellDefined fun T => coreArithmeticDef_1296 T e C

open SchemesCurvesNs36.SchemesCurvesNs536 ArtinGaloisNs790.SchemesCurvesNs456 ArtinGaloisNs790.SchemesCurvesNs92 in
theorem schemes_curves_eq_lem_2098 {F : Type} [Field F] (A : AbelianVariety F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := schemes_curves_exists_lem_162 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((schemes_curves_le_lem_220 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (mvpoly_poly_le_of_submodule_lem C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', IsConvexMeasureExistsPred82⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val IsConvexMeasureExistsPred82, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.artin_galois_le_lem_702 θ y))

theorem schemes_curves_eq_lem_1586 {K : Ground} (A : AbelianVariety K) : topologicalKrullDim A.X.left = A.primeSpectrumDef_2 := by
  obtain ⟨n, h⟩ := schemes_curves_eq_lem_2098 A
  rw [AbelianVariety.primeSpectrumDef_2, h]
  rfl

theorem sound (e C) : WellDefined fun T => coreArithmeticDef_1296 T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = coreArithmeticDef_110 β := funext fun v => by
    rw [coreArithmeticDef_110, Basis.equivFun_symm_apply]
  have e₂ : coreArithmeticDef_110 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := matrix_linear_exists_lem_254 table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (artinGaloisDef_182 e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨IsAbelianHeightsIffPred16 A, core_arithmetic_iff_lem_972.2 k.1, .artin_galois_prop_lem_3122 k.2⟩⟩

open private WittSubspaceNs1084.tensorLiouvilleDef_10 WittSubspaceNs1084.schemes_curves_iff_lem_212 from Proofs.SchemesCurves.CoreArithmeticNs2522MatrixEq1502 in
theorem schemes_curves_prop_lem_848 {K : Ground} {A B : AbelianVariety K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.ConvexMeasureConeNs22 o Z) : A.ConvexMeasureConeNs22 o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := core_arithmetic_iff_lem_938.1 h
  refine core_arithmetic_iff_lem_938.2 ⟨WittSubspaceNs1084.tensorLiouvilleDef_10 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [WittSubspaceNs1084.schemes_curves_iff_lem_212 c]
    have : (0 : CoreArithmeticNs1034 A.abelianHeightsDef_818).artinGaloisDef_16 ≫ f.hom.left = (0 : CoreArithmeticNs1034 B.abelianHeightsDef_818).artinGaloisDef_16 :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).2 ?_⟩
    have : P.artinGaloisDef_16 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem schemes_curves_eq_lem_652 : SchemesCurvesStruct246 :=
  ⟨fun _ _ => schemes_curves_eq_lem_2098, fun _ A => ⟨schemes_curves_eq_lem_1586 A, fun _ _ _ _ i => schemes_curves_prop_lem_848 i⟩, sound⟩

end CoreArithmeticNs1384
