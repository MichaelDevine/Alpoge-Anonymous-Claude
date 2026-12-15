module
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurves540

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry TensorProduct

private lemma schemes_curves_le_lem_264 {F K B : Type} [Field F] [Field K] [Algebra F K] [CommRing B]
    [IsDomain B] [Algebra F B] [IsDomain (K ⊗[F] B)] :
    Algebra.trdeg K (K ⊗[F] B) ≤ Algebra.trdeg F B := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F B
  have halg := hx.isAlgebraic
  let f : B →ₐ[F] K ⊗[F] B := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective F K)
  let S := Algebra.adjoin K (Set.range fun i => (1 : K) ⊗ₜ[F] x i)
  have hle : (Algebra.adjoin F (Set.range x)).map f ≤ S.restrictScalars F := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    simp only [f, Algebra.TensorProduct.includeRight_apply]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hmem : ∀ c : Algebra.adjoin F (Set.range x), f (c : B) ∈ S := fun c =>
    hle (Subalgebra.mem_map.mpr ⟨(c : B), c.2, rfl⟩)
  let φ : Algebra.adjoin F (Set.range x) →+* S :=
    { toFun := fun c => ⟨f (c : B), hmem c⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f (a : B) (b : B))
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f (a : B) (b : B)) }
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have key : ∀ b : B, IsAlgebraic S ((1 : K) ⊗ₜ[F] b) := by
    intro b
    obtain ⟨p, hp, hpb⟩ := halg.isAlgebraic b
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
    have : Polynomial.aeval ((1 : K) ⊗ₜ[F] b) (p.map φ) = f (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def,
        ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      rfl
    rw [this, hpb, map_zero]
  have core_arithmetic_eq_lem_7230 : Algebra.IsAlgebraic S (K ⊗[F] B) := by
    constructor
    intro p
    induction p using TensorProduct.inductionOn with
    | tmul c b =>
      have : c ⊗ₜ[F] b = algebraMap S (K ⊗[F] B) (algebraMap K S c) * ((1 : K) ⊗ₜ[F] b) := by
        rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp
      rw [this]
      exact (isAlgebraic_algebraMap _).mul (key b)
    | add p q hp hq => exact hp.add hq
  calc Algebra.trdeg K (K ⊗[F] B) ≤ Cardinal.mk (Set.range fun i => (1 : K) ⊗ₜ[F] x i) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K _
    _ ≤ Cardinal.mk ι := Cardinal.mk_range_le
    _ = Algebra.trdeg F B := hx.cardinalMk_eq_trdeg

private def schemesCurvesDef_366 {F : Type} [Field F] (A : AbelianVariety F) (W : A.toOver.left.Opens)
    [Nonempty W] :
    letI := A.schemesCurvesDef_540 W
    Γ(A.toOver.left, W) →ₐ[F] A.SchemesCurvesStruct8 :=
  letI := A.schemesCurvesDef_540 W
  { (A.toOver.left.germToFunctionField W).hom with
    commutes' := fun a => by
      change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
        A.toOver.left.presheaf.map (homOfLE le_top).op ≫
          A.toOver.left.germToFunctionField W).hom a = _
      rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
      rfl }

theorem schemes_curves_eq_lem_2792 : IsSchemesCurvesEqPred44 := by
  intro h_step_hyp_34306 hdim F _ A σ W hW h_analytic_hyp_30
  let := σ.toAlgebra
  let := A.schemesCurvesDef_540 W
  have := h_step_hyp_34306 F A σ W hW h_analytic_hyp_30
  have hinj : Function.Injective (schemesCurvesDef_366 A W) :=
    A.toOver.left.germToFunctionField_injective W
  have : IsDomain Γ(A.toOver.left, W) := hinj.isDomain (schemesCurvesDef_366 A W).toRingHom
  calc Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ Algebra.trdeg F Γ(A.toOver.left, W) :=
        schemes_curves_le_lem_264
    _ ≤ Algebra.trdeg F A.SchemesCurvesStruct8 := trdeg_le_of_injective _ hinj
    _ ≤ A.dim := hdim F A

end Arithmetic2.AbelianHeights
