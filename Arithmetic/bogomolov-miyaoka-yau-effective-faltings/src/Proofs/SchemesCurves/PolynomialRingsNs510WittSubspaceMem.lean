import Proofs.CoreArithmetic.PolynomialRingsNs510CoreArithmeticNs2238

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.PolynomialRingsNs510
open ArtinGaloisNs1868.V SmoothCurve CategoryTheory AlgebraicGeometry KaehlerDifferential AbelianHeightsStateNs

section
variable {F : Type} [Field F] {M : SchemesCurvesPointsNs F} {U : M.X.Opens} {A : Subring F}

theorem witt_subspace_mem_lem_586 (h : M.IsChart U A) (a : Γ(M.X, U)) : M.ι (M.X.presheaf.germ U _ h.2.1 a) ∈ A :=
  h.2.2.1.subset ⟨_, ⟨h.2.1, a, rfl⟩, rfl⟩

theorem schemes_curves_eq_lem_950 (h : M.IsChart U A) :
    ∃ e : Γ(M.X, U) ≃+* A, ∀ a, (e a : F) = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A (witt_subspace_mem_lem_586 h))
    ⟨fun a b e => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · exact germ_injective_of_isIntegral M.X _ h.2.1 (M.ι.injective (congrArg Subtype.val e))
  · have : x.1 ∈ M.ι '' submoduleDef_2 U := h.2.2.1 ▸ x.2
    obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := this
    exact ⟨a, Subtype.ext e⟩

theorem mvpoly_poly_weighted_homog_iff_lem {y : M.X} {f : M.X.functionField} : M.ι f ∈ M.CoreArithmeticNs16 y ↔ f ∈ localRing y :=
  ⟨fun ⟨_, h, e⟩ => M.ι.injective e ▸ h, fun h => ⟨f, h, rfl⟩⟩

theorem mvpoly_poly_tot_deg_iff_lem_10 {y : M.X} {f : M.X.functionField} : IsMatrixLinearNeZeroPred60 (M.CoreArithmeticNs16 y) (M.ι f) ↔ IsUnitAt y f := by
  rw [IsMatrixLinearNeZeroPred60, IsUnitAt, ← map_inv₀, mvpoly_poly_weighted_homog_iff_lem, mvpoly_poly_weighted_homog_iff_lem, map_ne_zero]

theorem schemes_curves_eq_lem_1888 (h : M.IsChart U A) {y : M.X} (hy : y ∈ U) : CoreArithmeticNs2238 A (M.CoreArithmeticNs16 y) := by
  refine ⟨(h.2.2.2 y).1 hy, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  let _ := M.X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := h.1.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj (h.1.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  have u : IsUnit (M.X.presheaf.germ U y hy s.1) := IsLocalization.map_units (M.X.presheaf.stalk y) s
  change a * M.X.presheaf.germ U y hy s.1 = M.X.presheaf.germ U y hy b at e
  refine ⟨_, witt_subspace_mem_lem_586 h s.1, ?_, ?_⟩
  · rwa [mvpoly_poly_tot_deg_iff_lem_10, ← SchemesCurvesNs606.schemes_curves_eq_lem_2740 hy, SchemesCurvesNs606.schemes_curves_iff_lem_58]
  · rw [← map_mul, ← SchemesCurvesNs606.schemes_curves_eq_lem_2740 hy, ← map_mul, mul_comm, e, SchemesCurvesNs606.schemes_curves_eq_lem_2740 hy h.2.1]
    exact witt_subspace_mem_lem_586 h b

theorem schemes_curves_eq_of_scheme_lem_894 (X : Scheme.{0}) [IsIntegral X] (a : X.functionField) :
    @algebraMap _ _ _ _ (stalkFunctionFieldAlgebra X (genericPoint X)) a = a := by
  obtain ⟨U, h, a, rfl⟩ := X.presheaf.exists_germ_eq a
  exact SchemesCurvesNs606.schemes_curves_eq_lem_2740 h h a

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L} {k : ℕ}
  {A : MatrixLinearNs52 Q d k} (S : Space2 A)

theorem ArtinGaloisStruct12 (a : S.T.X.presheaf.stalk (S.π (genericPoint S.X.X))) :
    S.X.ι (algebraMap (Base S.π) S.X.X.functionField a) = algebraMap K L (S.T.ι (algebraMap _ _ a)) := by
  rw [← S.compat, schemes_curves_eq_of_scheme_lem_894]
  rfl

theorem convex_measure_prop_lem_20 : ∃ l : Ω[S.X.X.functionField⁄Base S.π] → L, (∀ f ω, l (f • ω) = S.X.ι f * l ω) ∧
    ∀ f, l (D _ _ f) = d (S.X.ι f) := by
  let _ : Algebra S.X.X.functionField L := S.X.ι.toAlgebra
  let _ : Algebra (Base S.π) L := (S.X.ι.comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (Base S.π) S.X.X.functionField L := .of_algebraMap_eq fun _ => rfl
  let l : S.X.X.functionField →ₗ[Base S.π] L :=
    { toFun f := d (S.X.ι f)
      map_add' a b := by simp
      map_smul' a b := by
        change _ = S.X.ι (algebraMap _ _ a) * _
        rw [Algebra.smul_def, map_mul, d.leibniz, (congrArg d (ArtinGaloisStruct12 S a)).trans (d.map_algebraMap _), smul_zero,
          add_zero, smul_eq_mul] }
  let δ := Derivation.mk' l fun a b => by
    change d (S.X.ι (a * b)) = S.X.ι a * d (S.X.ι b) + S.X.ι b * d (S.X.ι a)
    rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul]
  exact ⟨δ.liftKaehlerDifferential, fun f ω => map_smul _ f ω, δ.liftKaehlerDifferential_comp_D⟩

theorem schemes_curves_exists_lem_112 {R : Subring K} {s : Set L} {V : S.T.X.Opens} {O : S.X.X.Opens} (hV : S.T.IsChart V R)
    (hO : S.X.IsChart O (gen R s)) (le : O ≤ S.π ⁻¹ᵁ V) {δ : Derivation R (gen R s) (gen R s)} (h₁ : IsDualising δ)
    (h₂ : IsNodal δ) (x : gen R s) (ne : (δ x).1 ≠ 0) (f : S.X.X.functionField) (ne' : d (S.X.ι f) ≠ 0) :
    ∃ e, IsNodalChart S.π O (e • D _ _ f) ∧ d (S.X.ι f) * S.X.ι e = d x / δ x := by
  obtain ⟨e, he⟩ := schemes_curves_eq_lem_950 hV
  obtain ⟨g, hg⟩ := schemes_curves_eq_lem_950 hO
  obtain ⟨l, l₁, l₂⟩ := convex_measure_prop_lem_20 S
  let _ := (S.π.appLE V O le).hom.toAlgebra
  let ρ : Γ(S.X.X, O) →+* S.X.X.functionField := (S.X.X.presheaf.germ O _ hO.2.1).hom
  have hg' : ∀ a, (g a : L) = S.X.ι (ρ a) := hg
  have const : ∀ a : Γ(S.T.X, V), ρ (algebraMap _ _ a) =
      algebraMap (Base S.π) S.X.X.functionField (S.T.X.presheaf.germ V _ (le hO.2.1) a) := fun a =>
    (S.X.X.presheaf.germ_res_apply (homOfLE le) _ hO.2.1 (S.π.app V a)).trans
      (S.π.germ_stalkMap_apply V _ (le hO.2.1) a).symm
  obtain ⟨δ', d₁, d₂, d₃⟩ := convex_measure_le_lem_14 e.symm g.symm (fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [RingEquiv.symm_apply_eq, e.symm_apply_apply, Subtype.ext_iff, hg', const, core_arithmetic_eq_lem_18912, he]
    exact ((ArtinGaloisStruct12 S _).trans (congrArg (fun z => algebraMap K L (S.T.ι z))
      (SchemesCurvesNs606.schemes_curves_eq_lem_2740 (U := V) (z := S.π (genericPoint _)) (le hO.2.1) hV.2.1 a))).symm) h₁ h₂
  obtain ⟨x, rfl⟩ := g.surjective x
  have ex : (δ (g x)).1 = S.X.ι (ρ (δ' x)) := by rw [← hg', ← g.symm_apply_apply x, d₃]; simp
  rw [ex, map_ne_zero] at ne
  have cr : ∀ a, D (Base S.π) _ (ρ a) = (ρ (δ' a) / ρ (δ' x)) • D (Base S.π) _ (ρ x) := fun a => by
    rw [div_eq_inv_mul, mul_smul, ← polynomial_rings_eq_lem_1872 d₁ (D (Base S.π) _) ρ
      (fun a => (congrArg _ (const a)).trans (Derivation.map_algebraMap _ _)), inv_smul_smul₀ ne]
  obtain ⟨κ, hκ⟩ : ∃ κ : S.X.X.functionField, D (Base S.π) _ f = κ • D (Base S.π) _ (ρ x) := by
    obtain ⟨t, t₁, t₂, t₃⟩ := (schemes_curves_eq_lem_1888 hO hO.2.1).2 (S.X.ι f) (mvpoly_poly_weighted_homog_iff_lem.2 ⟨f, schemes_curves_eq_of_scheme_lem_894 _ f⟩)
    obtain ⟨a, matrix_linear_eq_lem_13958⟩ := g.surjective ⟨_, t₁⟩
    obtain ⟨b, artin_galois_le_lem_2990⟩ := g.surjective ⟨_, t₃⟩
    obtain rfl : S.X.ι (ρ a) = t := (hg' a).symm.trans (congrArg Subtype.val matrix_linear_eq_lem_13958)
    have eb' : ρ b = ρ a * f :=
      S.X.ι.injective (((hg' b).symm.trans (congrArg Subtype.val artin_galois_le_lem_2990)).trans (map_mul ..).symm)
    have := cr b
    rw [eb', Derivation.leibniz, cr a, ← eq_sub_iff_add_eq, ← eq_inv_smul_iff₀ ((map_ne_zero _).1 t₂.1), smul_smul,
      ← sub_smul, smul_smul] at this
    exact ⟨_, this⟩
  have el := congrArg l hκ
  rw [l₁, l₂, l₂] at el
  have h_ne_zero_hyp_520 : κ ≠ 0 := fun z => ne' (by rw [el, z, map_zero, zero_mul])
  refine ⟨(ρ (δ' x) * κ)⁻¹, ⟨V, le, hO.2.1, hO.1, hV.1, δ', d₁, d₂, fun a => ?_⟩, ?_⟩
  · refine (cr a).trans ?_
    change _ = ρ (δ' a) • _
    rw [hκ, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [el, ex, hg', map_inv₀, map_mul]
    have := (map_ne_zero S.X.ι).2 h_ne_zero_hyp_520
    field_simp

end Arithmetic2.CoreArithmeticNs50.PolynomialRingsNs510
