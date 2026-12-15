import Mathlib
import Proofs.MatrixLinear.UIdealIdeal
import Proofs.PolynomialRings.MatrixLinearNs2372PolynomialRingsMemPart3
import Proofs.CoreArithmetic.FCoreArithmeticMemPart2
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.PolynomialRingsNs642

variable {g : ℕ}

private theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by
  simpa [combinatoricsGraphDef_32] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem polynomial_rings_mem_lem_82 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [(hL2 g).1, show combinatoricsGraphDef_32 ((1 : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 by simp [combinatoricsGraphDef_32]]
  exact ((hL2 g).2.2.1 τ).1

private theorem polynomial_rings_mem_lem_578 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).1

private theorem polynomial_rings_eq_lem_878 (hL2 : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, matrix_eq_lem_772]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ (mvpoly_poly_submodule_exists_lem_6 δ).1

private theorem polynomial_rings_eq_lem_4328 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (-γ.1) τ = arithmeticAction γ.1 τ := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, h1, hα⟩ := hL2 g
  have hm : (-1 : AbelianHeightsNs14 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : combinatoricsGraphDef_32 (-γ.1) = -1 * combinatoricsGraphDef_32 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem polynomial_rings_eq_lem_7456 (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hl : ConvexMeasureCellNs8 g M 𝒯)
    {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : artin_galois_exists_of_submodule_lem g M ≤ Γ) {D : Set (ArtinGaloisNs1088 g)} (hD : D ⊆ absDef_314 g) :
    abelian_heights_le_lem_94 Γ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) D) = abelian_heights_le_lem_94 Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (polynomial_rings_eq_lem_878 hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (polynomial_rings_mem_lem_82 hL2 τ).symm⟩, rfl⟩

private theorem abs_exists_lem_272 (hL2 : ArtinGaloisNs94) {M : ℕ} (hst : (artin_galois_exists_of_submodule_lem g M).FiniteIndex)
    (hinv : ∀ W, Closed2 (artinGaloisDef_872 M) W → abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) W = W) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g))
    {W : Set (ArtinGaloisNs1088 g)} (hW : Closed2 (artinGaloisDef_872 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticAction γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ absDef_314 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, (fun τ => arithmeticAction s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, (fun τ => arithmeticAction s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticAction (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticAction s.1 (arithmeticAction (s⁻¹).1 τ) = τ
    rw [← polynomial_rings_eq_lem_878 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, polynomial_rings_mem_lem_82 hL2]
  have := hst
  refine (Set.finite_range fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => (fun τ => arithmeticAction q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ
  refine ⟨(γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => polynomial_rings_eq_lem_878 hL2 γ s (hWs hτ)

private theorem polynomial_rings_iff_lem_408 (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : artin_galois_exists_of_submodule_lem g M ≤ Γ) (S' : Set (ArtinGaloisNs1088 g)) :
    WittSubspaceNs904 Γ S' ↔ ∃ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ S' = F.IsAbsExistsPred10 (fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, IsAbsExistsPred6 𝔥 ⊆ absDef_314 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩
    exact ⟨abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥), ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩, (polynomial_rings_eq_lem_7456 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩, rfl⟩
    exact ⟨𝔥, coeff_ne_zero_of_val_lem, polynomial_rings_eq_lem_7456 hL2 hl hΓ (hdom 𝔥)⟩

open CoreArithmeticNs1418 CoreArithmeticNs1418.U in
theorem core_arithmetic_exists_lem_1226 (x : CoreArithmeticNs1418.SchemesCurvesNs450) (val_mem_lem_44 : PolynomialRingsNs1328) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (schemes_curves_mem_lem_344 : IsAbsEqZeroPred34) (nm : IsMatrixLinearIffPred134) (int : CoreArithmeticNs1416) {M M' : ℕ} (l : ConvexMeasureSitesNs g M)
    (l' : ConvexMeasureSitesNs g M') (d : M ∣ M') {W V' : Set (ArtinGaloisNs1088 g)} (hW : Sub M W) (hV : Closed2 (artinGaloisDef_872 M') V' ∨ V' = W)
    (h : W ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) W' = W ∧ matrixLinearDef_510 M' W' = matrixLinearDef_510 M W ∧
      polynomial_rings_prop_lem_664 M' W' = polynomial_rings_prop_lem_664 M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.val_fld_3636 g M _ l.1
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := x.val_fld_3636 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : artin_galois_exists_of_submodule_lem g M' ≤ artin_galois_exists_of_submodule_lem g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((mvpoly_poly_eq_lem_1986 γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_iff_lem_494 x.val_fld_4024 x.val_fld_3636 x.val_fld_1230 val_mem_lem_44 mvpolyPolyDef_720 schemes_curves_mem_lem_344 nm g
  have m := x.val_fld_3482 g M' _ l'.1
  exact F.core_arithmetic_prop_of_abs_lem_48 (a := fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) x.val_fld_2810 (x.val_fld_4112 _ _ _ _ _ m).1
    (fun τ hτ => ⟨polynomial_rings_mem_lem_82 x.val_fld_4024 τ, fun γ _ => ⟨polynomial_rings_mem_lem_578 x.val_fld_4024 γ hτ, fun δ _ => polynomial_rings_eq_lem_878 x.val_fld_4024 δ γ hτ⟩⟩)
    (fun W hW => ⟨abs_exists_lem_272 x.val_fld_4024 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 _ hW, fun γ _ => polynomial_rings_eq_lem_3516 γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.val_fld_5342 g M' _ l'.1).2.1 S hS γ) (polynomial_rings_iff_lem_408 x.val_fld_4024 l'.1 le)
    (x.val_fld_6206 _ _ _ _ _ _ _ _ _ m (x.val_fld_952 g M' _ l'.1 l'.2)).1 hW hV h

open CoreArithmeticNs1418 CoreArithmeticNs1418.U in
theorem _root_.CoreArithmeticNs1418.U.CoreArithmeticNs2850.convexMeasureDef_16 (x : CoreArithmeticNs1418.SchemesCurvesNs450) (val_mem_lem_44 : PolynomialRingsNs1328) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (schemes_curves_mem_lem_344 : IsAbsEqZeroPred34) (nm : IsMatrixLinearIffPred134) : IsMatrixLinearEqPred1588 :=
  fun int g M _ V l l' d hV => (core_arithmetic_exists_lem_1226 x val_mem_lem_44 mvpolyPolyDef_720 schemes_curves_mem_lem_344 nm int l l' d hV (.inr rfl)
    ((x.val_fld_3636 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end MatrixLinearNs2372.PolynomialRingsNs642
