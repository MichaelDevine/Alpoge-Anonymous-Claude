module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.PolynomialRingsNs1182ArtinGalois1308

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs266
open MvPolynomial

variable (S : MatrixLinearNs708) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def PolynomialRingsNs694 (Y : S.G.CoreArithmeticNs62 K) (D : Derivation S.E K₀ K₀) (δ : S.G.CoreArithmeticNs62 K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.artinGaloisDef_1510 D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.artinGaloisDef_1510 D δ a = 0


theorem polynomial_rings_iff_lem_310 {Y : S.G.CoreArithmeticNs62 K} {δ : S.G.CoreArithmeticNs62 K₀} : S.CoreArithmeticNs3258 Y δ ↔ ∀ D, PolynomialRingsNs694 S Y D δ :=
  ⟨fun h D lam val_fld_4140 => h lam val_fld_4140 D, fun h lam val_fld_4140 D => h D lam val_fld_4140⟩

theorem artin_galois_eq_lem_9202 (D : Derivation S.E K₀ K₀) (A B : S.G.CoreArithmeticNs62 K₀) :
    S.artinGaloisDef_1510 D (A + B) = S.artinGaloisDef_1510 D A + S.artinGaloisDef_1510 D B := by
  funext a
  simp only [MatrixLinearNs708.artinGaloisDef_1510, map_add, Pi.add_apply]

theorem polynomial_rings_eq_lem_362 (D : Derivation S.E K₀ K₀) (A : S.G.CoreArithmeticNs62 K₀) : S.artinGaloisDef_1510 D (-A) = -S.artinGaloisDef_1510 D A := by
  funext a
  simp only [MatrixLinearNs708.artinGaloisDef_1510, map_neg, Pi.neg_apply]

namespace PolynomialRingsNs694
variable {S} {Y : S.G.CoreArithmeticNs62 K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.CoreArithmeticNs62 K₀} (hA : PolynomialRingsNs694 S Y D A) (hB : PolynomialRingsNs694 S Y D B) : PolynomialRingsNs694 S Y D (A + B) := by
  intro lam val_fld_4140
  rw [artin_galois_eq_lem_9202]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam val_fld_4140, hB lam val_fld_4140, add_zero]

theorem mvpoly_poly_eq_lem_14 {A : S.G.CoreArithmeticNs62 K₀} (hA : PolynomialRingsNs694 S Y D A) : PolynomialRingsNs694 S Y D (-A) := by
  intro lam val_fld_4140
  rw [polynomial_rings_eq_lem_362]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam val_fld_4140, neg_zero]

theorem core_arithmetic_prop_lem_12 {A B : S.G.CoreArithmeticNs62 K₀} (hA : PolynomialRingsNs694 S Y D A) (hB : PolynomialRingsNs694 S Y D B) : PolynomialRingsNs694 S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.mvpoly_poly_eq_lem_14

theorem const (c : S.G.CoreArithmeticNs62 S.E) : PolynomialRingsNs694 S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.submodule_iff_lem_166]

end PolynomialRingsNs694

theorem polynomial_rings_prop_lem_268 {Y : S.G.CoreArithmeticNs62 K} {δ : S.G.CoreArithmeticNs62 K₀} (h : S.CoreArithmeticNs3258 Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.CoreArithmeticNs3258 Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [polynomial_rings_iff_lem_310] at h ⊢
  intro D lam val_fld_4140
  have core_arithmetic_eq_lem_15176 : ∀ a, S.artinGaloisDef_1510 D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.artinGaloisDef_1510 (PolynomialRingsNs1182.artinGaloisDef_1308 f D) δ a) := fun a => by
    simp only [MatrixLinearNs708.artinGaloisDef_1510]
    refine S.G.abelian_heights_eq_lem_336 S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [PolynomialRingsNs1182.artin_galois_eq_lem_7388]
  have h0 := h (PolynomialRingsNs1182.artinGaloisDef_1308 f D) lam val_fld_4140
  calc ∑ a, lam a • S.artinGaloisDef_1510 D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.artinGaloisDef_1510 (PolynomialRingsNs1182.artinGaloisDef_1308 f D) δ a) := by
        simp only [core_arithmetic_eq_lem_15176, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem combinatorics_graph_eq_lem_32 (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.CoreArithmeticNs62 S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [MatrixLinearNs708.const]
  rw [PolynomialRingsNs1216.PolynomialRingsNs1508.matrix_eq_lem_46]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem polynomial_rings_eq_lem_5828 (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.CoreArithmeticNs62 K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [PolynomialRingsNs1216.PolynomialRingsNs1508.matrix_eq_lem_46]
  rfl

theorem artin_galois_eq_lem_98 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.CoreArithmeticNs62 K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [PolynomialRingsNs1216.PolynomialRingsNs1508.matrix_eq_lem_46]
  exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)) (by simpa using PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)

theorem matrix_linear_eq_of_mvpoly_poly_lem_572 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.CoreArithmeticNs62 K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using artin_galois_eq_lem_98 S f.symm P

end Corollaries.LogCotangent.ArtinGaloisNs266
