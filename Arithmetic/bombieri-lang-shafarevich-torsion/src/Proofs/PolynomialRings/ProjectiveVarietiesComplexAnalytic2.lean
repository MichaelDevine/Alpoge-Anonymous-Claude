import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties
namespace PolynomialRingsNs1294
variable {σ : WittSubspaceNs8} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : ConvexMeasureNs1584 σ A)

theorem complexAnalyticDef_2 (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.complexAnalyticDef_134 j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem IsConvexMeasureExistsPred2 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.complexAnalyticDef_134 j).IsConvexMeasureExistsPred2 φ β x i = P.IsConvexMeasureExistsPred2 (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem sum_eq_lem_32 (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.complexAnalyticDef_134 j).sum_eq_lem_32 φ β x w = P.sum_eq_lem_32 (φ.comp j) β x w := by
  simp only [ConvexMeasureNs1584.sum_eq_lem_32, ConvexMeasureNs1584.complexAnalyticDef_134, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : CoreArithmeticNs14) {N : ℕ} {J : Type} [Fintype J] (G : J → CombinatoricsGraphNs8 N A) (x : Fin N → K) :
    (ArtinGaloisNs2186 (gen (complexAnalyticDef_134 j G)) φ x ↔ ArtinGaloisNs2186 (gen G) (φ.comp j) x) ∧
      (ArtinGaloisNs2186 (gen G) (φ.comp j) x → tangent_2 (gen (complexAnalyticDef_134 j G)) φ x = tangent_2 (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end PolynomialRingsNs1294
open PolynomialRingsNs1294

theorem polynomial_rings_eq_lem_7302 : CoreArithmeticNs14 → IsMatrixLinearEqPred262 := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → CombinatoricsGraphNs8 σ.N' A), complexAnalyticDef_134 (φ : A' →+* ℂ) (complexAnalyticDef_134 j H) = complexAnalyticDef_134 (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.complexAnalyticDef_134 j).complexAnalyticDef_134 (φ : A' →+* ℂ) = P.complexAnalyticDef_134 (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [ConvexMeasureNs1584.complexAnalyticDef_134, map_map]
  have matrix_linear_eq_lem_9940 : ∀ a, (fun i => coeff_abs_eq_lem_2 (δ' a) (complexAnalyticDef_134 j G' i)) = complexAnalyticDef_134 j fun i => coeff_abs_eq_lem_2 (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, complexAnalyticDef_134, complexAnalyticDef_134, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have matrix_linear_eq_lem_662 : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), polynomial_rings_eq_lem_5570 ϑ δ' (complexAnalyticDef_134 j G') (P.complexAnalyticDef_134 j) φ v = polynomial_rings_eq_lem_5570 ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [polynomial_rings_eq_lem_5570, derivDef_6, e1, e2, matrix_linear_eq_lem_9940]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, matrix_linear_eq_lem_662,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [complexAnalyticDef_2, IsConvexMeasureExistsPred2, sum_eq_lem_32, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.matrix_linear_nonempty_lem_12 K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [sum_eq_lem_32]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_662, e1, e2]
    exact this

end ProjectiveVarieties
