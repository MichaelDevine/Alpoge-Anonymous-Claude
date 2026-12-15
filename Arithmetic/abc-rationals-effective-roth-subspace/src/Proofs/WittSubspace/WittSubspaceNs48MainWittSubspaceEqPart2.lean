import Proofs.PolynomialRings.WittSubspaceNs48WeightPrime202
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspacePred14

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceMainNs2
open WittSubspaceTowerNs

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)

theorem witt_subspace_eq_lem_3208 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c T Θ v) :
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, mvpolyPolyDef_56
      (fun g => f (c g)) (fun i => f (T i)) P = f (mvpolyPolyDef_56 c T P) := fun P => by
    rw [mvpolyPolyDef_56, mvpolyPolyDef_56, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, mvpolyPolyDef_1012
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (mvpolyPolyDef_1012 c T Θ a) :=
      fun a => by
    rw [mvpolyPolyDef_1012, mvpolyPolyDef_1012, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_422 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : IsMvpolyPolyPropPred66 I c) : IsMvpolyPolyPropPred66 I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_lem_1914 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (threeSiteGhzOrWittVar p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem mvpoly_poly_eq_lem_2270 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : ArtinGaloisNs1088 p ι S)
    (Q : CoreArithmeticNs16 K dep) : ev K dep (ArtinGaloisNs1088.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (witt_eq_lem_238 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def IsIdealAbsLePred : Ideal (CoreArithmeticNs16 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ deg_ne_lem p 1 J})

abbrev WittSubspaceStruct114 : Type := CoreArithmeticNs16 S (fun _ : Fin s => n) ⧸ IsIdealAbsLePred p S s n t

def wittIdealDef : ArtinGaloisNs1088 p (Fin s) (WittSubspaceStruct114 p S s n t) := ArtinGaloisNs1088.map (Ideal.Quotient.mk _) (threeSiteGhzOrWittVar p _ S)

def wittMvpolyPolyDef_54 : WittVector p S →+* WittVector p (WittSubspaceStruct114 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mvpoly_poly_ideal_eq_lem_140 {K : Type} [CommRing K] [Algebra K S] (Q : CoreArithmeticNs16 K fun _ : Fin s => n) :
    ev K _ (wittIdealDef p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← mvpoly_poly_eq_lem_1914 p]
  exact (witt_eq_lem_238 (Ideal.Quotient.mkₐ K (IsIdealAbsLePred p S s n t)) (threeSiteGhzOrWittVar p _ S) Q).symm

omit [Fact p.Prime] in
theorem ideal_coeff_le_lem (x : S) : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) (C x) =
    algebraMap S (WittSubspaceStruct114 p S s n t) x := rfl

theorem coeff_eq_of_ideal_lem_2 {P P' : CoreArithmeticNs16 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) P = Ideal.Quotient.mk _ P')
    {J : CombinatoricsGraphNs4 fun _ : Fin s => n}
    (matrix_eq_zero_lem_168 : deg_ne_lem p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, IsIdealAbsLePred, mem_ideal_span_monomial_image] at h
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  have : deg_ne_lem p 1 J' ≤ deg_ne_lem p 1 J := by
    rw [← add_tsub_cancel_of_le hle, witt_subspace_le_lem_1044]
    exact le_add_of_nonneg_right (witt_subspace_le_lem_98 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ deg_ne_lem p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : WittSubspaceNs612.WittSubspaceNs338 Φ B s)

def wittSubspaceDef_896 {A : Type} [CommRing A] [Algebra K A]
    (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : ArtinGaloisNs1088 p Φ A) (ε : ArtinGaloisNs1088 p (Fin s) A) : ArtinGaloisNs1088 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : ConvexMeasureNs106 (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end WittSubspaceMainNs2

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs48
