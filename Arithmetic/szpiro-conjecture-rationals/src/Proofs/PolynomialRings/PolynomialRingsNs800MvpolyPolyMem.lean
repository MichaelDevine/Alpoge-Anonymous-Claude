module
public import Proofs.ArtinGalois.ArtinGaloisNs2960CoreArithmeticNs1480

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs800
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem mvpoly_poly_mem_lem_302 (h : CoreArithmeticNs1480 Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem mvpoly_poly_mem_lem_140 {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
    (aeval x P, aeval y P) ∈ Γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem Γ a
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Γ.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact Γ.mul_mem hP (h i)

theorem artin_galois_eq_zero_lem_584 {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), CoreArithmeticNs1480 Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem mvpoly_poly_abs_eq_lem_66 (T : ι → S) :
    (mvpolyPolyDef_454 Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [mvpolyPolyDef_454]

theorem mvpoly_poly_eq_lem_834 (T : ι → S) (P : MvPolynomial ι ℤ) : mvpolyPolyDef_454 Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (mvpoly_poly_abs_eq_lem_66 T) P

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1222 (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    zmodDef_250 Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [zmodDef_250, Polynomial.eval₂_map, mvpoly_poly_abs_eq_lem_66]
end

theorem polynomial_rings_mem_lem_552 {X b s : ℕ} {Φ : Type} {Θ : artinGaloisDef_1112 s} {f : Φ → artinGaloisDef_1560 Θ}
    (R : PolyStruct X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (mvpolyPolyDef_380 s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (artinGaloisDef_1560 Θ × S), CoreArithmeticNs1480 Γ ∧ (∀ i, (mvpolyPolyDef_882 _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, core_arithmetic_eq_lem_15176⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @artin_galois_eq_zero_lem_584 _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ core_arithmetic_eq_lem_15176 φ ▸ hΓ _⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs800
