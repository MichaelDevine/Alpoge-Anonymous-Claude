import Proofs.MvPolynomial.MvpolyAlgHomPrime7
import Proofs.WittVector.WittMvpolyPoly56

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs827
open AuxNs140

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)

theorem aux_lem_30006 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : AuxNs6637.auxDef_4822 𝓜 c T Θ v) :
    AuxNs6637.auxDef_4822 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, aux_sym_416
      (fun g => f (c g)) (fun i => f (T i)) P = f (aux_sym_416 c T P) := fun P => by
    rw [aux_sym_416, aux_sym_416, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, mvpolyPolyEvalDef_8
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (mvpolyPolyEvalDef_8 c T Θ a) :=
      fun a => by
    rw [mvpolyPolyEvalDef_8, mvpolyPolyEvalDef_8, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem of_mvpoly_ideal_lem_42 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : mvpolyIdealAevalDef_2 I c) : mvpolyIdealAevalDef_2 I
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
theorem mvpoly_alg_hom_eq_lem_47 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3790 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aux_sym_3790 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, AuxNs5079.coeff_lem_88 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ring_hom_eq_lem_88 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : aux_sym_3628 p ι S)
    (Q : AuxStruct4 K dep) : ev K dep (aux_sym_3628.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (aux_eq_lem_16167 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealDef_51 : Ideal (AuxStruct4 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ aux_sym_377 p 1 J})

abbrev auxDef_5165 : Type := AuxStruct4 S (fun _ : Fin s => n) ⧸ idealDef_51 p S s n t

def idealDef_65 : aux_sym_3628 p (Fin s) (auxDef_5165 p S s n t) := aux_sym_3628.map (Ideal.Quotient.mk _) (aux_sym_3790 p _ S)

def wittRingHomAlgHomDef_3 : WittVector p S →+* WittVector p (auxDef_5165 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mvpoly_ideal_lem_23 {K : Type} [CommRing K] [Algebra K S] (Q : AuxStruct4 K fun _ : Fin s => n) :
    ev K _ (idealDef_65 p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← mvpoly_alg_hom_eq_lem_47 p]
  exact (aux_eq_lem_16167 (Ideal.Quotient.mkₐ K (idealDef_51 p S s n t)) (aux_sym_3790 p _ S) Q).symm

omit [Fact p.Prime] in
theorem ideal_alg_hom_lem (x : S) : Ideal.Quotient.mk (idealDef_51 p S s n t) (C x) =
    algebraMap S (auxDef_5165 p S s n t) x := rfl

theorem coeff_eq_of_ideal_lem_2 {P P' : AuxStruct4 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealDef_51 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : aux_sym_87 fun _ : Fin s => n}
    (aux_sym_5952 : aux_sym_377 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealDef_51, mem_ideal_span_monomial_image] at h
  by_contra aux_sym_8036
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 aux_sym_8036)
  have : aux_sym_377 p 1 J' ≤ aux_sym_377 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, aux_lem_25787]
    exact le_add_of_nonneg_right (aux_le_lem_931 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ aux_sym_377 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : aux_sym_5681.AuxNs2085 Φ B s)

def wittCoeffEvalDef {A : Type} [CommRing A] [Algebra K A]
    (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : aux_sym_3628 p Φ A) (ε : aux_sym_3628 p (Fin s) A) : aux_sym_3628 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : aux_sym_384 (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end AuxNs827

end aux_sym_4781.aux_sym_9190.AuxNs272
