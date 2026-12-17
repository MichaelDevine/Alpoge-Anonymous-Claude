module
public import Proofs.Galois.GaloisIntermediateFieldNumberField35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyPolyNs34
open aux_sym_5167.aux_sym_10678.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem aux_eq_lem_15305 (h : AuxNs2569 Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem aeval_mem_of_mvpoly_lem_29 {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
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

theorem aux_lem_20159 {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), AuxNs2569 Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem aux_eq_lem_14593 (T : ι → S) :
    (aux_sym_3563 Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [aux_sym_3563]

theorem aeval_eq_of_mvpoly_lem_69 (T : ι → S) (P : MvPolynomial ι ℤ) : aux_sym_3563 Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (aux_eq_lem_14593 T) P

theorem aeval_eval_eq_of_mvpoly_lem_71 (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    aux_sym_7206 Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [aux_sym_7206, Polynomial.eval₂_map, aux_eq_lem_14593]
end

theorem subring_mem_of_aeval_eval_lem {X b s : ℕ} {Φ : Type} {Θ : auxDef_9537 s} {f : Φ → auxDef_13582 Θ}
    (R : PolyRingHomComplexStruct X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (mvpolyDef_89 s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (auxDef_13582 Θ × S), AuxNs2569 Γ ∧ (∀ i, (mvpolyAlgHomDef_19 _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, aux_sym_6589⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @aux_lem_20159 _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ aux_sym_6589 φ ▸ hΓ _⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyPolyNs34
