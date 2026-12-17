import Proofs.IntermediateField.IntermediateFieldNumberField7
import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open CategoryTheory AlgebraicGeometry NumberField AuxNs4886 Dual AuxNs1944 AuxNs372 aux_sym_1701 MvPolynomial AuxNs4304

def auxDef_1945 {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : AuxNs3132 I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.aux_sym_7565 k ∧ (∀ o, α (M.aux_sym_8476 k (C o)) = e o) ∧ ∀ i, y i = u * α (M.aux_sym_8476 k (X i))

def aux_sym_5632 {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def weierstrassNumberFieldDef_18 : Prop := ∀ (K : AuxStruct297) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : AuxNs4256 K) (c : AuxStruct9 A.X (Fin 3)) (θ : AuxNs372.AuxStruct92 A ≃+ (W.baseChange aux_sym_4014).toProjective.Point), AuxNs372.dim A = 1 ∧
    aux_decl_850 A c W.polynomial ∧ ∀ P, ∃ y, c.aux_sym_6738 P.aux_decl_92 y ∧ (θ P).point = ⟦y⟧

def AuxNs3266 : Prop := ∀ (K : AuxStruct297) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : AuxNs4256 K)
  (c : AuxStruct9 A.X (Fin 3)), IsUnit W.Δ → aux_decl_850 A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : AuxNs3132 (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : aux_sym_3628 A e) y, c.aux_sym_6738 P.aux_decl_92 y →
        auxDef_1945 M (P.aux_decl_92 ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def mvpolyRingHomEvalDef_11 : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (aux_sym_5632 (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def AuxNs2284 : Prop := mvpolyRingHomEvalDef_11 → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (aux_sym_5632 a).Point | n • P = 0}.Finite

def AuxNs6347 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : AuxNs3132 (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, auxDef_1945 M Q e y) ∧
    ∀ e y, auxDef_1945 M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', auxDef_1945 M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, auxDef_1945 M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → auxDef_1945 M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def auxDef_3141 {K : Type} [Field K] (A : AuxNs6036 K) : Prop :=
  ∃ 𝒩 : AuxNs4412 A (𝓞 K), auxDef_7089 𝒩

def numberFieldDef_38 : Prop := weierstrassNumberFieldDef_18 → AuxNs3266 → mvpolyRingHomEvalDef_11 → AuxNs2284 → AuxNs6347 →
  ∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs6036 K), A.dim = 1 ∧ auxDef_3141 A

def numberFieldDef_76 : Prop :=
  (∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs6036 K), A.dim = 1 ∧ auxDef_3141 A) → intermediateFieldNumberFieldDef_4

end aux_sym_5167.aux_sym_6953.AuxNs4104
