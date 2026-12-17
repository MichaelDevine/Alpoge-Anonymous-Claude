import Proofs.Scheme.SchemeWeierstrassNumberField2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6347
open CategoryTheory AlgebraicGeometry MvPolynomial AuxNs4304

def auxDef_11719 {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : AuxNs3132 (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, auxDef_1945 M Q e y) ∧
    ∀ e y, auxDef_1945 M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', auxDef_1945 M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def AuxNs395 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : AuxNs3132 (Ideal.span {f})),
  f.IsHomogeneous d₀ → auxDef_11719 M

def AuxNs8 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : AuxNs3132 (Ideal.span {f})),
  f.IsHomogeneous d₀ → auxDef_11719 M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, auxDef_1945 M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → auxDef_1945 M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem aux_lem_24034 (hP : AuxNs395) (hM : AuxNs8) : AuxNs6347 := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6347
