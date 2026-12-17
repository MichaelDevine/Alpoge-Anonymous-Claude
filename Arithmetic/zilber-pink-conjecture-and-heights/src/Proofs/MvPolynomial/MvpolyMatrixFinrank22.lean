import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.Polynomial.PolyMatrixDetEq56

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162
open aux_sym_6671.aux_sym_7836 (AuxNs5604)

def aux_sym_4881 (R : ℕ) {D : AuxStruct54} {C : D.AuxNs171} (g : AuxStruct292 D C) : Prop := aux_sym_2788 D R ∧ C.r 3 ≤ R ∧ aux_sym_270 g.s.L R ∧ aux_sym_270 g.H₀.L R ∧
  (∀ i j, aux_sym_1701 R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, aux_sym_4729.C.AuxNs2430 R a
variable (F : ℕ → ℕ)
def primeComplexDef (S : aux_sym_10109) : Prop := ∀ D R, aux_sym_2788 D R → Top.auxDef_13952 D → ∃ (g : AuxStruct292 D (S.C D)) (ζ : ℂ), aux_sym_4881 (F R) g ∧ aux_sym_1701 (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : AuxNs5604 p), F R < p → AuxNs2424.aux_sym_7783 v → v.σ ζ = ζ → ∃ e : aux_sym_6649 D (S.C D) p, e.v = v ∧ e.toAuxStruct292 = g
def aux_sym_3376 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), aux_sym_6058 R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, aux_sym_7169 X (x i)) → aux_sym_9152 ℂ R x z → ∀ i, aux_sym_7169 (X ^ A 1 R) (z i)
def finrankDef_27 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), aux_sym_6058 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, AuxNs30 R f) → ∀ (x : κ → ℂ) (k : H.AuxStruct297) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ aux_sym_7169 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.AuxStruct297), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ aux_sym_7169 (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def auxDef_10322 (Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} (s : AuxStruct242) {K N}, AuxNs6498.DerivationMatrixDetStruct C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) R, FiniteDimensional ℚ K → aux_sym_6058 R → C.r 3 ≤ R → aux_sym_270 s.s.L R → Q s g R
def auxDef_2992 : Prop := auxDef_10322 fun _ _ _ g R => ∀ n (υ : Fin n → g.R), aux_sym_4729.C.aux_sym_5771 R υ → (∀ l, aux_sym_4729.C.aux_sym_10005 R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, aux_sym_9152 ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def aux_sym_8992 : Prop := auxDef_10322 fun {_ C} _ _ _ g R => ∀ ζ : ℂ, aux_sym_4729.C.AuxNs2430 R g → aux_sym_1701 R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.aux_sym_7508 x y E → C.AuxStruct101 k y → C.AuxNs211 k y η →
    ∃ k' : H.AuxStruct297, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ aux_sym_7169 (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def ringHomComplexCoeffDef : Prop := auxDef_10322 fun s K _ g R => ∀ d J, aux_sym_4729.C.AuxNs2430 R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → aux_sym_7387 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 (X ^ A 7 R) ((W i).coeff ν)
def aux_sym_5635 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C) R, aux_sym_4881 R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (aux_sym_5046 D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ aux_sym_6671.aux_sym_4504.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ aux_sym_6671.aux_sym_4504.B.U D.L ℚ_[q]

end aux_sym_4729.AuxNs5718
