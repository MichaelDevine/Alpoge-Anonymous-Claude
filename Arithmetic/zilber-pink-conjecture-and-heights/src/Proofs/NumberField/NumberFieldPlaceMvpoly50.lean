import Proofs.WittVector.WittNumberFieldMvpoly15

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349

abbrev auxDef_3217 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev auxDef_6829 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def auxDef_10818 (z : ι → R) (U V : Fin s → R) : auxDef_3217 ι s → R := Sum.elim z (Sum.elim U V)

def mvpolyDef_63 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : auxDef_6829 κ s → MvPolynomial (auxDef_3217 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def auxDef_12958 (u : ℕ → ι) (s : ℕ) : ℕ → auxDef_3217 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def auxDef_6204 (τ : ι → ℝ) : auxDef_3217 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def auxDef_5527 (k : ℕ) : ℕ := 8 * k ^ 2

def numberFieldFinrankExpDef_4 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)

def numberFieldPlaceDef_16 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, numberFieldFinrankExpDef_4 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * numberFieldFinrankExpDef_4 F * c

def algHomDef_104 (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    AuxStruct4 K (fun _ : ι => n) →ₐ[K] AuxStruct4 K (fun _ : ι' => n) :=
  rename fun v : aux_sym_384 (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : aux_sym_384 (fun _ : ι' => n))

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
