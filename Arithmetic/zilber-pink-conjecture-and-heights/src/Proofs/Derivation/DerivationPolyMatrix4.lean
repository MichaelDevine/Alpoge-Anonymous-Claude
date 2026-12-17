import Proofs.Derivation.DerivationPolyMatrix5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : aux_sym_360 p) {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {M : ℕ}
def auxDef_12172 (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) : Prop := ∀ x : aux_sym_3583 D.n ℂ, (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (aux_decl_38 α *ᵥ x) i ∈ v.V)
def AuxNs2220 (D : AuxStruct54) (M j : ℕ) (o : Prop) (α₀ : aux_sym_5046 D.n ℚ) : Set (aux_sym_5046 D.n ℚ) := {α | aux_sym_10430 D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → auxDef_12172 v D α)}
variable {v} (a a' : AuxStruct121 v C s M)
structure aux_sym_3127 (𝓗 : Set (aux_sym_5046 D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : aux_sym_5046 s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  aux_sym_8060 : ∀ x x' (Γ : aux_sym_5046 s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.aux_sym_7508 x y E ∧ a'.aux_sym_7508 x' (aux_sym_79 α y) E' ∧ (p : ℂ) ^ e • (E' * aux_decl_38 α) = Γ * E
  lie : AuxNs6441 c ∧ auxDef_9587 s ((p : B) ^ e) c
  aux_sym_1508 : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  aux_sym_2926 : ∀ i f, AuxStruct9 a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def AuxNs3998 (𝒜 : ∀ M, Set (AuxStruct121 v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, aux_sym_3127 a a' (AuxNs2220 v D (3 * M) j o α₀) B ι ι' ω ζ e c
def ringHomSubringDef_7 {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.aux_sym_7508 x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def idealRingHomSubringDef_3 (𝒜 : ∀ M, Set (AuxStruct121 v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', AuxStruct9 a i f →
  AuxStruct9 b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ aux_sym_444, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.aux_sym_7508 x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    ringHomSubringDef_7 a j ξ → ringHomSubringDef_7 b j aux_sym_444 → (∀ l l', ξ (f l) * aux_sym_444 (f' l') = ξ (f l') * aux_sym_444 (f' l)) → ∃ γ ∈ D.aux_sym_5807 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (aux_sym_3395 γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = aux_sym_444 ∧ ringHomSubringDef_7 c j ζ

end aux_sym_6671.AuxNs6498
