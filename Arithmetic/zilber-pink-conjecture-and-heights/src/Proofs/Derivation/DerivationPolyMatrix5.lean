import Proofs.MvPolynomial.MvpolyPolyMatrix238

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : aux_sym_360 p} {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {M : ℕ} (a : AuxStruct121 v C s M) (b : AuxStruct121 v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (aux_sym_7508 : (B →+* v.V) → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def AuxNs1361 (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (aux_sym_5046 D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.aux_sym_7508 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ aux_sym_7508 x' y β) ∧
    (∀ x' y E, a.aux_sym_7508 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', aux_sym_7508 x' y β' ↔ ∃ γ ∈ D.aux_sym_5807 3, β' = aux_sym_3395 γ.1 * β) ∧
    (∀ x' y β, aux_sym_7508 x' y β → ∀ l, (x' (g l) : ℂ) * (D.aux_sym_9256 (aux_decl_38 β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (aux_sym_79 β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def idealDef_9 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → aux_sym_5046 s.N b.R),
  (∀ x' ψ y β E E', aux_sym_7508 x' y β → a.aux_sym_7508 (x'.comp ι) y E → b.aux_sym_7508 ψ (aux_sym_79 β y) E' →
    ((p : ℂ) ^ e) • (E' * aux_decl_38 β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → AuxNs6441 c ∧ auxDef_9587 s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : aux_sym_7836.AuxNs4060 s.N l)
structure RingHomStruct4 (δ : aux_sym_5046 D.n ℚ) (𝒜 : ∀ M, Set (AuxStruct121 v C s M))
    (Φ : ∀ {M} (a : AuxStruct121 v C s M), (a.R →+* a.R) → aux_sym_5046 s.N a.R) : Prop extends MatrixIdealLocalizationStruct v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.aux_sym_7508 x y E → b.aux_sym_7508 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.aux_sym_7508 x'' y E''
  ring_hom_fld_3 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, AuxStruct9 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ aux_sym_7508 e g, AuxNs1361 a ι aux_sym_7508 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', AuxStruct9 b i' f' → idealDef_9 a b ι aux_sym_7508 g i' f'
def polyIdealZmodDef (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ aux_sym_5566.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, RingHomStruct4 v (S.C D) s H δ 𝒜 Φ))

end aux_sym_6671.AuxNs6498
