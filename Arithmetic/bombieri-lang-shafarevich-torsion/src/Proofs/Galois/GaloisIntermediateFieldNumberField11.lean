import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField2
import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly3
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs5688

open Filter NumberField IsDedekindDomain aux_sym_1422 aux_sym_8266
open aux_sym_2662.Z (hyp)
open AuxNs4326 (aux_sym_7125 aux_sym_212 auxDef_10493 aux_sym_92 aux_decl_254)

noncomputable section

variable (E : aux_sym_6597)

def aux_sym_5734 : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def submoduleComplexDef_3 : Submodule (aux_sym_5734 E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev aux_sym_4230 : Type := ℂ ⧸ submoduleComplexDef_3 E

variable {E}

open Classical in
def aux_sym_1703 (P : aux_sym_4230 E) : ℂ := if P = 0 then 0 else aux_decl_281 E (Quotient.out P)
open Classical in
def aux_sym_10145 (P : aux_sym_4230 E) : ℂ := if P = 0 then 0 else complexDef_3 E (Quotient.out P)
def co {ι : Type} (P : ι → aux_sym_4230 E) : ι ⊕ ι → ℂ := Sum.elim (fun i => aux_sym_1703 (P i)) fun i => aux_sym_10145 (P i)
def aux_decl_262 {ι : Type} [Fintype ι] (a : ι → aux_sym_5734 E) (P : ι → aux_sym_4230 E) : aux_sym_4230 E := ∑ i, a i • P i
def auxDef_11542 {ι κ : Type} [Fintype ι] (b : κ → ι → aux_sym_5734 E) (P : ι → aux_sym_4230 E) : κ → aux_sym_4230 E := fun l => aux_decl_262 (b l) P
def auxDef_1764 (F : Set ℂ) (Q : aux_sym_4230 E) : Prop := aux_sym_1703 Q ∈ F ∧ aux_sym_10145 Q ∈ F
def aux_sym_9507 (Q : aux_sym_4230 E) : Prop := IsAlgebraic ℚ (aux_sym_1703 Q) ∧ IsAlgebraic ℚ (aux_sym_10145 Q)
def aux_sym_2064 {ι : Type} [Fintype ι] (P : ι → aux_sym_4230 E) : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E) :=
  Submodule.span (aux_sym_5734 E) {a | aux_decl_262 a P = 0}
def submoduleComplexDef_16 (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → aux_sym_4230 E) : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E) :=
  Submodule.span (aux_sym_5734 E) {a | auxDef_1764 F (aux_decl_262 a P)}
def submoduleDef_82 {ι : Type} [Fintype ι] (P : ι → aux_sym_4230 E) : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E) :=
  Submodule.span (aux_sym_5734 E) {a | aux_sym_9507 (aux_decl_262 a P)}
def submoduleEventuallyDef_2 {ι : Type} [Fintype ι] (P : ℕ → ι → aux_sym_4230 E) : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E) :=
  Submodule.span (aux_sym_5734 E) {a | ∀ᶠ m in hyp, aux_decl_262 a (P m) = 0}
def submoduleEventuallyDef {ι : Type} [Fintype ι] (P : ℕ → ι → aux_sym_4230 E) : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E) :=
  Submodule.span (aux_sym_5734 E) {a | ∀ᶠ m in hyp, aux_sym_9507 (aux_decl_262 a (P m))}
abbrev aux_sym_4806 {ι : Type} (L : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E)) : ℕ := Module.finrank (aux_sym_5734 E) L
def submodule_aux_2 (C : IntermediateField aux_sym_4014 ℂ) {ι : Type} (L : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → aux_sym_5734 E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → aux_sym_5734 E)))
def aux_sym_1601 {ι : Type} (a : ι → aux_sym_5734 E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def auxDef_12725 {ι : Type} [Fintype ι] (P : ι → aux_sym_4230 E) (S : ℝ) : Prop :=
  ∀ e : ι → aux_sym_5734 E, aux_sym_1601 e S → (∀ a ∈ aux_sym_2064 P, a ⬝ᵥ e = 0) → e = 0
def auxDef_8030 {ι : Type} (P : ℕ → ι → aux_sym_4230 E) : ℕ := aux_sym_7125 ℚ (aux_sym_212 fun m => co (P m))
def aux_sym_165 (δ : ℂ → ℂ) (P : aux_sym_4230 E) : ℂ := δ (aux_sym_1703 P) / aux_sym_10145 P
def aux_sym_2804 (P : aux_sym_4230 E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => aux_decl_372 (aux_sym_1703 ((2 ^ k : ℕ) • P)) / 4 ^ k)
def aux_decl_352 {ι : Type} [Fintype ι] (P : ι → aux_sym_4230 E) : ℝ := ∑ i, aux_sym_2804 (P i)

def AuxNs3910 (E : aux_sym_6597) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : aux_sym_5734 E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : aux_sym_5734 E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : aux_sym_4230 E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (aux_sym_1703 P) = 0) ∧ (ρ • P ≠ 0 → aux_sym_1703 (ρ • P) * B.eval (aux_sym_1703 P) = A.eval (aux_sym_1703 P) ∧
        ρ * aux_sym_10145 (ρ • P) * B.eval (aux_sym_1703 P) ^ 2 =
          aux_sym_10145 P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (aux_sym_1703 P))

abbrev aux_sym_4746 {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def aux_sym_47 (σ : ℂ → ℂ) (P : aux_sym_4230 E) : aux_sym_4230 E :=
  if h : ∃ Q : aux_sym_4230 E, (Q = 0 ↔ P = 0) ∧ aux_sym_1703 Q = σ (aux_sym_1703 P) ∧ aux_sym_10145 Q = σ (aux_sym_10145 P) then h.choose else 0
def aux_sym_10310 {ι : Type} (σ : ℂ → ℂ) (P : ι → aux_sym_4230 E) : ι → aux_sym_4230 E := fun i => aux_sym_47 σ (P i)
def complexDef_245 {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → aux_sym_4230 E) : ℕ := aux_sym_92 (Sum.elim κ (co P))

variable (E)

open Classical in
def aux_sym_9284 : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → aux_sym_1703 (Submodule.Quotient.mk z : aux_sym_4230 E) = aux_decl_281 E z ∧
    aux_sym_10145 (Submodule.Quotient.mk z : aux_sym_4230 E) = complexDef_3 E z) ∧
  (∀ P : aux_sym_4230 E, aux_sym_10145 P ^ 2 = aux_sym_1703 P * (aux_sym_1703 P - 1) * (aux_sym_1703 P - E.l) ∧ (aux_sym_10145 P = 0 ↔ (2 : ℕ) • P = 0) ∧
    aux_sym_1703 (-P) = aux_sym_1703 P ∧ aux_sym_10145 (-P) = -aux_sym_10145 P) ∧
  (∀ P Q : aux_sym_4230 E, P ≠ 0 → Q ≠ 0 → aux_sym_1703 P = aux_sym_1703 Q → aux_sym_10145 P = aux_sym_10145 Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : aux_sym_4230 E, P ≠ 0 ∧ aux_sym_1703 P = x ∧ aux_sym_10145 P = y) ∧
  (∃ e : aux_sym_4230 E ≃+ (aux_sym_7379 E.l).toAffine.Point, ∀ P, aux_sym_10735 (e P) = aux_sym_1703 P ∧ aux_sym_8266.F.aux_sym_3429 (e P) = aux_sym_10145 P) ∧
  (∀ r : ℕ, 0 < r → {P : aux_sym_4230 E | r • P = 0}.Finite ∧ {P : aux_sym_4230 E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : aux_sym_4230 E, r • P = 0 → aux_sym_9507 P)

def aux_sym_4884 : Prop :=
  Module.Finite ℤ (aux_sym_5734 E) ∧ IsNoetherianRing (aux_sym_5734 E) ∧
  (∀ α : aux_sym_5734 E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : aux_sym_5734 E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : aux_sym_5734 E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → aux_sym_5734 E) (aux_sym_3336 : Fin n), 1 ≤ Q → a aux_sym_3336 ≠ 0 → aux_sym_1601 a ‖(a aux_sym_3336 : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → aux_sym_5734 E), b aux_sym_3336 ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ aux_sym_1601 b (c * (Q : ℝ) ^ (2 * n)) ∧
      aux_sym_1601 (a aux_sym_3336 • b - (u : aux_sym_5734 E) • a) (c * ‖(a aux_sym_3336 : ℂ)‖ / Q)

def auxDef_7589 : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), AuxNs3910 E κ

def auxDef_11238 : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : aux_sym_2662.Z.aux_sym_348 ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (aux_sym_2662.Z.ringHomComplexFilterDef c) = c

def auxDef_8036 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : aux_sym_4230 E) (α : aux_sym_5734 E), (aux_sym_47 σ P = 0 ↔ P = 0) ∧
    aux_sym_1703 (aux_sym_47 σ P) = σ (aux_sym_1703 P) ∧ aux_sym_10145 (aux_sym_47 σ P) = σ (aux_sym_10145 P) ∧ aux_sym_47 σ (P + Q) = aux_sym_47 σ P + aux_sym_47 σ Q ∧
    aux_sym_47 σ (α • P) = α • aux_sym_47 σ P) ∧
  (∀ (σ τ : aux_sym_4746 κ) (P : aux_sym_4230 E), aux_sym_47 (σ * τ : aux_sym_4746 κ) P = aux_sym_47 σ (aux_sym_47 τ P) ∧ aux_sym_47 (1 : aux_sym_4746 κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : aux_sym_4230 E) (α : aux_sym_5734 E), auxDef_1764 F (0 : aux_sym_4230 E) ∧ (auxDef_1764 F P →
    auxDef_1764 F (α • P) ∧ (auxDef_1764 F Q → auxDef_1764 F (P + Q))) ∧ (α ≠ 0 → auxDef_1764 F (α • P) →
      IsAlgebraic F (aux_sym_1703 P) ∧ IsAlgebraic F (aux_sym_10145 P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → aux_sym_4230 E) (a : ι → aux_sym_5734 E), (a ∈ aux_sym_2064 P ↔ aux_decl_262 a P = 0) ∧
      (a ∈ submoduleDef_82 P ↔ aux_sym_9507 (aux_decl_262 a P)) ∧ ∀ C : IntermediateField aux_sym_4014 ℂ, a ∈ submoduleComplexDef_16 C P ↔ auxDef_1764 C (aux_decl_262 a P)) ∧
    ∀ P : ℕ → ι → aux_sym_4230 E, (∀ a, a ∈ submoduleEventuallyDef_2 P ↔ ∀ᶠ m in hyp, aux_decl_262 a (P m) = 0) ∧
      (∀ a, a ∈ submoduleEventuallyDef P ↔ ∀ᶠ m in hyp, aux_sym_9507 (aux_decl_262 a (P m))) ∧ (∀ᶠ m in hyp, submoduleEventuallyDef_2 P ≤ aux_sym_2064 (P m)) ∧
      ∀ᶠ m in hyp, submoduleEventuallyDef P ≤ submoduleDef_82 (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → aux_sym_4230 E), (∀ i, aux_sym_9507 (P i)) →
    (Set.range fun σ : aux_sym_4746 κ => aux_sym_10310 σ P).Finite ∧ 1 ≤ complexDef_245 κ P ∧
    (Set.range fun σ : aux_sym_4746 κ => aux_sym_10310 σ P).ncard * aux_sym_92 κ = complexDef_245 κ P ∧
    ∀ σ : aux_sym_4746 κ, aux_sym_2064 (aux_sym_10310 σ P) = aux_sym_2064 P ∧ complexDef_245 κ (aux_sym_10310 σ P) = complexDef_245 κ P ∧ ∀ i, aux_sym_9507 (aux_sym_10310 σ P i)

def auxDef_7877 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → aux_sym_5734 E) (P P' : ι → aux_sym_4230 E), 2 ≤ S → aux_sym_1601 a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, aux_sym_8266.G.AuxStruct232 G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (aux_decl_262 a P = 0 ↔ aux_decl_262 a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      aux_sym_8266.G.AuxStruct232 X (S ^ c) ∧ aux_sym_8266.G.AuxStruct232 Y (S ^ c) ∧ aux_sym_8266.G.AuxStruct232 Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → aux_sym_4230 E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        aux_sym_1703 (aux_decl_262 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        aux_sym_10145 (aux_decl_262 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def linearMapRingHomComplexDef : Prop :=
  ∃ (θ : aux_sym_2662.Z.aux_sym_348 ℂ ≃+* ℂ) (hat : (ℕ → aux_sym_4230 E) →ₗ[aux_sym_5734 E] aux_sym_4230 E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (aux_sym_2662.Z.ringHomComplexFilterDef c) = c) ∧ ∀ Q : ℕ → aux_sym_4230 E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ aux_sym_1703 (hat Q) = θ (Germ.ofFun fun m => aux_sym_1703 (Q m)) ∧
        aux_sym_10145 (hat Q) = θ (Germ.ofFun fun m => aux_sym_10145 (Q m))

def aux_sym_6624 : Prop :=
  ∀ (C : IntermediateField aux_sym_4014 ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : aux_sym_4230 E) (α : aux_sym_5734 E),
    aux_sym_165 δ (P + Q) = aux_sym_165 δ P + aux_sym_165 δ Q ∧ aux_sym_165 δ (α • P) = α * aux_sym_165 δ P ∧ δ (aux_sym_1703 P) = aux_sym_165 δ P * aux_sym_10145 P ∧
      aux_sym_165 (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (aux_sym_165 δ' P) - δ' (aux_sym_165 δ P)

def intermediateFieldDerivationComplexDef_4 : Prop :=
  ∀ (C : IntermediateField aux_sym_4014 ℂ) (δ : Derivation C ℂ ℂ) (P : aux_sym_4230 E), δ (aux_sym_1703 P) ≠ 0 →
    (∀ Q : aux_sym_4230 E, auxDef_1764 (IntermediateField.adjoin C {aux_sym_1703 P, aux_sym_10145 P}) Q → ∃ α : aux_sym_5734 E, aux_sym_165 δ Q = α * aux_sym_165 δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {aux_sym_1703 P, aux_sym_10145 P}, ∀ c ∈ C, δ w = c * aux_sym_165 δ P → c = 0

def aux_sym_6091 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : aux_sym_4230 E, aux_sym_9507 P → aux_sym_9507 Q → aux_sym_2804 (P + Q) ≤ aux_sym_2804 P + aux_sym_2804 Q ∧
    (∀ k : ℤ, aux_sym_2804 (k • P) = |(k : ℝ)| * aux_sym_2804 P) ∧ (∀ α : aux_sym_5734 E, aux_sym_2804 (α • P) ≤ c * ‖(α : ℂ)‖ * aux_sym_2804 P) ∧
    |aux_sym_2804 P ^ 2 - aux_decl_372 (aux_sym_1703 P)| ≤ c ∧ aux_decl_372 (aux_sym_10145 P) ≤ 2 * aux_decl_372 (aux_sym_1703 P) + c ∧ ∀ σ : aux_sym_4746 κ, aux_sym_2804 (aux_sym_47 σ P) = aux_sym_2804 P) ∧
    ∀ (n Q : ℕ) (y : Fin n → aux_sym_4230 E) (a : Fin n → aux_sym_5734 E), (∀ i, aux_sym_9507 (y i)) → 1 ≤ Q → a ≠ 0 → aux_decl_262 a y = 0 →
      ∃ b : Fin n → aux_sym_5734 E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ aux_sym_1601 b (c * (Q : ℝ) ^ (2 * n)) ∧
        aux_sym_2804 (aux_decl_262 b y) ≤ c * aux_decl_352 y / Q

def auxDef_9009 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : aux_sym_4230 E) (d : ℕ), aux_sym_9507 P → complexDef_245 κ ![P] ≤ d → aux_sym_2804 P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def auxDef_12687 : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : aux_sym_4230 E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = aux_sym_1703 Q → φ y = aux_sym_10145 Q → φ x' = aux_sym_1703 Q' → φ y' = aux_sym_10145 Q' → φ t = aux_sym_1703 (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def aux_sym_7296 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (aux_sym_5734 E) (ι → aux_sym_5734 E)),
    aux_sym_4806 (B ⊔ L) + aux_sym_4806 (B ⊓ L) = aux_sym_4806 B + aux_sym_4806 L ∧
    (∃ b : Fin (aux_sym_4806 B) → ι → aux_sym_5734 E, LinearIndependent (aux_sym_5734 E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (aux_sym_5734 E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + aux_sym_4806 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ aux_sym_4806 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → aux_sym_5734 E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : aux_sym_5734 E, q ≠ 0 ∧ q • a ∈ B) → aux_sym_4806 L ≤ aux_sym_4806 B) ∧
    (∀ C : IntermediateField aux_sym_4014 ℂ, Module.finrank C (submodule_aux_2 C B) = aux_sym_4806 B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → aux_sym_5734 E),
      (∀ v ∈ L, ∃ q : aux_sym_5734 E, q ≠ 0 ∧ q • v ∈ Submodule.span (aux_sym_5734 E) (Set.range a)) →
      ∃ T : Finset τ, aux_sym_4806 (B ⊔ L) ≤ T.card + aux_sym_4806 B ∧ ∀ (C : IntermediateField aux_sym_4014 ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ submodule_aux_2 C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (aux_sym_5734 E) (Fin k × Fin n → aux_sym_5734 E)), ∃ aux_sym_3452 : Fin k → Submodule (aux_sym_5734 E) (Fin n → aux_sym_5734 E),
    aux_sym_4806 L = ∑ i, aux_sym_4806 (aux_sym_3452 i) ∧ ∀ i a, a ∈ aux_sym_3452 i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (aux_sym_5734 E) (Fin n → aux_sym_5734 E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ aux_sym_1601 b S) →
    (∃ b : Fin n → Fin n → aux_sym_5734 E, (∀ l, b l ∈ L ∧ aux_sym_1601 (b l) S) ∧
      ∀ v ∈ L, ∃ q : aux_sym_5734 E, q ≠ 0 ∧ q • v ∈ Submodule.span (aux_sym_5734 E) (Set.range b)) ∧
    (aux_sym_4806 L < n → ∃ e : Fin n → aux_sym_5734 E, e ≠ 0 ∧ aux_sym_1601 e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  aux_sym_10288 : AuxNs3910 E κ
  q0 : aux_sym_9284 E
  aux_sym_1323 : aux_sym_4884 E
  aut : auxDef_11238
  act : auxDef_8036 E κ
  con : auxDef_7877 E κ
  hat : linearMapRingHomComplexDef E
  om : aux_sym_6624 E
  ht : aux_sym_6091 E κ
  aux_sym_6691 : aux_sym_7296 E

def intermediateFieldDerivationComplexDef_6 : Prop :=
  ∀ (C : IntermediateField aux_sym_4014 ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → aux_sym_4230 E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * aux_sym_165 δ (P i)) → (fun i => (γ i : ℂ)) ∈ submodule_aux_2 C (submoduleComplexDef_16 C P)

def intermediateFieldDerivationComplexDef_5 : Prop :=
  ∀ (C : IntermediateField aux_sym_4014 ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → aux_sym_4230 E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (aux_sym_9982 : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ submodule_aux_2 C (submoduleComplexDef_16 C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * aux_sym_165 δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (aux_sym_1703 (P (aux_sym_9982 k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ aux_sym_7125 C (Sum.elim (co P) w)

def eventuallyDef_11 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → aux_sym_4230 E),
    ∀ᶠ m in hyp, aux_sym_4806 (submoduleDef_82 (P m)) + aux_sym_7125 aux_sym_4014 (co (P m)) ≤ aux_sym_4806 (submoduleEventuallyDef P) + auxDef_10493 aux_sym_4014 fun m => co (P m)

def AuxNs5939 (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → aux_sym_4230 E, (∀ m i, aux_sym_9507 (P m i)) → submoduleEventuallyDef_2 P = ⊥ → ∀ᶠ m in hyp, aux_sym_4806 (aux_sym_2064 (P m)) ≤ auxDef_8030 P

variable {E}

def aux_sym_9380 {n : ℕ} (P : ℕ → Fin n → aux_sym_4230 E) : Prop :=
  0 < n ∧ (∀ m i, aux_sym_9507 (P m i)) ∧ submoduleEventuallyDef_2 P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → aux_sym_5734 E), k < n →
    LinearIndependent (aux_sym_5734 E) b → ∀ᶠ m in hyp, auxDef_8030 P + k <
      auxDef_8030 (fun m => auxDef_11542 b (P m)) + aux_sym_4806 (Submodule.span (aux_sym_5734 E) (Set.range b) ⊔ aux_sym_2064 (P m))

def aux_sym_2741 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → aux_sym_4230 E) (m : ℕ) : ℕ := complexDef_245 κ (P m) + 2

def auxDef_5336 {n : ℕ} (P η : Fin n → aux_sym_4230 E) : Prop :=
  aux_sym_4806 (submoduleDef_82 η) < n ∧ aux_sym_4806 (submoduleDef_82 η ⊔ aux_sym_2064 P) ≤ aux_sym_4806 (submoduleDef_82 η) + aux_sym_7125 aux_sym_4014 (co η) ∧ ∀ b ∈ submoduleDef_82 η, aux_decl_262 b η = aux_decl_262 b P

def AuxNs1907 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → aux_sym_4230 E) : Prop :=
  ∃ (σ : ℕ → aux_sym_4746 κ) (η : ℕ → Fin n → aux_sym_4230 E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, auxDef_5336 (aux_sym_10310 (σ m) (P m)) (η m)

def mvpolyComplexAnalyticDef {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def complexAnalyticEventuallyDef_12 {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def complexNormFinsetDef_11 : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), complexAnalyticEventuallyDef_12 Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (aux_sym_4990 : Finset (Fin k → ℂ)),
      (∀ ζ ∈ aux_sym_4990, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (aux_sym_4990.card : ℝ) → ∃ p ∈ aux_sym_4990, mvpolyComplexAnalyticDef Z β a p

variable (E)

def complexDef_444 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ aux_sym_4881,
    MvPolynomial.aeval (Sum.elim (fun i => aux_decl_281 E (ζ i)) fun i => complexDef_3 E (ζ i)) G = 0}

def aux_sym_1090 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E), (∀ k < n, AuxNs5939 E k) → (∀ m i, aux_sym_9507 (P m i)) → submoduleEventuallyDef_2 P = ⊥ →
    (∀ᶠ m in hyp, auxDef_8030 P < aux_sym_4806 (aux_sym_2064 (P m))) → aux_sym_9380 P

def AuxNs358 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E), aux_sym_9380 P → (∀ σ : ℕ → aux_sym_4746 κ, aux_sym_9380 fun m => aux_sym_10310 (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, auxDef_12725 (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → aux_sym_4230 E) (b : τ → ι → aux_sym_5734 E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      auxDef_8030 (fun m => auxDef_11542 b (P m)) = auxDef_8030 (fun m => auxDef_11542 b (P' m)) ∧ auxDef_8030 P = auxDef_8030 P' ∧
        auxDef_8030 (fun m => auxDef_11542 b (P m)) ≤ auxDef_8030 P

def AuxNs335 : Prop := ∀ (n : ℕ) (aux_sym_4881 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), complexAnalyticEventuallyDef_12 (complexDef_444 E aux_sym_4881)

def aux_sym_2246 : Prop :=
  ∀ (n c : ℕ) (aux_sym_4881 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → aux_sym_5734 E) (p : Fin n → ℂ),
    mvpolyComplexAnalyticDef (complexDef_444 E aux_sym_4881) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, aux_sym_9507 (Submodule.Quotient.mk (p i) : aux_sym_4230 E)) →
    (∀ v ∈ aux_sym_2064 fun i => (Submodule.Quotient.mk (p i) : aux_sym_4230 E),
      ∃ q : aux_sym_5734 E, q ≠ 0 ∧ q • v ∈ Submodule.span (aux_sym_5734 E) (Set.range a)) →
      ∃ η : Fin n → aux_sym_4230 E, (∀ G ∈ aux_sym_4881, MvPolynomial.aeval (co η) G = 0) ∧
        auxDef_5336 (fun i => (Submodule.Quotient.mk (p i) : aux_sym_4230 E)) η

def aux_sym_6164 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E), aux_sym_9380 P → (∃ j : ℕ, ∀ᶠ m in hyp, aux_decl_352 (P m) ≤ (aux_sym_2741 κ P m : ℝ) ^ j) → AuxNs1907 κ P
def aux_sym_8862 {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E), aux_sym_9380 P → AuxNs1907 κ P → False

variable {E}

def AuxNs5212 {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → aux_sym_4230 E) (θ : ℝ) : Prop :=
  ∀ σ : aux_sym_4746 κ, aux_sym_10310 σ u ≠ u → ∃ b : Fin n → aux_sym_5734 E, aux_decl_262 b (aux_sym_10310 σ u - u) ≠ 0 ∧ aux_sym_2804 (aux_decl_262 b (aux_sym_10310 σ u - u)) ≤ θ

def aux_sym_34 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → aux_sym_4230 E) (Y : ℝ) : Set (aux_sym_4746 κ) :=
  {σ | (∀ τ : aux_sym_4746 κ, aux_sym_10310 σ (aux_sym_10310 τ u) = aux_sym_10310 τ u) ∧ ∀ τ τ' : aux_sym_4746 κ,
    (∀ k, aux_sym_2804 (aux_sym_47 τ (P k) - aux_sym_47 τ' (P k)) ≤ Y) → aux_sym_10310 σ (aux_sym_10310 τ P - aux_sym_10310 τ' P) = aux_sym_10310 τ P - aux_sym_10310 τ' P}

def aux_decl_482 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → aux_sym_4230 E) (Y : ℝ) : Set (Fin n → aux_sym_4230 E) :=
  (fun σ : aux_sym_4746 κ => aux_sym_10310 σ P) '' aux_sym_34 κ P u Y

def AuxStruct297 {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → aux_sym_4230 E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = complexDef_245 κ P ∧ numberFieldFinrankLogDef_31 K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → aux_sym_4230 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → aux_sym_5734 E) : Prop :=
  ∃ aux_sym_3336 : ℕ, ∀ᶠ m in hyp, (∀ l, aux_sym_1601 (A m l) ((X m : ℝ) ^ aux_sym_3336)) ∧
    ∃ q : aux_sym_5734 E, q ≠ 0 ∧ ∀ a ∈ aux_sym_2064 (P m), ∑ l, a l • A m l = q • a

variable (E)

def aux_sym_918 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → aux_sym_4230 E), (∀ i, aux_sym_9507 (u i)) → 1 ≤ Q →
    auxDef_12725 u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → AuxNs5212 κ u (c * aux_decl_352 u / Q)

def aux_sym_7320 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (aux_sym_3759 : ℕ), 0 < aux_sym_3759 ∧ ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [NumberField aux_sym_1797] [IsGalois ℚ aux_sym_1797] (φ : aux_sym_1797 →+* ℂ)
    (F : IntermediateField ℚ aux_sym_1797) (n μ : ℕ) (u : Fin n → aux_sym_4230 E) (θ : ℝ) (H : Subgroup (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → AuxNs5212 κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : aux_sym_1797) = k i) →
    ((fun (σ : aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) i => σ (z i : aux_sym_1797)) '' (H : Set (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (aux_sym_3759 : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 aux_sym_1797), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal ∧ ∃ i, σ (z i : aux_sym_1797) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def aux_sym_9809 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → aux_sym_4230 E) (A : Fin n → Fin n → aux_sym_5734 E) (Y h_step_28617 h_step_41897 : ℝ), (∀ i, aux_sym_9507 (P i)) →
    0 ≤ Y → AuxNs5212 κ P h_step_28617 → (∀ τ : aux_sym_4746 κ, AuxNs5212 κ (aux_sym_10310 τ (auxDef_11542 A P)) h_step_41897) → (aux_decl_482 κ P (auxDef_11542 A P) Y).ncard ≤ μ →
      AuxStruct297 κ P (((complexDef_245 κ P : ℝ) + 2) ^ c * (Y ^ 2 + h_step_41897 ^ 2 + 1) + c * h_step_28617 ^ 2)

def aux_sym_4887 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → aux_sym_5734 E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, auxDef_12725 (auxDef_11542 (A m) (P m)) ((X m : ℝ) ^ j)

def mvpolyComplexEventuallyDef_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, aux_sym_8266.G.AuxStruct232 G (X m ^ j) →
      aux_sym_8266.G.AuxStruct232 G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        aux_decl_372 (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def mvpolyComplexEventuallyDef {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → aux_sym_4230 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, aux_sym_9507 (P m i)) →
    ∃ η : ℕ → ι → aux_sym_4230 E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → aux_sym_5734 E, aux_sym_1601 a ((X m : ℝ) ^ j) →
        (aux_decl_262 a (P m) = 0 → aux_decl_262 a (η m) = 0) ∧ (aux_sym_9507 (aux_decl_262 a (η m)) → aux_sym_2804 (aux_decl_262 a (P m)) ≤ (X m : ℝ) ^ j')

def aux_sym_5882 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → aux_sym_5734 E) (σ : ℕ → ℕ → aux_sym_4746 κ), aux_sym_9380 P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, auxDef_11542 (A m) (aux_sym_10310 (σ k m) (P m)) = auxDef_11542 (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → aux_sym_5734 E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        aux_sym_2804 (r • aux_sym_47 (σ i m) (P m l) - ∑ k : Fin i, aux_decl_262 (φ l k) (aux_sym_10310 (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def aux_sym_3315 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → aux_sym_5734 E), aux_sym_9380 P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : aux_sym_4746 κ → Fin (t0 + 1), ∀ σ τ : aux_sym_4746 κ,
      auxDef_11542 (A m) (aux_sym_10310 σ (P m)) = auxDef_11542 (A m) (P m) → auxDef_11542 (A m) (aux_sym_10310 τ (P m)) = auxDef_11542 (A m) (P m) →
        cl σ = cl τ → ∀ l, aux_sym_2804 (aux_sym_47 σ (P m l) - aux_sym_47 τ (P m l)) ≤ (X m : ℝ) ^ j

def auxDef_5734 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (H : ℕ → Subgroup (aux_sym_4746 κ)), aux_sym_9380 P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, aux_sym_10310 τ (aux_sym_10310 σ (P m) - P m) = aux_sym_10310 σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (aux_sym_10310 σ (P m) - P m) = 0

def aux_sym_4799 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → aux_sym_5734 E), aux_sym_9380 P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (aux_decl_482 κ (P m) (auxDef_11542 (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def AuxNs6177 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → aux_sym_4230 E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (aux_sym_2741 κ P m : ℝ) ^ j < aux_decl_352 (P m)

def aux_sym_5701 {n : ℕ} (P : ℕ → Fin n → aux_sym_4230 E) (aux_sym_8950 : ℕ → ℝ) (a : Fin n → aux_sym_5734 E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, aux_sym_2804 (aux_decl_262 a (P m)) ^ 2 ≤ C * aux_sym_8950 m

def aux_sym_10133 {n : ℕ} (P : ℕ → Fin n → aux_sym_4230 E) (aux_sym_8950 : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → aux_sym_5734 E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (aux_sym_212 fun m (i : σ) => aux_sym_1703 (aux_decl_262 (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => aux_sym_1703 (aux_decl_262 (b i) (P m))) F = 0 ∧ aux_sym_10145 (aux_decl_262 (b none) (P m)) *
      MvPolynomial.aeval (fun i => aux_sym_1703 (aux_decl_262 (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, aux_decl_372 (mvpolyOptionAevalDef_14 F (fun i => aux_sym_1703 (aux_decl_262 (b i) (P m))) (fun i => aux_sym_10145 (aux_decl_262 (b i) (P m))) i) ≤
        ε * aux_decl_254 (fun i => aux_sym_1703 (aux_decl_262 (b i) (P m))) + C * aux_sym_8950 m

variable (E)

def aux_sym_10280 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E), aux_sym_9380 P → AuxNs6177 κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, AuxStruct297 κ (P m) (ε * aux_decl_352 (P m) ^ 2)

def aux_sym_4170 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  numberFieldMvpolyFinrankDef_100 → ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E), AuxNs6177 κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, AuxStruct297 κ (P m) (ε * aux_decl_352 (P m) ^ 2)) → ∃ aux_sym_8950 : ℕ → ℝ, (∀ m, 1 ≤ aux_sym_8950 m) ∧
      aux_sym_10133 P aux_sym_8950 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, aux_sym_8950 m ≤ ε * aux_decl_352 (P m) ^ 2

def aux_sym_5737 : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (aux_sym_212 g))) (Germ.ofFun u : aux_sym_2662.Z.aux_sym_348 ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, aux_decl_372 (u m) ≤ C * (1 + aux_decl_254 (g m))

def intermediateFieldMvpolySubmoduleDef : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → aux_sym_4230 E)
    (b : τ → Option σ → aux_sym_5734 E), MvPolynomial.aeval (fun i => aux_sym_1703 (U i)) F = 0 →
    aux_sym_10145 (U none) * MvPolynomial.aeval (fun i => aux_sym_1703 (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → aux_sym_5734 E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (mvpolyOptionAevalDef_14 F (fun i => aux_sym_1703 (U i)) fun i => aux_sym_10145 (U i)))) (aux_sym_1703 (aux_decl_262 a U)) →
      ∃ q : aux_sym_5734 E, q ≠ 0 ∧ q • a ∈ Submodule.span (aux_sym_5734 E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => aux_sym_1703 (aux_decl_262 (b k) U)

def aux_sym_10278 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (aux_sym_8950 : ℕ → ℝ), (∀ m i, aux_sym_9507 (P m i)) → (∀ m, 1 ≤ aux_sym_8950 m) → aux_sym_10133 P aux_sym_8950 →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → aux_sym_5734 E), (∀ k, aux_sym_5701 P aux_sym_8950 (c k)) →
      AlgebraicIndependent ℚ (aux_sym_212 fun m k => aux_sym_1703 (aux_decl_262 (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → aux_sym_5734 E),
        (∀ lam : Fin r → aux_sym_5734 E, aux_sym_5701 P aux_sym_8950 (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (aux_sym_212 fun m k => aux_sym_1703 (aux_decl_262 (Sum.elim c z k) (P m)))

def AuxNs119 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → aux_sym_4230 E) (aux_sym_8950 : ℕ → ℝ), aux_sym_9380 P → (∀ m, 1 ≤ aux_sym_8950 m) → aux_sym_10133 P aux_sym_8950 →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, aux_sym_8950 m ≤ ε * aux_decl_352 (P m) ^ 2) → False

theorem aux_lem_22871 {s : ℕ} {κ : Fin s → ℂ} (m1 : aux_sym_1090 E) (aux_sym_10146 : aux_sym_6164 E κ) (aux_sym_10046 : aux_sym_8862 E κ) (e1 : aux_sym_10280 E κ)
    (aux_sym_3055 : aux_sym_4170 E κ) (e2 : AuxNs119 E) (h : numberFieldMvpolyFinrankDef_100) (n : ℕ) : AuxNs5939 E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : aux_sym_9380 P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, aux_decl_352 (P m) ≤ (aux_sym_2741 κ P m : ℝ) ^ j
    · exact aux_sym_10046 n P hb (aux_sym_10146 n P hb hs)
    · have hl : AuxNs6177 κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨aux_sym_8950, h1, h2, h3⟩ := aux_sym_3055 h n P hl (e1 n P hb hl)
      exact e2 n P aux_sym_8950 hb h1 h2 h3

def eventuallyDef_21 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → aux_sym_4230 E), (∀ m i, aux_sym_9507 (P m i)) →
    ∀ᶠ m in hyp, aux_sym_4806 (aux_sym_2064 (P m)) ≤ aux_sym_4806 (submoduleEventuallyDef_2 P) + auxDef_8030 P

def aux_sym_1183 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → aux_sym_4230 E) (U : τ → aux_sym_4230 E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => aux_sym_1703 (U k)) → ∃ (P' : ι ⊕ τ → aux_sym_4230 E) (r : ℕ), 0 < r ∧ (∀ i, aux_sym_9507 (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → aux_sym_5734 E, aux_sym_1601 a S → (aux_decl_262 a (Sum.elim P U) = 0 ↔ aux_decl_262 a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def aux_sym_6445 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → aux_sym_4230 E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → aux_sym_4230 E, (∀ i, aux_sym_1703 (U i) = t i + k) → ∀ (a : ι → aux_sym_5734 E) (c : τ → aux_sym_5734 E),
      aux_decl_262 a P + aux_decl_262 c U = 0 → c = 0

def complexEventuallyCardDef : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → aux_sym_4230 E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      aux_sym_4806 (aux_sym_2064 (P m)) + Fintype.card τ ≤ aux_sym_4806 (submoduleEventuallyDef_2 P) + aux_sym_7125 ℚ (Sum.elim (aux_sym_212 fun m => co (P m)) (aux_sym_212 t))

def aux_sym_10825 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → aux_sym_4230 E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => aux_sym_1703 (P i)) (fun i => aux_sym_10145 (P i)) ∈ mvpolyIdealComplexDef_50 q →
    (∀ F : MvPolynomial (Fin (n + n)) aux_sym_4014,
      MvPolynomial.aeval (Fin.append (fun i => aux_sym_1703 (P i)) fun i => aux_sym_10145 (P i)) F = 0 →
        MvPolynomial.map (algebraMap aux_sym_4014 ℂ) F ∈ q) → finrankSubmoduleComplexDef_5 E (mvpolyIdealComplexDef_50 q) = aux_sym_4806 (aux_sym_2064 P)

def aux_sym_3143 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → aux_sym_3781 E n q < aux_sym_3781 E n p → ∃ F ∈ S, F ∈ q

structure AuxNs5464 : Prop where
  q0 : ∀ E, aux_sym_9284 E
  aux_sym_1323 : ∀ E, aux_sym_4884 E
  aut : auxDef_11238
  ex : complexDef_495
  aux_sym_7793 : ∀ E, aux_sym_9284 E → aux_sym_4884 E → auxDef_7589 E
  act : ∀ E {s} (κ : Fin s → ℂ), AuxNs3910 E κ → aux_sym_9284 E → aux_sym_4884 E → auxDef_11238 → auxDef_8036 E κ
  con : ∀ E {s} (κ : Fin s → ℂ), AuxNs3910 E κ → aux_sym_9284 E → aux_sym_4884 E → auxDef_7877 E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), AuxNs3910 E κ → aux_sym_9284 E → auxDef_11238 → auxDef_7877 E κ → linearMapRingHomComplexDef E
  om : ∀ E {s} (κ : Fin s → ℂ), AuxNs3910 E κ → aux_sym_9284 E → aux_sym_6624 E
  ht : ∀ E {s} (κ : Fin s → ℂ), AuxNs3910 E κ → aux_sym_9284 E → aux_sym_4884 E → auxDef_8036 E κ → aux_sym_6091 E κ
  aux_sym_6691 : ∀ E, aux_sym_4884 E → aux_sym_7296 E
  fld_2345 : ∀ E, aux_sym_9284 E → intermediateFieldDerivationComplexDef_4 E
  red : ∀ E, aux_sym_9284 E → auxDef_12687 E
  fld_2818 : complexNormFinsetDef_11
  fld_2837 : mvpolyComplexEventuallyDef_2
  aux_sym_6643 : aux_sym_5737
  c1 : ∀ E, AuxNs335 E
  aux_sym_9816 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → auxDef_9009 E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → intermediateFieldDerivationComplexDef_4 E → intermediateFieldDerivationComplexDef_6 E
  aux_sym_3354 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → intermediateFieldDerivationComplexDef_6 E → intermediateFieldDerivationComplexDef_5 E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → intermediateFieldDerivationComplexDef_5 E → eventuallyDef_11 E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_1090 E
  aux_sym_1112 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AuxNs358 E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → intermediateFieldDerivationComplexDef_5 E → aux_sym_2246 E
  aux_sym_10146 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → auxDef_9009 E κ → complexNormFinsetDef_11 → AuxNs335 E → aux_sym_2246 E → aux_sym_6164 E κ
  aux_sym_10046 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AuxNs358 E κ → eventuallyDef_11 E → aux_sym_8862 E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_918 E κ
  aux_sym_838 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → auxDef_12687 E → aux_sym_7320 E κ
  aux_sym_8279 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AuxNs6287.galoisIntermediateFieldNumberFieldDef_2 → aux_sym_7320 E κ → aux_sym_9809 E κ
  fld_2712 : AuxNs6287.galoisIntermediateFieldNumberFieldDef_2
  aux_sym_9678 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_4887 E
  aux_sym_7592 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → mvpolyComplexEventuallyDef_2 → mvpolyComplexEventuallyDef E κ
  aux_sym_9842 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AuxNs358 E κ → eventuallyDef_11 E → mvpolyComplexEventuallyDef E κ → aux_sym_5882 E κ
  aux_sym_6830 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_5882 E κ → aux_sym_3315 E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → intermediateFieldDerivationComplexDef_6 E → auxDef_5734 E κ
  aux_sym_10713 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_3315 E κ → auxDef_5734 E κ → aux_sym_4799 E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AuxNs358 E κ → aux_sym_918 E κ → aux_sym_9809 E κ → aux_sym_4887 E → aux_sym_4799 E κ → aux_sym_10280 E κ
  aux_sym_3055 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_4170 E κ
  complex_fld_12 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → intermediateFieldDerivationComplexDef_6 E → intermediateFieldMvpolySubmoduleDef E
  aux_sym_2416 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_5737 → intermediateFieldMvpolySubmoduleDef E → aux_sym_10278 E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_10278 E → AuxNs119 E
  aux_sym_5270 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, AuxNs5939 E n) → eventuallyDef_21 E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_1183 E κ
  aux_sym_9222 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_6445 E
  aux_sym_5653 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_1183 E κ → aux_sym_6445 E → eventuallyDef_21 E → complexEventuallyCardDef E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → auxDef_12687 E → aux_sym_1183 E κ → aux_sym_10825 E
  aux_sym_9003 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → aux_sym_10825 E → complexEventuallyCardDef E → aux_sym_3143 E
  aux_sym_10418 : (numberFieldMvpolyFinrankDef_100 → ∀ E, aux_sym_3143 E) → mvpolyIdealComplexDef_31
  opt : mvpolyIdealComplexDef_31 → auxDef_11480

theorem aux_lem_28438 (l : AuxNs5464) : mvpolyIdealComplexDef_31 ∧ auxDef_11480 ∧ complexDef_495 := by
  have hO : numberFieldMvpolyFinrankDef_100 → ∀ E, aux_sym_3143 E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.aux_sym_7793 E (l.q0 E) (l.aux_sym_1323 E)
    have ha := l.act E κ hk (l.q0 E) (l.aux_sym_1323 E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.aux_sym_1323 E)
    have b : Base E κ := ⟨hk, l.q0 E, l.aux_sym_1323 E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.aux_sym_1323 E) ha, l.aux_sym_6691 E (l.aux_sym_1323 E)⟩
    have hres := l.res E κ b (l.fld_2345 E (l.q0 E))
    have hax := l.aux_sym_3354 E κ b hres
    have hwz := l.wz E κ b hax
    have aux_sym_3668 := l.aux_sym_1112 E κ b
    have h_step_23599 := l.red E (l.q0 E)
    have h_step_7191 := l.aux_sym_10713 E κ b (l.aux_sym_6830 E κ b (l.aux_sym_9842 E κ b aux_sym_3668 hwz (l.aux_sym_7592 E κ b l.fld_2837))) (l.fin E κ b hres)
    exact l.aux_sym_9003 E κ b (l.g1 E κ b h_step_23599 (l.t2 E κ b)) (l.aux_sym_5653 E κ b (l.t2 E κ b) (l.aux_sym_9222 E κ b) (l.aux_sym_5270 E κ b
      (aux_lem_22871 E (l.m1 E κ b) (l.aux_sym_10146 E κ b (l.aux_sym_9816 E κ b) l.fld_2818 (l.c1 E) (l.c2 E κ b hax))
        (l.aux_sym_10046 E κ b aux_sym_3668 hwz) (l.e1 E κ b aux_sym_3668 (l.p1 E κ b) (l.aux_sym_8279 E κ b l.fld_2712 (l.aux_sym_838 E κ b h_step_23599))
          (l.aux_sym_9678 E κ b) h_step_7191) (l.aux_sym_3055 E κ b) (l.e2 E κ b (l.aux_sym_2416 E κ b l.aux_sym_6643 (l.complex_fld_12 E κ b hres))) h)))
  exact ⟨l.aux_sym_10418 hO, l.opt (l.aux_sym_10418 hO), l.ex⟩

end

end AuxNs5688
