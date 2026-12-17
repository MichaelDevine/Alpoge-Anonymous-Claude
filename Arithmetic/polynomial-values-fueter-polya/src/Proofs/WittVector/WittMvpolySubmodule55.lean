module
public import Proofs.WittVector.WittMvpolyRingHomDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def wittMvpolySubmoduleDef_23 {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : aux_sym_7179 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ aux_sym_4259 : MvPolynomial (optionDef_101 s m) R, (∀ a, aux_sym_4259.coeff a ∈ V) ∧ AuxNs5760 (aux_sym_1565 p) κ aux_sym_4259 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (wittCoeffDef_9 p u u' t) aux_sym_4259

def submoduleCoeffDef_3 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : aux_sym_7179 R s m),
  (∀ b, q.coeff b ∈ V) → AuxNs5760 (aux_sym_10461 p) W q → wittMvpolySubmoduleDef_23 p K V (2 * W) q 0 0 0

def AuxNs3370 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : aux_sym_7179 R s m),
  (∀ b, q.coeff b ∈ V) → AuxNs5760 (aux_sym_10461 p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    AuxNs5760 (aux_sym_1715 p i₀) N (wittAlgHomCoeffDef_2 p R m e i₀ q) → wittMvpolySubmoduleDef_23 p K V (4 * W) q e 0 (min N W)

def submoduleCoeffDef_4 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : aux_sym_7179 R s m),
  (∀ b, q.coeff b ∈ V) → AuxNs5760 (aux_sym_10461 p) W q → ∀ e : Fin s → ℤ, wittMvpolySubmoduleDef_23 p K V (2 * W) q e 1 W

def wittCoeffDef : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def mvpolyRingHomCoeffDef_4 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), AuxNs5760 d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def mvpolyAevalSumDef_5 : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : AuxNs6552 K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def auxDef_2706 : Prop := AuxNs2379 p K → submoduleCoeffDef_3 p K → AuxNs3370 p K → submoduleCoeffDef_4 p K →
  mvpolyAevalSumDef_5 K → auxDef_12423 p K

def auxDef_7571 : Prop := mvpolyRingHomCoeffDef_4 → submoduleCoeffDef_3 p K

def auxDef_10530 : Prop := wittCoeffDef p → mvpolyRingHomCoeffDef_4 → AuxNs3370 p K

def auxDef_529 : Prop := wittCoeffDef p → mvpolyRingHomCoeffDef_4 → submoduleCoeffDef_4 p K

end aux_sym_5167.aux_sym_10678.AuxNs5246
