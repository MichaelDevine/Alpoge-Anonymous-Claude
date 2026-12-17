import Proofs.WittVector.WittMvpolyFinrankDefs2

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450

structure AuxNs2149 (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  aux_sym_8621 : ∀ β, rk β ≤ s
  aux_sym_10494 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root,
    aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  aux_sym_1200 : jac root = 1
  aux_sym_3320 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  fld_2087 : ω 0 = 1
  mvpoly_aeval_fld : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a =
      ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace AuxNs2149
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

def prodDef_46 (M : AuxNs2149 Λ 𝒜 s g ρ G B) (β : B) : 𝒜 :=
  M.jac β * ∏ i, M.gen (M.fr β i)

end AuxNs2149

abbrev optionDef_147 (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def aux_sym_1565 {s m : ℕ} : optionDef_147 s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def auxDef_5937 {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) : optionDef_147 s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

def AuxNs2149.auxDef_8931 {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : AuxNs2149 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ)
    (Q : AuxStruct4 K fun _ : Fin s => m + 1) (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ optionDef_147 s m) K, AuxNs5760 (Sum.elim 1 0) D R ∧
    AuxNs5760 (Sum.elim 0 (aux_sym_1565 p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) =
        WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.prodDef_46 β)).coeff 0 ^ (l * p ^ m) *
          aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (auxDef_5937 p u u' t)) R

def auxDef_12423 : Prop :=
  ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
    (s g ρ l c' : ℕ) (M : AuxNs2149 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s →
    2 * 2 ^ l ≤ p →
    100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    ∃ Q : AuxStruct4 K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ submoduleDef_45 p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧
      ∀ β,
        M.auxDef_8931 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
          (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
        (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
          M.auxDef_8931 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
            (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
            (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') *
              p ^ 2 ^ l)) ∧
        ∀ e : Fin s → ℤ,
          M.auxDef_8931 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
            (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1
            ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)

def wittMvpolySubmoduleDef_23 {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : mvpolyDef_24 R s m) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ aux_sym_4259 : MvPolynomial (optionDef_147 s m) R, (∀ a, aux_sym_4259.coeff a ∈ V) ∧ AuxNs5760 (aux_sym_1565 p) κ aux_sym_4259 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
      (u : WittVector p A) (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N *
          eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (auxDef_5937 p u u' t) aux_sym_4259

def submoduleCoeffDef_3 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvpolyDef_24 R s m),
    (∀ b, q.coeff b ∈ V) → AuxNs5760 (auxDef_1566 p) W q → wittMvpolySubmoduleDef_23 p K V (2 * W) q 0 0 0

def AuxNs3370 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvpolyDef_24 R s m),
    (∀ b, q.coeff b ∈ V) → AuxNs5760 (auxDef_1566 p) W q →
    ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
      AuxNs5760 (auxDef_4189 p i₀) N (aux_decl_568 p R m e i₀ q) →
      wittMvpolySubmoduleDef_23 p K V (4 * W) q e 0 (min N W)

def submoduleCoeffDef_4 : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvpolyDef_24 R s m),
    (∀ b, q.coeff b ∈ V) → AuxNs5760 (auxDef_1566 p) W q → ∀ e : Fin s → ℤ,
      wittMvpolySubmoduleDef_23 p K V (2 * W) q e 1 W

def wittCoeffDef_7 : Prop :=
  ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
    x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
    (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
    ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
      ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def mvpolyRingHomCoeffDef_3 : Prop :=
  ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
    (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ),
    AuxNs5760 d N q → (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
    z i₀ ^ N * eval₂ f y q =
      eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
        ∏ v ∈ b.support, G v ^ b v)

def mvpolyAevalSumDef_5 : Prop :=
  ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
    (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) →
    δ.totalDegree ≤ g → 0 < g →
    (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
    ∃ Φ : FinrankSubmoduleStruct K R s ((ρ + 1) * g ^ s), ∀ D,
      Φ.space D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def auxDef_2706 : Prop :=
  cardCoeffEvalDef p K → submoduleCoeffDef_3 p K → AuxNs3370 p K → submoduleCoeffDef_4 p K →
    mvpolyAevalSumDef_5 K → auxDef_12423 p K

def auxDef_7571 : Prop := mvpolyRingHomCoeffDef_3 → submoduleCoeffDef_3 p K

def auxDef_10530 : Prop := wittCoeffDef_7 p → mvpolyRingHomCoeffDef_3 → AuxNs3370 p K

def auxDef_529 : Prop := wittCoeffDef_7 p → mvpolyRingHomCoeffDef_3 → submoduleCoeffDef_4 p K

end aux_sym_4781.aux_sym_8528
