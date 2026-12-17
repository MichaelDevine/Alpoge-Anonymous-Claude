module
public import Proofs.General.Card12
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField IsDedekindDomain

abbrev aux_sym_7730 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def aux_sym_61 (w : aux_sym_7730 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : aux_sym_7730 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def aux_sym_7136 (w : aux_sym_7730 L) (q : ℕ) (y : L) : ℝ := (aux_sym_61 w y : ℝ) / (aux_sym_61 w (q : L) : ℝ)
def auxDef_11916 (w : aux_sym_7730 L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def AuxNs4222 (w : aux_sym_7730 L) (y : L) : Prop := ∀ g, auxDef_11916 w g → g y = y
end

def aux_sym_3563 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def aux_sym_7206 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (aux_sym_3563 c x) Θ
def AuxNs4661 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def AuxNs297 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ AuxNs296 κ m J H ∧ aeval t H = 0

def mvpolyPrimeCoeffDef (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S) (y : aux_sym_3628 p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, AuxNs4661 n (aeval x D * y w) (aeval x (b w))) →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ y R
def mvpolyPrimeLogDef_11 (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → AuxNs296 k Q J D → (∀ f w, AuxNs296 k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → aux_sym_17 M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : Option φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDef_45 p _ _ 1 k ∧ mvpolyPrimeCoeffDef p n D (b f) (bi f) Q₀ (R f)) →
    AuxNs297 κ m J fun l => t (.inl l)
def aux_sym_7729 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, mvpolyPrimeLogDef_11 σ ν ζ φ n k κ m J₀ Q

structure aux_sym_9507 (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_5344 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_7331 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_5578 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  aux_sym_6848 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (aux_sym_7331 f i).Monic
namespace aux_sym_9507
variable {γ σ ν η ζ φ : Type} (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def AuxNs1608 : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (aux_sym_3563 c x 𝒜.D) → aux_sym_7206 c x Θ 𝒜.W = 0 →
  IsUnit (aux_sym_7206 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, aux_sym_7206 c x (aux_sym_7206 c x Θ (𝒜.aux_sym_5344 f i)) (𝒜.aux_sym_7331 f i) = 0
def AuxNs781 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n)
    (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : aux_sym_3628 p ζ S) (β : S), IsUnit ((aux_sym_3563 c x 𝒜.D).coeff 0) → AuxNs4661 n (aux_sym_7206 c x Θ 𝒜.W) 0 →
    (∀ i, (aux_sym_3563 c x 𝒜.D).coeff 0 * Y i = (aux_sym_7206 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, AuxNs4661 n (aux_sym_3563 c x 𝒜.D * Z i) (aux_sym_7206 c x (aux_sym_7206 c x Θ (𝒜.aux_sym_5344 f i)) (𝒜.aux_sym_5578 f i))) →
    (aux_sym_3563 c x 𝒜.D).coeff 0 * β = (aux_sym_7206 c x Θ (𝒜.be f)).coeff 0 →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def aux_sym_283 (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def aux_sym_5721 (f : φ) (i : η) : L := aux_sym_7206 c (aux_sym_283 t L) ϑ (𝒜.y f i) / aux_sym_3563 c (aux_sym_283 t L) 𝒜.D
def aux_decl_460 (f : φ) : L := aux_sym_7206 c (aux_sym_283 t L) ϑ (𝒜.be f) / aux_sym_3563 c (aux_sym_283 t L) 𝒜.D
def aux_sym_1878 (f : φ) (i : ζ) : L := aux_sym_7206 c (aux_sym_283 t L) ϑ (𝒜.aux_sym_5344 f i)
def aux_sym_529 (f : φ) (i : ζ) : L := aux_sym_7206 c (aux_sym_283 t L) (𝒜.aux_sym_1878 c t ϑ f i) (𝒜.aux_sym_5578 f i) / aux_sym_3563 c (aux_sym_283 t L) 𝒜.D
end aux_sym_9507
def galoisNumberFieldPolyDef_9 : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (aux_sym_6518 k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.aux_sym_7331 f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * aux_sym_17 (c g) ≤ J) → 𝒜.AuxNs1608 c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → aux_sym_3563 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.aux_sym_7331 f i).map (aux_sym_3563 c t)).Separable) →
      M ≠ 0 → aux_sym_17 M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → aux_sym_7730 L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L))).Splits →
        (∀ f i, ((𝒜.aux_sym_7331 f i).map (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L))).Splits) → aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.aux_decl_460 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.aux_sym_5721 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.aux_sym_529 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.aux_sym_6848 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, AuxNs4222 (w q) (𝒜.aux_sym_1878 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.aux_sym_5721 c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.aux_sym_529 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (aux_sym_7136 (w q) q (𝒜.aux_decl_460 c t ϑ (cls q)) - 1 - if 𝒜.aux_sym_6848 (cls q) then (C * (aux_sym_6518 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDef_45 p _ _ 1 k ∧
              R f ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) aux_sym_6518 ∧ 𝒜.AuxNs781 c p n f Q₀ (R f)) →
        AuxNs297 κ m J fun l => t (.inl l)

structure AuxNs400 (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  aux_sym_4184 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  aux_sym_8621 : ∀ β, rk β ≤ s
  aux_sym_10494 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace AuxNs400
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def AuxNs1608 : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (aux_sym_3563 c T 𝓜.dl) →
  aux_sym_7206 c T Θ 𝓜.W = 0 → (∀ f, aux_sym_3563 c T 𝓜.dl * v f = aux_sym_7206 c T Θ (𝓜.el f)) →
  IsUnit (aux_sym_7206 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ aux_sym_7206 c T (aux_sym_7206 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.aux_sym_4184 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, aux_sym_3563 c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * aux_sym_3563 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * aux_sym_3563 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.aux_sym_4184 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.aux_sym_4184 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  aux_sym_7206 c (fun i => (t i : L)) ϑ (𝓜.el f) / aux_sym_3563 c (fun i => (t i : L)) 𝓜.dl
open Classical in
def aux_decl_401 (t : Fin s → ℚ) (ϑ : L) (w : aux_sym_7730 L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end AuxNs400
def complexDef_624 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * aux_sym_17 (c g) ≤ J) → 𝓜.AuxNs1608 c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → aux_sym_3563 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (aux_sym_3563 c t)).Separable) →
      E ≠ 0 → Q * aux_sym_17 E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → aux_sym_7730 L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (aux_sym_3563 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (aux_sym_3563 c fun i => (t i : L))).Splits) → aux_sym_7206 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, AuxNs4222 (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (aux_sym_7136 (w q) q (𝓜.val c t ϑ (𝓜.aux_sym_4184 (β q))) - 𝓜.aux_decl_401 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.aux_sym_4184 βi))‖ →
        AuxNs297 κ m J t

end aux_sym_5167.aux_sym_10678.Core
