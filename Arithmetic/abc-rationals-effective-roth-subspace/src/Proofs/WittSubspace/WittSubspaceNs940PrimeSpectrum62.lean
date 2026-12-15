import Proofs.MatrixLinear.WittSubspaceNs940MatrixLinearPred58

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField IsDedekindDomain

abbrev primeSpectrumDef_62 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section

variable {L : Type} [Field L] [NumberField L]

def IsSubmoduleAbsSubmoduleExistsPred6 (w : primeSpectrumDef_62 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)

def LiesOver2 (w : primeSpectrumDef_62 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal

def wittSubspaceDef_478 (w : primeSpectrumDef_62 L) (q : ℕ) (y : L) : ℝ :=
  (IsSubmoduleAbsSubmoduleExistsPred6 w y : ℝ) / (IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) : ℝ)

def IsSchemesCurvesExistsPred16 (w : primeSpectrumDef_62 L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1

def IsMvpolyPolyEqPred48 (w : primeSpectrumDef_62 L) (y : L) : Prop := ∀ g, IsSchemesCurvesExistsPred16 w g → g y = y

end

def mvpolyPolyDef_1324 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)

def mvpolyPolyDef_1284 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mvpolyPolyDef_1324 c x) Θ

def IsCoeffWittLtPred {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j = b.coeff j

def IsMvpolyPolyInfPlaceExistsPred10 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Arithmetic2.ArtinGaloisNs60 κ m J H ∧ aeval t H = 0

def IsMvpolyPolyPropPred150 (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν) (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n)
    (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (y : ArtinGaloisNs1088 p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, IsCoeffWittLtPred n (aeval x D * y w) (aeval x (b w))) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ =
      (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y R

def IsMvpolyPolyLogHeightNeZeroPred10 (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ)
    (bi : Option φ → ν) (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J →
    (∀ l, Height.logHeight₁ (t l) ≤ k * J) → Arithmetic2.ArtinGaloisNs60 k Q J D → (∀ f w, Arithmetic2.ArtinGaloisNs60 k
        Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes,
        (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (R : Option φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ζ => n),
        Q₀ ≠ 0 ∧ Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
            IsMvpolyPolyPropPred150 p n D (b f) (bi f) Q₀ (R f)) →
    IsMvpolyPolyInfPlaceExistsPred10 κ m J fun l => t (.inl l)

def IsWittSubspaceExistsPred280 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, IsMvpolyPolyLogHeightNeZeroPred10 σ ν ζ φ n k κ m J₀ Q

structure WittSubspaceNs1032 (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  mvpolyPolyDef_720 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  witt_subspace_eq_lem_2366 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  submoduleDef_176 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  schemes_curves_eq_lem_2522 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (witt_subspace_eq_lem_2366 f i).Monic

namespace WittSubspaceNs1032

variable {γ σ ν η ζ φ : Type} (𝒜 : WittSubspaceNs1032 γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)

def MatrixLinearNs622 : Prop :=
  ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (mvpolyPolyDef_1324 c x 𝒜.D) →
    mvpolyPolyDef_1284 c x Θ 𝒜.W = 0 →
    IsUnit (mvpolyPolyDef_1284 c x Θ (Polynomial.derivative 𝒜.W)) ∧
      ∀ f i, mvpolyPolyDef_1284 c x (mvpolyPolyDef_1284 c x Θ (𝒜.mvpolyPolyDef_720 f i)) (𝒜.witt_subspace_eq_lem_2366 f i) = 0

def IsForm (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n)
    (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (Θ : WittVector p S)
    (Y : η → S) (Z : ArtinGaloisNs1088 p ζ S) (β : S), IsUnit ((mvpolyPolyDef_1324 c x 𝒜.D).coeff 0) →
    IsCoeffWittLtPred n (mvpolyPolyDef_1284 c x Θ 𝒜.W) 0 →
    (∀ i, (mvpolyPolyDef_1324 c x 𝒜.D).coeff 0 * Y i = (mvpolyPolyDef_1284 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, IsCoeffWittLtPred n (mvpolyPolyDef_1324 c x 𝒜.D * Z i)
      (mvpolyPolyDef_1284 c x (mvpolyPolyDef_1284 c x Θ (𝒜.mvpolyPolyDef_720 f i)) (𝒜.submoduleDef_176 f i))) →
    (mvpolyPolyDef_1324 c x 𝒜.D).coeff 0 * β = (mvpolyPolyDef_1284 c x Θ (𝒜.be f)).coeff 0 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R

variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)

def IsMatrixEqPred68 (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)

def wittSubspaceDef_1030 (f : φ) (i : η) : L :=
  mvpolyPolyDef_1284 c (IsMatrixEqPred68 t L) ϑ (𝒜.y f i) / mvpolyPolyDef_1324 c (IsMatrixEqPred68 t L) 𝒜.D

def wittSubspaceDef_854 (f : φ) : L :=
  mvpolyPolyDef_1284 c (IsMatrixEqPred68 t L) ϑ (𝒜.be f) / mvpolyPolyDef_1324 c (IsMatrixEqPred68 t L) 𝒜.D

def wittSubspaceDef_142 (f : φ) (i : ζ) : L := mvpolyPolyDef_1284 c (IsMatrixEqPred68 t L) ϑ (𝒜.mvpolyPolyDef_720 f i)

def wittSubspaceDef_582 (f : φ) (i : ζ) : L :=
  mvpolyPolyDef_1284 c (IsMatrixEqPred68 t L) (𝒜.wittSubspaceDef_142 c t ϑ f i) (𝒜.submoduleDef_176 f i) /
    mvpolyPolyDef_1324 c (IsMatrixEqPred68 t L) 𝒜.D

end WittSubspaceNs1032

def IsLogHeightNatDegExistsPred : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν]
    [Fintype η] [Fintype ζ] [Fintype φ] (𝒜 : WittSubspaceNs1032 γ (σ ⊕ ν) η ζ φ) (inf_place_fld_8 k : ℕ), 0 < k →
    𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.witt_subspace_eq_lem_2366 f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J →
      (∀ g, Q * Arithmetic2.artinGaloisDef (c g) ≤ J) → 𝒜.MatrixLinearNs622 c → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
      mvpolyPolyDef_1324 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.witt_subspace_eq_lem_2366 f i).map (mvpolyPolyDef_1324 c t)).Separable) →
      M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes)
        (cls : Nat.Primes → φ) (w : Nat.Primes → primeSpectrumDef_62 L) (τ : L →+* ℂ),
        Nat.card (L ≃ₐ[ℚ] L) ≤ δ →
        (𝒜.W.map (mvpolyPolyDef_1324 c (WittSubspaceNs1032.IsMatrixEqPred68 t L))).Splits →
        (∀ f i, ((𝒜.witt_subspace_eq_lem_2366 f i).map (mvpolyPolyDef_1324 c (WittSubspaceNs1032.IsMatrixEqPred68 t L))).Splits) →
        mvpolyPolyDef_1284 c (WittSubspaceNs1032.IsMatrixEqPred68 t L) ϑ 𝒜.W = 0 →
        (∀ f, 𝒜.wittSubspaceDef_854 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) →
        ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, LiesOver2 (w q) q ∧ (∀ i, (w q).valuation L (𝒜.wittSubspaceDef_1030 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.wittSubspaceDef_582 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.schemes_curves_eq_lem_2522 (cls q) = false → δ < (q : ℕ) ∧
            ∀ i, IsMvpolyPolyEqPred48 (w q) (𝒜.wittSubspaceDef_142 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.wittSubspaceDef_1030 c t ϑ 𝒜.inf i)‖) ≤ J) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.wittSubspaceDef_582 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (wittSubspaceDef_478 (w q) q (𝒜.wittSubspaceDef_854 c t ϑ (cls q)) - 1 -
            if 𝒜.schemes_curves_eq_lem_2522 (cls q) then (C * (inf_place_fld_8 + 1) : ℝ) else 0) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝒜.wittSubspaceDef_854 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n)
            (R : φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
              R f ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) inf_place_fld_8 ∧ 𝒜.IsForm c p n f Q₀ (R f)) →
        IsMvpolyPolyInfPlaceExistsPred10 κ m J fun l => t (.inl l)

structure ArtinGaloisNs3096 (γ : Type) (s : ℕ) (Φ B : Type) where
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
  absDef_232 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrank_le_lem_280 : ∀ β, rk β ≤ s
  nat_deg_prop_of_poly_coeff_lem_2 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

namespace ArtinGaloisNs3096

variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs3096 γ s Φ B) (c : γ → ℤ)

def wittSubspaceDef_110 {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)

def MatrixLinearNs622 : Prop :=
  ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (mvpolyPolyDef_1324 c T 𝓜.dl) →
    mvpolyPolyDef_1284 c T Θ 𝓜.W = 0 →
    (∀ f, mvpolyPolyDef_1324 c T 𝓜.dl * v f = mvpolyPolyDef_1284 c T Θ (𝓜.el f)) →
    IsUnit (mvpolyPolyDef_1284 c T Θ (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, v f * v (𝓜.inv f) = 1 ∧
      mvpolyPolyDef_1284 c T (mvpolyPolyDef_1284 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.absDef_232 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mvpolyPolyDef_1324 c (𝓜.wittSubspaceDef_110 v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mvpolyPolyDef_1324 c (𝓜.wittSubspaceDef_110 v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          mvpolyPolyDef_1324 c (𝓜.wittSubspaceDef_110 v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.absDef_232 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.absDef_232 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

variable {L : Type} [Field L] [NumberField L]

def value_2 (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  mvpolyPolyDef_1284 c (fun i => (t i : L)) ϑ (𝓜.el f) / mvpolyPolyDef_1324 c (fun i => (t i : L)) 𝓜.dl

open Classical in
def IsValEqPred2 (t : Fin s → ℚ) (ϑ : L) (w : primeSpectrumDef_62 L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.value_2 c t ϑ (𝓜.fr β i)) = 1 then 0 else 1

end ArtinGaloisNs3096

def IsMvpolyPolyInfPlaceLePred6 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ArtinGaloisNs3096 γ s Φ B) (k : ℕ),
    0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J →
      (∀ g, Q * Arithmetic2.artinGaloisDef (c g) ≤ J) → 𝓜.MatrixLinearNs622 c → (∀ i, Height.logHeight₁ (t i) ≤ k * J) →
      mvpolyPolyDef_1324 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (mvpolyPolyDef_1324 c t)).Separable) →
      E ≠ 0 → Q * Arithmetic2.artinGaloisDef E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → primeSpectrumDef_62 L)
        (β : Nat.Primes → B) (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k →
        (𝓜.W.map (mvpolyPolyDef_1324 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (mvpolyPolyDef_1324 c fun i => (t i : L))).Splits) →
        mvpolyPolyDef_1284 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, LiesOver2 (w q) q ∧
          (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, IsMvpolyPolyEqPred48 (w q) (𝓜.value_2 c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (wittSubspaceDef_478 (w q) q (𝓜.value_2 c t ϑ (𝓜.absDef_232 (β q))) -
            𝓜.IsValEqPred2 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.value_2 c t ϑ (𝓜.absDef_232 βi))‖ →
        IsMvpolyPolyInfPlaceExistsPred10 κ m J t

end ExplicitBounds.WittSubspaceNs940
