module
public import Proofs.WittSubspace.VAbelianHeights36
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166
public import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def WittSubspaceNs468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatrixLinearNs166 K n (α ⊕ β)), 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k ∧ 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k, coeffDef_64 p K n den ^ E * (Q - coeffDef_60 p K n u ^ a * B) ∈
      submoduleAbsDef_20 p K n k (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      coeffDef_64 p K n den ^ E * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ submoduleAbsDef_20 p K n k (rel p K n den num)) * IsSubmoduleAbsLePred p _ K 1 k

def AbelianHeightsStateNs (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatrixLinearNs166 K n (α ⊕ β)) (A : Fin m → MatrixLinearNs166 K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ IsSubmoduleAbsLePred p _ K τ γ ∧ P i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ R i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      IsMvpolyPolyNeZeroPred8 p K n den num (P i - coeffDef_60 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    IsMvpolyPolyNeZeroPred8 p K n den num (coeffDef_64 p K n den * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def IsWittMvpolyPolyExistsPred38 : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → coeffDef_64 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  AbelianHeightsStateNs p K n den num e u τ γ κ k → WittSubspaceNs468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure PolynomialRingsNs2298 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : discrLogAbsDef_6 F ≤ ρ * J
  small : ∀ g, logHeightFinrankDef_2 (c g) ≤ ρ * J
  size : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k
  artin_galois_ne_zero_of_matrix_det_lem : abelianHeightsDef_36 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, abelianHeightsDef_36 c (z ∘ .inl) den * z (.inr l) = abelianHeightsDef_36 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ artinGaloisDef M ≤ k * J

def CoreArithmeticNs596 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, logHeightFinrankDef_2 (H.coeff a) ≤ r) ∧ eval y H = 0

def WittSubspaceNs1034 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyFinrankExistsPred106 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    PolynomialRingsNs2298 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ artinGaloisDef (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      AbelianHeightsStateNs p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def IsMvpolyPolyFinrankExistsPred32 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    discrLogAbsDef_6 F ≤ ρ * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def IsSubmodulePrimeExistsPred4 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (MatrixLinearNs166 K n ι)) (g : MatrixLinearNs166 K n ι) (h ℓ t w v : Fin d → MatrixLinearNs166 K n ι), g ∈ IsSubmoduleAbsLePred p _ K 1 c →
  (∀ i, h i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ ℓ i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ t i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ w i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ v i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → MatrixLinearNs166 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * IsSubmoduleAbsLePred p _ K 1 k

def IsFinrankMatrixDetExistsPred2 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, logHeightFinrankDef_2 (y i) ≤ Y) → L + Y + C * discrLogAbsDef_6 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discrLogAbsDef_6 F ∧
      logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w

def MvpolyPolyCoeffStruct58 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, logHeightFinrankDef_2 (c g) ≤ L) →
    (∀ a, logHeightFinrankDef_2 ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, logHeightFinrankDef_2 (x l) ≤ L) → logHeightFinrankDef_2 (abelianHeightsDef_36 c x f) ≤ N * L

def WittSubspaceNs124 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * discrLogAbsDef_6 F

def IsFinrankExistsPred36 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHeightFinrankDef_2 y ≤ artinGaloisDef m + C * discrLogAbsDef_6 F

def FinrankLogSumStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ logHeightFinrankDef_2 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def InfPlaceFinrankLogStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ discrLogAbsDef_6 F ∧ ∀ x y : 𝓞 F,
  logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y ∧ logHeightFinrankDef_2 (x + y) ≤ max (logHeightFinrankDef_2 x) (logHeightFinrankDef_2 y) + 1 ∧ logHeightFinrankDef_2 (-x) = logHeightFinrankDef_2 x ∧ 0 ≤ logHeightFinrankDef_2 x ∧
  (y ≠ 0 → logHeightFinrankDef_2 x ≤ logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * logHeightFinrankDef_2 y) ∧ ht (x : F) ≤ logHeightFinrankDef_2 x ∧
  artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * logHeightFinrankDef_2 x ∧
  (x ≠ 0 → artinGaloisDef (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n

def InfPlaceIdealNormIdealStruct16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discrLogAbsDef_6 F) * t w

abbrev MvpolyPolyAbsStruct (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvpolyPolyAbsDef_8 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (MvpolyPolyAbsStruct α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def ArtinGaloisNs2402 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, WittSubspaceNs468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : ArtinGaloisNs1088 p (MvpolyPolyAbsStruct α β μ × Fin d) K,
      (∀ Q ∈ null (ι := MvpolyPolyAbsStruct α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) K (l, q.2))
          (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def WittSubspaceNs50 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discrLogAbsDef_6 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHeightFinrankDef_2 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHeightFinrankDef_2 (w f s i) ≤ ν) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν' ∧ logHeightFinrankDef_2 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHeightFinrankDef_2 U ≤ N * J ∧ M ≠ 0 ∧
      logHeightFinrankDef_2 M ≤ N * discrLogAbsDef_6 F ∧ logHeightFinrankDef_2 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infPlaceFinPlaceDef_2 β a b ≤ artinGaloisDef (Algebra.norm ℤ U) + N * discrLogAbsDef_6 F

abbrev WittSubspaceNs64 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev WittSubspaceStruct6 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def WittSubspaceNs64.mvpolyPolyDerivDef_4 {ι φ : Type} (f : φ) (s : Bool) : WittSubspaceNs64 ι φ := .inr (.inl (f, if s then 1 else 0))
def WittSubspaceNs64.wittSubspaceDef_16 {σ ν φ : Type} (o : Option σ) : WittSubspaceNs64 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def wittSubspaceDef_682 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : WittSubspaceNs64 ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def CoreArithmeticNs3336 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (num : WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R),
    (IsUnit (abelianHeightsDef_36 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → mvpolyPolyDef_1352 c t Θ 𝒜.W = 0 →
      let D := abelianHeightsDef_36 c t 𝒜.D
      let β := fun f => mvpolyPolyDef_1352 c t Θ (𝒜.β f)
      (IsUnit (abelianHeightsDef_36 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (wittSubspaceDef_682 A x D β 2 true)) ∧
      abelianHeightsDef_36 c' x den * x (.inl none) ^ e * ∏ f, β f =
        abelianHeightsDef_36 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * wittSubspaceDef_682 A x D β 2 true ∧
      (IsUnit (abelianHeightsDef_36 c' x den) → ∀ w : WittSubspaceStruct6 ζ φ → R, (∀ l, abelianHeightsDef_36 c' x den * w l = abelianHeightsDef_36 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) * mvpolyPolyDef_1352 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * wittSubspaceDef_682 A x D β 2 true =
          x (.inr (.inr 0)) * (wittSubspaceDef_682 A x D β 3 false + w none * wittSubspaceDef_682 A x D β 2 true))

def IsNatDegExistsPred6 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : CombinatoricsGraphNs30 γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, CoreArithmeticNs3336 𝒜 A e den cof num

def ArtinGaloisHomogenizeNs : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → CoreArithmeticNs3336 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n σ) (R : Fin m → φ → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n ζ)
      (h : MvPolynomial σ (MatrixLinearNs370.AlgClosureLoc6 p)), h ≠ 0 → h.totalDegree ≤ e → IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ 𝒜.PolynomialRingsNs232 p n c f (Q i) (R i f)) →
    ∀ (τ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', AbelianHeightsStateNs p _ n (specialize c' den) (fun l => specialize c' (num l)) WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def IsWittSubspaceEqPred36 : Prop := InfPlaceFinrankLogStruct4 → IsWittSubspaceExistsPred298 → IsMvpolyPolyFinrankExistsPred32
def IsWittSubspaceEqPred422 : Prop := PolynomialRingsNs54 → IsSubmodulePrimeExistsPred4 → ArtinGaloisNs2402
def IsWittSubspaceEqPred1032 : Prop :=
  InfPlaceFinrankLogStruct4 → IsMvpolyPolyFinrankExistsPred32 → ArtinGaloisNs2402 → IsFinrankMatrixDetExistsPred2 → MvpolyPolyCoeffStruct58 → WittSubspaceNs124 → WittSubspaceNs1034
def IsWittSubspaceEqPred476 : Prop := PolynomialRingsNs54 → IsWittMvpolyPolyExistsPred38
def IsWittSubspaceEqPred446 : Prop := InfPlaceFinrankLogStruct4 → IsWittMvpolyPolyExistsPred38 → MvpolyPolyCoeffStruct58 → WittSubspaceNs1034 → IsMvpolyPolyFinrankExistsPred106
def IsWittSubspaceEqPred1332 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceNs124 → IsFinrankExistsPred36 → FinrankLogSumStruct → WittSubspaceNs50
def IsWittSubspaceEqPred906 : Prop := PolynomialRingsNs54 → MvpolyPolyCoeffStruct58 → ArtinGaloisHomogenizeNs
def IsWittSubspaceEqPred830 : Prop := InfPlaceFinrankLogStruct4 → IsMvpolyPolyFinrankExistsPred106 → WittSubspaceNs50 → IsNatDegExistsPred6 → ArtinGaloisHomogenizeNs → FinrankLogSumStruct →
  MvpolyPolyCoeffStruct58 → IsMvpolyPolyIdealLtPred2 (· = 1)
def IsWittSubspaceEqPred270 : Prop := InfPlaceFinrankLogStruct4 → (InfPlaceIdealNormIdealStruct16 → WittSubspaceNs124) ∧ MvpolyPolyCoeffStruct58 ∧ FinrankLogSumStruct
def IsWittSubspaceEqPred850 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceWeightNs10.Core.MatrixDetCardStruct → IsFinrankExistsPred36 ∧ IsFinrankMatrixDetExistsPred2

theorem witt_subspace_prop_lem_194 (core_arithmetic_eq_lem_14920 : PolynomialRingsNs54) (main : IsWittSubspaceEqPred476) (lattice : WittSubspaceWeightNs10.Core.MatrixDetCardStruct) (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4)
    (h_step_hyp_14374 : InfPlaceIdealNormIdealStruct16) (integers : IsWittSubspaceEqPred270) (val_fld_1182 : IsWittSubspaceEqPred850) (wide : IsWittSubspaceEqPred36)
    (core_arithmetic_eq_lem_18102 : IsSubmodulePrimeExistsPred4) (algebra : IsWittSubspaceEqPred422) (core_arithmetic_prop_lem_2590 : IsWittSubspaceEqPred1032) (computable_eq_lem_998 : IsWittSubspaceEqPred446) (merge : IsWittSubspaceEqPred1332)
    (mvpolyPolyDef_368 : IsNatDegExistsPred6) (input : IsWittSubspaceEqPred906) (norm_sum_exists_of_diff_on_diff_lem : IsWittSubspaceEqPred830) : IsArtinGaloisEqPred2130 := fun abelian_heights_prop_lem_146 =>
  let ⟨finrank_lt_lem_48, bound, denominator⟩ := integers witt_subspace_eq_of_mvpoly_poly_lem_350
  let ⟨residue, short⟩ := val_fld_1182 witt_subspace_eq_of_mvpoly_poly_lem_350 lattice
  norm_sum_exists_of_diff_on_diff_lem witt_subspace_eq_of_mvpoly_poly_lem_350 (computable_eq_lem_998 witt_subspace_eq_of_mvpoly_poly_lem_350 (main core_arithmetic_eq_lem_14920) bound
      (core_arithmetic_prop_lem_2590 witt_subspace_eq_of_mvpoly_poly_lem_350 (wide witt_subspace_eq_of_mvpoly_poly_lem_350 abelian_heights_prop_lem_146) (algebra core_arithmetic_eq_lem_14920 core_arithmetic_eq_lem_18102) short bound (finrank_lt_lem_48 h_step_hyp_14374)))
    (merge witt_subspace_eq_of_mvpoly_poly_lem_350 (finrank_lt_lem_48 h_step_hyp_14374) residue denominator) mvpolyPolyDef_368 (input core_arithmetic_eq_lem_14920 bound) denominator bound

end Arithmetic2.V.WittSubspaceNs60
