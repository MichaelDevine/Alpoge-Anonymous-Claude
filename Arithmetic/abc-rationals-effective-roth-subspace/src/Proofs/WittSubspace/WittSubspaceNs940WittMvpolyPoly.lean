import Proofs.WittSubspace.WittSubspaceNs940PrimeSpectrum62
import Proofs.CoreArithmetic.ExplicitBoundsAbsSumEq

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev WittMvpolyPolyStruct12 (ι : Type) : Type := CoreArithmeticNs16 K fun _ : ι => n

def wittMvpolyPolyDef_6 {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
  eval₂Hom (WittVector.map (algebraMap K S)) x

def matrixLinearDef_40 {σ ι : Type} (e : σ → ι) : WittMvpolyPolyStruct12 K n σ →ₐ[K] WittMvpolyPolyStruct12 K n ι :=
  ev K _ fun s => threeSiteGhzOrWittVar p _ K (e s)

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittSubspaceDef_40 : ArtinGaloisNs1088 p β (WittMvpolyPolyStruct12 K n (α ⊕ β)) := fun l =>
  wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den * threeSiteGhzOrWittVar p _ K (.inr l) -
    wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)

def coeffDef_18 : WittMvpolyPolyStruct12 K n (α ⊕ β) :=
  (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)

def SubmoduleCoeffStruct4 (A : WittMvpolyPolyStruct12 K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (α ⊕ β) S),
    (wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
    (∀ l, wittMvpolyPolyDef_6 p K (x ∘ .inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ .inl) (num l)) →
    ev K _ x A = 0

def submoduleDef_168 {ι κ : Type} (t : ℝ) (k : ℕ) (r : ArtinGaloisNs1088 p κ (WittMvpolyPolyStruct12 K n ι)) :
    Submodule K (WittMvpolyPolyStruct12 K n ι) :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k).map
    (ev K (fun _ : κ => n) r).toLinearMap

def ArtinGaloisStruct92 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
    coeffDef_18 p K n (β := β) den ≠ 0 →
    ∃ T : WittMvpolyPolyStruct12 K n (α ⊕ β) →ₗ[K] WittMvpolyPolyStruct12 K n (α ⊕ β),
      (∀ N A, T (matrixLinearDef_40 p K n .inl N * A) = matrixLinearDef_40 p K n .inl N * T A) ∧
      T 1 = coeffDef_18 p K n den ^ (n * t) ∧
      (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
        A ∈ IsSubmoduleAbsLePred p _ K τ γ → T A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
      ∀ (b : ℕ) A, t ≤ b → A ∈ IsSubmoduleAbsLePred p _ K 1 b → SubmoduleCoeffStruct4 p K n den num A →
        coeffDef_18 p K n den ^ (n * (b - t)) * T A ∈
          submoduleDef_168 p K n t b (wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b + n * c * b : ℕ)

def WittMvpolyPolyStruct14 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ) (I : CombinatoricsGraphNs4 fun _ : ι => n) (A : WittMvpolyPolyStruct12 K n ι), (∀ i, (F i).totalDegree ≤ c) →
    A ∈ submoduleDef_168 p K n t k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (F i)) * IsSubmoduleAbsLePred p _ K 1 b →
    D p K I A ∈ submoduleDef_168 p K n (t - deg_ne_lem p 1 I) k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (F i)) *
      IsSubmoduleAbsLePred p _ K 1 (b + c * k)

def WittMvpolyPolyStruct16 : Prop :=
  ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : WittMvpolyPolyStruct12 K n ι)
    (I : CombinatoricsGraphNs4 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → deg_ne_lem p 1 I < e →
    let g := (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) F).coeff 0 ^ p ^ (n - 1)
    g ^ e * D p K I A ∈
        Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (g * A)} *
          IsSubmoduleAbsLePred p _ K 1 (c * e : ℕ) ∧
      ∀ (a : ℕ) (b : ℝ), A ∈ IsSubmoduleAbsLePred p _ K 1 b →
        D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * IsSubmoduleAbsLePred p _ K 1 (b + c * e)

def InjStruct38 : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
    (∀ (τ : ι → ℝ) γ A, A ∈ IsSubmoduleAbsLePred p _ K (τ ∘ e) γ → matrixLinearDef_40 p K n e A ∈ IsSubmoduleAbsLePred p _ K τ γ) ∧
    (∀ I, ∃ I', deg_ne_lem p 1 I' = deg_ne_lem p 1 I ∧
      ∀ A, matrixLinearDef_40 p K n e (D p K I A) = D p K I' (matrixLinearDef_40 p K n e A)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) A,
      ev K _ x (matrixLinearDef_40 p K n e A) = ev K _ (x ∘ e) A) ∧
    (∀ h, matrixLinearDef_40 p K n e (IsPolynomialRingsExistsPred102 p _ K h) = IsPolynomialRingsExistsPred102 p _ K (rename e h)) ∧
    ∀ {κ κ' : Type} (e' : κ → κ') (r : ArtinGaloisNs1088 p κ (WittMvpolyPolyStruct12 K n σ))
      (r' : ArtinGaloisNs1088 p κ' (WittMvpolyPolyStruct12 K n ι)) (k : ℕ), Function.Injective e' →
      (∀ i, IsCoeffWittLtPred n (WittVector.map (matrixLinearDef_40 p K n e).toRingHom (r i)) (r' (e' i))) →
      (Arithmetic2.submoduleAbsDef_20 p K n k r).map (matrixLinearDef_40 p K n e).toLinearMap ≤ Arithmetic2.submoduleAbsDef_20 p K n k r'

def IsMvpolyPolyExistsPred64 : Prop :=
  ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : WittMvpolyPolyStruct12 K n ζ), 0 < n → R ∈ IsSubmoduleAbsLePred p _ K 1 k →
    ∃ R' : WittMvpolyPolyStruct12 K n (Option ζ), R' ∈ submoduleAbsDef_16 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
      ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S),
        (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def coeffDef_4 (a : α) : WittMvpolyPolyStruct12 K n (α ⊕ β) :=
  (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)

structure WittSubspaceStruct120 {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ)
    (P : WittMvpolyPolyStruct12 K n (α ⊕ β)) : Prop where
  deg : P ∈ IsSubmoduleAbsLePred p _ K 1 k
  loc : ∀ f, ∃ R ∈ IsSubmoduleAbsLePred p _ K 1 k,
    SubmoduleCoeffStruct4 p K n den num (P - coeffDef_4 p K n (u f) * R)
  top : ∃ (Q : WittMvpolyPolyStruct12 K n σ) (γ : ℝ) (A : WittMvpolyPolyStruct12 K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧
    Q ∈ submoduleAbsDef_16 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
    SubmoduleCoeffStruct4 p K n den num (coeffDef_18 p K n den ^ j *
      matrixLinearDef_40 p K n (fun s => .inl (e s)) Q - matrixLinearDef_40 p K n .inl A * P)

structure SubmoduleStruct70 {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ)
    (P : WittMvpolyPolyStruct12 K n (α ⊕ β)) (𝒳 : Submodule K (WittMvpolyPolyStruct12 K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ →
    P ∈ IsSubmoduleAbsLePred p _ K τ γ → 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p _ K 1 k', coeffDef_4 p K n (u f) ^ a * B ∈ IsSubmoduleAbsLePred p _ K 1 k' ∧
    coeffDef_18 p K n den ^ E * (X - coeffDef_4 p K n (u f) ^ a * B) ∈
      Arithmetic2.submoduleAbsDef_20 p K n k' (wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    coeffDef_18 p K n den ^ E * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k' (wittSubspaceDef_40 p K n den num)) * IsSubmoduleAbsLePred p _ K 1 k'

end

def IsWittMvpolyPolyExistsPred56 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β]
      [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
      (P : WittMvpolyPolyStruct12 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e →
      den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
      coeffDef_18 p K n (β := β) den ≠ 0 → WittSubspaceStruct120 p K n den num e u k P →
      ∃ 𝒳, SubmoduleStruct70 p K n den num e u a t κ E k' P 𝒳

abbrev wittMvpolyPolyDef_56 (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) :
    MvPolynomial α (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :=
  MvPolynomial.map (Int.castRingHom _) F

def IsMvpolyPolyInjExistsPred14 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ)
      (num : β → MvPolynomial α ℤ) (e : σ → α) (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → Function.Injective e →
      (∀ l, Arithmetic2.artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → Arithmetic2.ArtinGaloisNs60 k Q J den → (∀ l,
          Arithmetic2.ArtinGaloisNs60 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) →
      Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, Arithmetic2.artinGaloisDef (z (.inl (u f))) / J → M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) τ γ,
        WittSubspaceStruct120 p (MatrixLinearNs370.AlgClosureLoc6 p) n (wittMvpolyPolyDef_56 p den) (fun l => wittMvpolyPolyDef_56 p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Arithmetic2.ArtinGaloisNs60 κ m J H ∧
        eval (fun s => z (.inl (e s))) H = 0

def IsWittMvpolyPolyEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), ArtinGaloisStruct92 p K n den num) ∧
    WittMvpolyPolyStruct14 p K n ∧ WittMvpolyPolyStruct16 p K n ∧ InjStruct38 p K n ∧ IsMvpolyPolyExistsPred64 p K n

def IsWittSubspaceEqPred352 : Prop :=
  Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32 → MatrixDetLogStruct6 → IsWittMvpolyPolyEqPred → IsWittMvpolyPolyExistsPred56 → IsMvpolyPolyInjExistsPred14

def IsWittSubspaceEqPred326 : Prop := IsWittMvpolyPolyEqPred → IsMvpolyPolyInjExistsPred14 → IsWittSubspaceExistsPred280

end ExplicitBounds.WittSubspaceNs940
