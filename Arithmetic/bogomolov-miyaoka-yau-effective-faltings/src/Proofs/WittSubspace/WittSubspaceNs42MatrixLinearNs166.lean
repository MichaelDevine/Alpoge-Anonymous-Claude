module
public import Proofs.WittSubspace.CoreCoreArithmeticInj
public import Proofs.CoreArithmetic.CoreAbsSumEq
public import Proofs.MatrixLinear.CoreMvpolyPolyCoeff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev MatrixLinearNs166 (ι : Type) : Type := CoreArithmeticNs16 K fun _ : ι => n
def wittMvpolyPolyDef_6 {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : MatrixLinearNs166 K n σ →ₐ[K] MatrixLinearNs166 K n ι := ev K _ fun s => threeSiteGhzOrWittVar p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : ArtinGaloisNs1088 p β (MatrixLinearNs166 K n (α ⊕ β)) := fun l =>
  wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den * threeSiteGhzOrWittVar p _ K (.inr l) - wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) (num l)
def coeffDef_64 : MatrixLinearNs166 K n (α ⊕ β) := (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def IsMvpolyPolyNeZeroPred8 (A : MatrixLinearNs166 K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (α ⊕ β) S),
  (wittMvpolyPolyDef_6 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, wittMvpolyPolyDef_6 p K (x ∘ .inl) den * x (.inr l) = wittMvpolyPolyDef_6 p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def IsConvexMeasureLePred100 {ι κ : Type} (t : ℝ) (k : ℕ) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) : Submodule K (MatrixLinearNs166 K n ι) :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def WittCoeffStruct : Prop := ∀ {ι : Type} (c : ℕ) (CoreArithmeticNs1746 : WittVector p (MatrixLinearNs166 K n ι)), 0 < n → CoreArithmeticNs1746.coeff 0 ≠ 0 →
  (∀ j < n, CoreArithmeticNs1746.coeff j ∈ IsSubmoduleAbsLePred p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatrixLinearNs166 K n ι)), WittVector.map (algebraMap _ _) CoreArithmeticNs1746 * E = 1 → ∀ j < n,
    ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (CoreArithmeticNs1746.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def ArtinGaloisStruct92 [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  coeffDef_64 p K n (β := β) den ≠ 0 → ∃ T : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = coeffDef_64 p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ IsSubmoduleAbsLePred p _ K τ γ →
      T A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
      coeffDef_64 p K n den ^ (n * (b - t)) * T A ∈ IsConvexMeasureLePred100 p K n t b (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b + n * c * b : ℕ)
def WittMvpolyPolyStruct14 : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : CombinatoricsGraphNs4 fun _ : ι => n) (A : MatrixLinearNs166 K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ IsConvexMeasureLePred100 p K n t k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (F i)) * IsSubmoduleAbsLePred p _ K 1 b →
  D p K I A ∈ IsConvexMeasureLePred100 p K n (t - deg_ne_lem p 1 I) k (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (F i)) * IsSubmoduleAbsLePred p _ K 1 (b + c * k)
def WittMvpolyPolyStruct20 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : MatrixLinearNs166 K n ι)
  (I : CombinatoricsGraphNs4 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → deg_ne_lem p 1 I < e →
  let g := (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (g * A)} * IsSubmoduleAbsLePred p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ IsSubmoduleAbsLePred p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * IsSubmoduleAbsLePred p _ K 1 (b + c * e)
def InjStruct36 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ IsSubmoduleAbsLePred p _ K (τ ∘ e) γ → pull p K n e A ∈ IsSubmoduleAbsLePred p _ K τ γ) ∧
  (∀ I, ∃ I', deg_ne_lem p 1 I' = deg_ne_lem p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (IsPolynomialRingsExistsPred102 p _ K h) = IsPolynomialRingsExistsPred102 p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n σ)) (r' : ArtinGaloisNs1088 p κ' (MatrixLinearNs166 K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, PolynomialRingsNs1582 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (submoduleAbsDef_20 p K n k r).map (pull p K n e).toLinearMap ≤ submoduleAbsDef_20 p K n k r'
def IsMvpolyPolyLogHeightExistsPred : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatrixLinearNs166 K n ζ), 0 < n → R ∈ IsSubmoduleAbsLePred p _ K 1 k →
  ∃ R' : MatrixLinearNs166 K n (Option ζ), R' ∈ submoduleAbsDef_16 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : ArtinGaloisNs1088 p (Option ζ) S) (y : ArtinGaloisNs1088 p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def coeffDef_60 (a : α) : MatrixLinearNs166 K n (α ⊕ β) := (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure WittSubspaceStruct4 {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : MatrixLinearNs166 K n (α ⊕ β)) : Prop where
  deg : P ∈ IsSubmoduleAbsLePred p _ K 1 k
  loc : ∀ f, ∃ R ∈ IsSubmoduleAbsLePred p _ K 1 k, IsMvpolyPolyNeZeroPred8 p K n den num (P - coeffDef_60 p K n (u f) * R)
  top : ∃ (Q : MatrixLinearNs166 K n σ) (γ : ℝ) (A : MatrixLinearNs166 K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ submoduleAbsDef_16 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
    IsMvpolyPolyNeZeroPred8 p K n den num (coeffDef_64 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure SubmoduleStruct80 {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : MatrixLinearNs166 K n (α ⊕ β))
    (𝒳 : Submodule K (MatrixLinearNs166 K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ IsSubmoduleAbsLePred p _ K τ γ → 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p _ K 1 k', coeffDef_60 p K n (u f) ^ a * B ∈ IsSubmoduleAbsLePred p _ K 1 k' ∧
    coeffDef_64 p K n den ^ E * (X - coeffDef_60 p K n (u f) ^ a * B) ∈ submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    coeffDef_64 p K n den ^ E * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ submoduleAbsDef_20 p K n k' (rel p K n den num)) * IsSubmoduleAbsLePred p _ K 1 k'
end

def IsWittMvpolyPolyExistsPred : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatrixLinearNs166 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    coeffDef_64 p K n (β := β) den ≠ 0 → WittSubspaceStruct4 p K n den num e u k P → ∃ 𝒳, SubmoduleStruct80 p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def WittSubspaceNs344 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → ArtinGaloisNs60 k Q J den → (∀ l, ArtinGaloisNs60 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, artinGaloisDef (z (.inl (u f))) / J → M ≠ 0 → artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) τ γ,
        WittSubspaceStruct4 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ ArtinGaloisNs60 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def PolynomialRingsNs54 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    ArtinGaloisStruct92 p K n den num) ∧ WittMvpolyPolyStruct14 p K n ∧ WittMvpolyPolyStruct20 p K n ∧ InjStruct36 p K n ∧ IsMvpolyPolyLogHeightExistsPred p K n
def IsWittSubspaceEqPred1146 : Prop := PolynomialRingsNs54 → IsWittMvpolyPolyExistsPred
def IsWittSubspaceEqPred1308 : Prop := IsCardExistsPred32 → MatrixDetLogStruct6 → PolynomialRingsNs54 → IsWittMvpolyPolyExistsPred → WittSubspaceNs344
def IsWittSubspaceEqPred1156 : Prop := PolynomialRingsNs54 → WittSubspaceNs344 → MatrixLinearNs1980

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
