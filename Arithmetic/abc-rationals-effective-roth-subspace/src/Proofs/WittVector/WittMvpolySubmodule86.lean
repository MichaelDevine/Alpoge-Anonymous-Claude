import Proofs.WittVector.WittGaloisNumberField3
import Proofs.Matrix.MatrixDetCard3

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev auxDef_4972 (ι : Type) : Type := AuxStruct4 K fun _ : ι => n

def wittMvpolyRingHomDef {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
  eval₂Hom (WittVector.map (algebraMap K S)) x

def aux_decl_258 {σ ι : Type} (e : σ → ι) : auxDef_4972 K n σ →ₐ[K] auxDef_4972 K n ι :=
  ev K _ fun s => aux_sym_3790 p _ K (e s)

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def auxDef_402 : aux_sym_3628 p β (auxDef_4972 K n (α ⊕ β)) := fun l =>
  wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den * aux_sym_3790 p _ K (.inr l) -
    wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) (num l)

def coeffDef_10 : auxDef_4972 K n (α ⊕ β) :=
  (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)

def coeffDef_44 (A : auxDef_4972 K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : aux_sym_3628 p (α ⊕ β) S),
    (wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0 ≠ 0 →
    (∀ l, wittMvpolyRingHomDef p K (x ∘ .inl) den * x (.inr l) = wittMvpolyRingHomDef p K (x ∘ .inl) (num l)) →
    ev K _ x A = 0

def submoduleDef_73 {ι κ : Type} (t : ℝ) (k : ℕ) (r : aux_sym_3628 p κ (auxDef_4972 K n ι)) :
    Submodule K (auxDef_4972 K n ι) :=
  (submoduleDef_52 p (fun _ : κ => n) K 1 t ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k).map
    (ev K (fun _ : κ => n) r).toLinearMap

def auxDef_1888 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
    coeffDef_10 p K n (β := β) den ≠ 0 →
    ∃ T : auxDef_4972 K n (α ⊕ β) →ₗ[K] auxDef_4972 K n (α ⊕ β),
      (∀ N A, T (aux_decl_258 p K n .inl N * A) = aux_decl_258 p K n .inl N * T A) ∧
      T 1 = coeffDef_10 p K n den ^ (n * t) ∧
      (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
        A ∈ submoduleDef_45 p _ K τ γ → T A ∈ submoduleDef_45 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
      ∀ (b : ℕ) A, t ≤ b → A ∈ submoduleDef_45 p _ K 1 b → coeffDef_44 p K n den num A →
        coeffDef_10 p K n den ^ (n * (b - t)) * T A ∈
          submoduleDef_73 p K n t b (auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 (b + n * c * b : ℕ)

def wittMvpolyDef_5 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ) (I : aux_sym_87 fun _ : ι => n) (A : auxDef_4972 K n ι), (∀ i, (F i).totalDegree ≤ c) →
    A ∈ submoduleDef_73 p K n t k (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) (F i)) * submoduleDef_45 p _ K 1 b →
    D p K I A ∈ submoduleDef_73 p K n (t - aux_sym_377 p 1 I) k (fun i => wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) (F i)) *
      submoduleDef_45 p _ K 1 (b + c * k)

def wittMvpolySubmoduleDef_9 : Prop :=
  ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : auxDef_4972 K n ι)
    (I : aux_sym_87 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → aux_sym_377 p 1 I < e →
    let g := (wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) F).coeff 0 ^ p ^ (n - 1)
    g ^ e * D p K I A ∈
        Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ aux_sym_377 p 1 I ∧ x = D p K I' (g * A)} *
          submoduleDef_45 p _ K 1 (c * e : ℕ) ∧
      ∀ (a : ℕ) (b : ℝ), A ∈ submoduleDef_45 p _ K 1 b →
        D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * submoduleDef_45 p _ K 1 (b + c * e)

def wittDef_13 : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
    (∀ (τ : ι → ℝ) γ A, A ∈ submoduleDef_45 p _ K (τ ∘ e) γ → aux_decl_258 p K n e A ∈ submoduleDef_45 p _ K τ γ) ∧
    (∀ I, ∃ I', aux_sym_377 p 1 I' = aux_sym_377 p 1 I ∧
      ∀ A, aux_decl_258 p K n e (D p K I A) = D p K I' (aux_decl_258 p K n e A)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) A,
      ev K _ x (aux_decl_258 p K n e A) = ev K _ (x ∘ e) A) ∧
    (∀ h, aux_decl_258 p K n e (aux_sym_2528 p _ K h) = aux_sym_2528 p _ K (rename e h)) ∧
    ∀ {κ κ' : Type} (e' : κ → κ') (r : aux_sym_3628 p κ (auxDef_4972 K n σ))
      (r' : aux_sym_3628 p κ' (auxDef_4972 K n ι)) (k : ℕ), Function.Injective e' →
      (∀ i, wittCoeffDef_15 n (WittVector.map (aux_decl_258 p K n e).toRingHom (r i)) (r' (e' i))) →
      (aux_sym_5167.aux_sym_8787 p K n k r).map (aux_decl_258 p K n e).toLinearMap ≤ aux_sym_5167.aux_sym_8787 p K n k r'

def auxDef_2661 : Prop :=
  ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : auxDef_4972 K n ζ), 0 < n → R ∈ submoduleDef_45 p _ K 1 k →
    ∃ R' : auxDef_4972 K n (Option ζ), R' ∈ submoduleDef_85 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
      ∀ (S : Type) [Field S] [Algebra K S] (x : aux_sym_3628 p (Option ζ) S) (y : aux_sym_3628 p ζ S),
        (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def coeffDef_7 (a : α) : auxDef_4972 K n (α ⊕ β) :=
  (aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)

structure AuxStruct142 {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ)
    (P : auxDef_4972 K n (α ⊕ β)) : Prop where
  deg : P ∈ submoduleDef_45 p _ K 1 k
  loc : ∀ f, ∃ R ∈ submoduleDef_45 p _ K 1 k,
    coeffDef_44 p K n den num (P - coeffDef_7 p K n (u f) * R)
  top : ∃ (Q : auxDef_4972 K n σ) (γ : ℝ) (A : auxDef_4972 K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧
    Q ∈ submoduleDef_85 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ submoduleDef_45 p _ K 1 k ∧
    coeffDef_44 p K n den num (coeffDef_10 p K n den ^ j *
      aux_decl_258 p K n (fun s => .inl (e s)) Q - aux_decl_258 p K n .inl A * P)

structure MvpolySubmoduleStruct {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ)
    (P : auxDef_4972 K n (α ⊕ β)) (𝒳 : Submodule K (auxDef_4972 K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ submoduleDef_45 p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ →
    P ∈ submoduleDef_45 p _ K τ γ → 𝒳 ≤ submoduleDef_45 p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ submoduleDef_45 p _ K 1 k', coeffDef_7 p K n (u f) ^ a * B ∈ submoduleDef_45 p _ K 1 k' ∧
    coeffDef_10 p K n den ^ E * (X - coeffDef_7 p K n (u f) ^ a * B) ∈
      aux_sym_5167.aux_sym_8787 p K n k' (auxDef_402 p K n den num) * submoduleDef_45 p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    coeffDef_10 p K n den ^ E * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ aux_sym_5167.aux_sym_8787 p K n k' (auxDef_402 p K n den num)) * submoduleDef_45 p _ K 1 k'

end

def wittMvpolyPrimeDef_49 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β]
      [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
      (P : auxDef_4972 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e →
      den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
      coeffDef_10 p K n (β := β) den ≠ 0 → AuxStruct142 p K n den num e u k P →
      ∃ 𝒳, MvpolySubmoduleStruct p K n den num e u a t κ E k' P 𝒳

abbrev wittMvpolyPrimeDef_42 (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) :
    MvPolynomial α (WittVector p (aux_sym_1256.aux_sym_7932 p)) :=
  MvPolynomial.map (Int.castRingHom _) F

def mvpolyPrimeEvalDef_7 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ)
      (num : β → MvPolynomial α ℤ) (e : σ → α) (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → Function.Injective e →
      (∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → aux_sym_5167.AuxNs296 k Q J den → (∀ l,
          aux_sym_5167.AuxNs296 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) →
      Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, aux_sym_5167.aux_sym_17 (z (.inl (u f))) / J → M ≠ 0 → aux_sym_5167.aux_sym_17 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) τ γ,
        AuxStruct142 p (aux_sym_1256.aux_sym_7932 p) n (wittMvpolyPrimeDef_42 p den) (fun l => wittMvpolyPrimeDef_42 p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ aux_sym_5167.AuxNs296 κ m J H ∧
        eval (fun s => z (.inl (e s))) H = 0

def wittMvpolyPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), auxDef_1888 p K n den num) ∧
    wittMvpolyDef_5 p K n ∧ wittMvpolySubmoduleDef_9 p K n ∧ wittDef_13 p K n ∧ auxDef_2661 p K n

def auxDef_2985 : Prop :=
  aux_sym_5167.aux_sym_10678.Core.cardDef_28 → matrixDetSumDef_8 → wittMvpolyPrimeDef_3 → wittMvpolyPrimeDef_49 → mvpolyPrimeEvalDef_7

def auxDef_2762 : Prop := wittMvpolyPrimeDef_3 → mvpolyPrimeEvalDef_7 → auxDef_12404

end aux_sym_4781.aux_sym_8528
