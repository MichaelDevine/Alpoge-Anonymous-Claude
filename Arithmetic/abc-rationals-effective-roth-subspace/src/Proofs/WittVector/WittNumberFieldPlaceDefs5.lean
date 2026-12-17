import Proofs.WittVector.WittMvpolySubmoduleDefs3
import Proofs.WittVector.WittNumberFieldPlace14

section

noncomputable section

namespace aux_sym_4781.aux_sym_5681

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module _root_.aux_sym_4157 Height

structure AuxNs2085 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev AuxStruct14 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace AuxNs2085

variable {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (κ : AuxNs2085 Φ B s)

def aux_sym_8097 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : AuxStruct14 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def aux_sym_5421 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.aux_sym_4184 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def AuxNs331 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def AuxNs781 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => n) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxStruct14 Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S) (Θ : WittVector p S)
    (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
    IsUnit (aux_sym_416 c' T 𝓜.dl) → mvpolyPolyEvalDef_8 c' T Θ 𝓜.W = 0 →
    (∀ f, aux_sym_416 c' T 𝓜.dl * v f = mvpolyPolyEvalDef_8 c' T Θ (𝓜.el f)) →
    ev (aux_sym_1256.aux_sym_7932 p) _ T Q =
      (κ.aux_sym_5421 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (κ.aux_sym_8097 𝓜 v u) R

theorem aux_lem_11869 (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : AuxNs2085 Φ B s | κ.AuxNs331 l c W A}.Finite := by
  let g : AuxNs2085 Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end AuxNs2085

def ringHomAlgHomDef_45 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (c : γ → Λ)
    (M : aux_sym_8528.AuxNs2149 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.prodDef_46 β = M.gen (𝓜.aux_sym_4184 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (aux_sym_416 (τ ∘ c) T 𝓜.dl) → mvpolyPolyEvalDef_8 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_416 (τ ∘ c) T 𝓜.dl * v f = mvpolyPolyEvalDef_8 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def wittMvpolyIdealDef_13 {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (AuxNs2085 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p),
    mvpolyIdealAevalDef_2 I c →
    ∃ Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ submoduleDef_45 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ submoduleDef_45 p _ _ 1 k ∧ κ.AuxNs781 𝓜 l D p n c Q R

def wittMvpolyIdealDef_8 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), mvpolyPolyIdealDef_13 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), mvpolyIdealAevalDef_2 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (aux_sym_1256.aux_sym_7932 p)) 𝒜] (g ρ : ℕ)
    (M : aux_sym_8528.AuxNs2149 (WittVector p (aux_sym_1256.aux_sym_7932 p)) 𝒜 s g ρ Φ B), ringHomAlgHomDef_45 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => m + 1) (κ : AuxNs2085 Φ B s),
    M.auxDef_8931 p (aux_sym_1256.aux_sym_7932 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ submoduleDef_45 p _ _ 1 (D + k : ℕ) ∧ κ.AuxNs781 𝓜 l D p (m + 1) c Q R

def AuxNs6374 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → AuxNs2085 Φ B s)
      (b' : FinitePlace F → AuxNs2085 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).AuxNs331 l c W A ∧ ∀ i, w ((a' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).AuxNs331 l c W A ∧ ∀ i, w ((b' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      l * aux_sym_5167.V.aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        numberFieldPlaceLogDef_2 (fun κ : AuxNs2085 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a' b'

end aux_sym_4781.aux_sym_5681
