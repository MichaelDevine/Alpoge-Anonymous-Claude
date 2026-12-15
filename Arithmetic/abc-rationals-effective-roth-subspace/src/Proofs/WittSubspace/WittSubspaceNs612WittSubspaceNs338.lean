import Proofs.WittSubspace.WittSubspaceNs940CoreArithmeticNs1198
import Proofs.WittSubspace.ExplicitBoundsMvpolyPoly56

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module _root_.AbcStatement Height

structure WittSubspaceNs338 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstants (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace WittSubspaceNs338

variable {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (κ : WittSubspaceNs338 Φ B s)

def tower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstants Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def wittSubspaceDef_534 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.absDef_232 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def MatrixLinearNs106 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def PolynomialRingsNs232 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => n) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : TowerConstants Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S) (Θ : WittVector p S)
    (v : ArtinGaloisNs1088 p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)
    IsUnit (mvpolyPolyDef_56 c' T 𝓜.dl) → mvpolyPolyDef_1012 c' T Θ 𝓜.W = 0 →
    (∀ f, mvpolyPolyDef_56 c' T 𝓜.dl * v f = mvpolyPolyDef_1012 c' T Θ (𝓜.el f)) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T Q =
      (κ.wittSubspaceDef_534 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (κ.tower 𝓜 v u) R

theorem abs_finite_lem_4 (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : WittSubspaceNs338 Φ B s | κ.MatrixLinearNs106 l c W A}.Finite := by
  let g : WittSubspaceNs338 Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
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

end WittSubspaceNs338

def IsWittSubspacePropPred32 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (c : γ → Λ)
    (M : WittSubspaceNs940.CoreArithmeticNs1198 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.prodDef_100 β = M.gen (𝓜.absDef_232 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (mvpolyPolyDef_56 (τ ∘ c) T 𝓜.dl) → mvpolyPolyDef_1012 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, mvpolyPolyDef_56 (τ ∘ c) T 𝓜.dl * v f = mvpolyPolyDef_1012 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def IsMvpolyPolyPropPred184 {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (WittSubspaceNs338 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
    IsMvpolyPolyPropPred66 I c →
    ∃ Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ κ.PolynomialRingsNs232 𝓜 l D p n c Q R

def WittMvpolyPolyStruct30 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), IsMvpolyPolyPropPred122 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), IsMvpolyPolyPropPred66 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜] (g ρ : ℕ)
    (M : WittSubspaceNs940.CoreArithmeticNs1198 (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜 s g ρ Φ B), IsWittSubspacePropPred32 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => m + 1) (κ : WittSubspaceNs338 Φ B s),
    M.IsWittPropPred p (MatrixLinearNs370.AlgClosureLoc6 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 (D + k : ℕ) ∧ κ.PolynomialRingsNs232 𝓜 l D p (m + 1) c Q R

def CoreArithmeticNs3694 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → WittSubspaceNs338 Φ B s)
      (b' : FinitePlace F → WittSubspaceNs338 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).MatrixLinearNs106 l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * Arithmetic2.V.infPlaceFinPlaceDef_4 (fun β => (v (𝓜.absDef_232 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs338 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a' b'

end ExplicitBounds.WittSubspaceNs612
