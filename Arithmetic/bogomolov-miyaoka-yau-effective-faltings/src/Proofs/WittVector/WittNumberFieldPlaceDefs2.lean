module
public import Proofs.WittVector.WittNumberFieldPlace8
public import Proofs.WittVector.WittMvpolyRingHomDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Module aux_sym_4157 Height
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.aux_sym_10678.AuxNs5246 (AuxNs6115)

structure aux_sym_371 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev AuxStruct14 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace aux_sym_371
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (κ : aux_sym_371 Φ B s)

def aux_sym_8097 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : AuxStruct14 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def aux_sym_5421 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.aux_sym_4184 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def AuxNs331 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def AuxNs781 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => n) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxStruct14 Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S) (Θ : WittVector p S) (v : aux_sym_3628 p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
    IsUnit (aux_sym_636 c' T 𝓜.dl) → mvpolyPolyEvalDef_14 c' T Θ 𝓜.W = 0 →
    (∀ f, aux_sym_636 c' T 𝓜.dl * v f = mvpolyPolyEvalDef_14 c' T Θ (𝓜.el f)) →
    ev (aux_sym_1256.aux_sym_7932 p) _ T Q =
      (κ.aux_sym_5421 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (κ.aux_sym_8097 𝓜 v u) R
end aux_sym_371

def ringHomAlgHomDef_45 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : AuxNs400 γ s Φ B) (c : γ → Λ)
    (M : AuxNs6115 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.aux_decl_26 β = M.gen (𝓜.aux_sym_4184 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (aux_sym_636 (τ ∘ c) T 𝓜.dl) → mvpolyPolyEvalDef_14 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_636 (τ ∘ c) T 𝓜.dl * v f = mvpolyPolyEvalDef_14 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def mvpolyIdealDef_9 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), mvpolyPolyIdealDef_4 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AuxNs1139 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : AuxNs6115 Λ 𝒜 s g ρ Φ B), ringHomAlgHomDef_45 𝓜 c M

def wittMvpolyIdealDef_8 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  mvpolyPolyIdealDef_4 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), AuxNs1139 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (aux_sym_1256.aux_sym_7932 p)) 𝒜] (g ρ : ℕ)
    (M : AuxNs6115 (WittVector p (aux_sym_1256.aux_sym_7932 p)) 𝒜 s g ρ Φ B), ringHomAlgHomDef_45 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => m + 1) (κ : aux_sym_371 Φ B s),
    M.auxDef_8931 p (aux_sym_1256.aux_sym_7932 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ submoduleDef_45 p _ _ 1 (D + k : ℕ) ∧ κ.AuxNs781 𝓜 l D p (m + 1) c Q R

def AuxNs4618 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → aux_sym_371 Φ B s)
  (l D : ℕ), ∃ 𝒜 : aux_sym_280 γ (Fin s ⊕ Bool) (AuxStruct14 Φ s) φ,
    (∀ I, mvpolyPolyIdealDef_4 𝓜 I → 𝒜.AuxNs454 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) Q R,
      (κ f).AuxNs781 𝓜 l D p n c Q R → 𝒜.AuxNs781 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      aux_sym_636 c x 𝒜.D ≠ 0 ∧ mvpolyPolyEvalDef_14 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, mvpolyPolyEvalDef_14 c x ϑ (𝒜.z f i) / aux_sym_636 c x 𝒜.D = (κ f).aux_sym_8097 𝓜 v u i) ∧
        ∀ f, mvpolyPolyEvalDef_14 c x ϑ (𝒜.β f) / aux_sym_636 c x 𝒜.D = (κ f).aux_sym_5421 𝓜 l D v u

def auxDef_10285 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : aux_sym_371 Φ B s | κ.AuxNs331 l c W A}.Finite

def numberFieldPlaceSumDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def numberFieldPlaceIdealDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def numberFieldPlaceFinrankDef_16 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def AuxNs6724 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def logDef_72 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : aux_sym_371 Φ B s, κ.AuxNs331 l c W A ∧
    (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.aux_sym_4184 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : aux_sym_371 Φ B s, κ.AuxNs331 l c W A ∧ (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) = l * Real.log (w (v (𝓜.aux_sym_4184 β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : aux_sym_371 Φ B s, κ.AuxNs331 l c W A ∧
    (∀ i, w (κ.aux_sym_8097 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.aux_sym_5421 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.aux_sym_4184 β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def numberFieldLogDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def AuxNs6374 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → aux_sym_371 Φ B s) (b' : FinitePlace F → aux_sym_371 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).AuxNs331 l c W A ∧ ∀ i, w ((a' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).AuxNs331 l c W A ∧ ∀ i, w ((b' w).aux_sym_8097 𝓜 v u i) ≤ 1) ∧
      l * aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a' b'

def AuxNs3038 : Prop := numberFieldPlaceFinrankDef_16 → AuxNs6724

def auxDef_6749 : Prop :=
  numberFieldPlaceSumDef → numberFieldPlaceIdealDef_9 → AuxNs6724 → logDef_72 → numberFieldLogDef_4 → AuxNs6374

end aux_sym_5167.V.aux_sym_286
