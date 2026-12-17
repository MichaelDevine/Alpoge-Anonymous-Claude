import Proofs.WittVector.WittNumberFieldMvpoly46

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module _root_.aux_sym_4157
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)

structure AuxNs471 (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def prodDef_66 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace AuxNs471
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : AuxNs471 Φ η ψ ζ)

def aux_sym_5421 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := prodDef_66 v u (𝒞.β f)

def aux_sym_201 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (prodDef_66 v u)

def AuxNs32 [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def auxDef_10592 {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.aux_sym_5421 v u f.1 ^ b * v f.2 ^ D

def optionDef_88 {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.aux_sym_201 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end AuxNs471

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (𝒞 : AuxNs471 Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (aux_sym_7932 p))

def AuxNs2342 {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S) (Θ : WittVector p S)
    (v : aux_sym_3628 p Φ S) :
    Prop := AuxNs6637.auxDef_4822 𝓜
        (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T Θ v

def wittAlgHomDef (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_7932 p) Ω] T Θ (v : aux_sym_3628 p Φ Ω),
  AuxNs2342 𝓜 p c T Θ v → Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ submoduleDef_45 p (fun _ : Φ => n) (aux_sym_7932 p) 1 k, ev (aux_sym_7932 p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ submoduleDef_45 p (fun _ : ζ => n) (aux_sym_7932 p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (aux_sym_7932 p) Ω'] [Algebra Ω Ω'] [IsScalarTower (aux_sym_7932 p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (aux_sym_7932 p) _ v Q) =
          aux_sym_530 (𝒞.aux_sym_5421 (aux_sym_3628.map (algebraMap Ω Ω') v) u f) R
              (𝒞.aux_sym_201 (aux_sym_3628.map (algebraMap Ω Ω') v) u f)

def AuxNs6166 (b D k : ℕ) (P : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ submoduleDef_45 p (fun _ : ζ ⊕ Option Φ => n) (aux_sym_7932 p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ
    (v : aux_sym_3628 p Φ S) (u : η → (WittVector p S)ˣ), AuxNs2342 𝓜 p c T Θ v →
      ev (aux_sym_7932 p) _ v P = aux_sym_530 (𝒞.auxDef_10592 b D v u f) R (𝒞.optionDef_88 𝓜.inv v u f)

def auxDef_293 (P : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_7932 p) Ω] T Θ (v : aux_sym_3628 p Φ Ω),
  AuxNs2342 𝓜 p c T Θ v → Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T) →
      ev (aux_sym_7932 p) _ v P ≠ 0

def mvpolySumDef_8 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Fin s)) (P : Fin m →
      aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ)
    (h : MvPolynomial (Fin s) (aux_sym_7932 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ submoduleDef_45 p _ _ 1 e ∧ AuxNs6166 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v →
      ev (aux_sym_7932 p) _ T (aux_sym_2528 p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (aux_sym_7932 p) _ T (A i) * ev (aux_sym_7932 p) _ v (P i)
end AtPrime

def AuxNs91 (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := mvpolyPolyIdealDef_13 𝓜 I ∧ mvpolyPolyIdealDef_10 𝓜 I ∧ AuxNs508.cardDef_18 g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def wittPrimeSumDef : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    aux_sym_8528.AuxNs6735 γ s Φ Unit) I
  (n g : ℕ), AuxNs91 g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_7932 p)), mvpolyIdealAevalDef_2 I c →
      ∀ P ∈ submoduleDef_45 p
          (fun _ : Φ => n) (aux_sym_7932 p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Fin s),
          (∀ j, A j ∈ submoduleDef_45 p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S),
        AuxNs2342 𝓜 p c T Θ v →
        (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (aux_sym_7932 p) _ v P = ∑ j, ev (aux_sym_7932 p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def wittPrimeDef_13 : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ
    Unit) I,
  mvpolyPolyIdealDef_13 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_7932 p))
    (P : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Φ ⊕ η ⊕ η)), mvpolyIdealAevalDef_2 I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (aux_sym_7932 p) Ω] T Θ (v : aux_sym_3628 p Φ Ω) (u : η → (WittVector p Ω)ˣ), AuxNs2342 𝓜 p c T Θ v →
      Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T) → ev (aux_sym_7932 p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S) (u : η → (WittVector p S)ˣ),
      AuxNs2342 𝓜 p c T Θ v → ev (aux_sym_7932 p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def AuxNs4726 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ
    s Φ Unit) I
  (n g : ℕ), AuxNs91 g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_7932 p)),
    mvpolyIdealAevalDef_2 I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (aux_sym_7932 p) (Ω i)) (T : ∀ i, aux_sym_3628 p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, aux_sym_3628 p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (aux_sym_7932 p)),
      (∀ i, AuxNs2342 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (aux_sym_7932 p) Ω'] T' aux_sym_2771 (v' : aux_sym_3628 p Φ Ω'),
        AuxNs2342 𝓜 p c T' aux_sym_2771 v' → Function.Injective (ev (aux_sym_7932 p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[aux_sym_7932 p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def wittPrimeDef_5 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) I
  (𝒞 : AuxNs471 Φ η ψ ζ) (n g k b : ℕ), AuxNs91 g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_7932 p)), mvpolyIdealAevalDef_2 I c →
      wittAlgHomDef 𝓜 𝒞 p n c k → ∃ P ∈ submoduleDef_45 p (fun _ : Φ => n) (aux_sym_7932 p) 1 (b * k + 2 * g : ℕ),
          auxDef_293 𝓜 p n c P ∧ AuxNs6166 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def wittPrimeDef_7 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ
    Unit) I
  (n g : ℕ), AuxNs91 g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_7932 p)),
    mvpolyIdealAevalDef_2 I c → ∀ P ∈ submoduleDef_45 p (fun _ : Φ => n) (aux_sym_7932 p) 1 g, auxDef_293 𝓜 p n c P →
      ∃ N ∈ submoduleDef_45 p (fun _ : Fin s => n) (aux_sym_7932 p) 1 (G g),
        ∃ P' ∈ submoduleDef_45 p (fun _ : Φ => n) (aux_sym_7932 p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v →
              ev (aux_sym_7932 p) _ T N = ev (aux_sym_7932 p) _ v P * ev (aux_sym_7932 p) _ v P'

def wittPrimeFinsetDef : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : aux_sym_8528.AuxNs6735
    γ s Φ Unit) I
  (n t g : ℕ), AuxNs91 g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (aux_sym_7932 p)), mvpolyIdealAevalDef_2 I c → ∃ Δ :
      (aux_sym_87 fun _ : Fin s => n) → aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ →
          aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n Φ, ∀ J, aux_sym_377 p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ submoduleDef_45 p _ _ 1 k → Δ J P ∈ submoduleDef_45 p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : AuxNs471 Φ η ψ ζ) (b E k : ℕ) P,
        AuxNs6166 𝓜 𝒞 p n c b E k P → AuxNs6166 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v →
              ev (aux_sym_7932 p) _ T N = ev (aux_sym_7932 p) _ v P * ev (aux_sym_7932 p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] T Θ (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v →
          ev (aux_sym_7932 p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (aux_sym_7932 p) _ v (Δ q.1 P) * ev (aux_sym_7932 p) _ v (Δ q.2 P')

def wittPrimeDef_4 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) I (𝒞 : AuxNs471 Φ η ψ ζ) (n g : ℕ), AuxNs91 g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (aux_sym_7932 p),
      mvpolyIdealAevalDef_2 I c → wittAlgHomDef 𝓜 𝒞 p n c g → mvpolySumDef_8 𝓜 𝒞 p n c b D (G (g + b))

def wittPrimeOptionDef_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (𝒞 : AuxNs471 Φ η ψ ζ) (b D g : ℕ),
      AuxNs508.cardDef_18 g 𝓜 → 𝒞.AuxNs32 g →
      b + D ≤ g →
  ∃ 𝒜 : AuxNs3197 γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), AuxNs508.auxDef_1466
      (G g) 𝒜 ∧
    (∀ I, mvpolyPolyIdealDef_13 𝓜 I → 𝒜.AuxNs6535 I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (aux_sym_7932 p)), mvpolySumDef_8 𝓜 𝒞 p n c b D e → wittMvpolyAlgHomDef_3 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      AuxNs6637.auxDef_4822 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      aux_sym_416 c x 𝒜.D ≠ 0 ∧ mvpolyPolyEvalDef_8 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, mvpolyPolyEvalDef_8 c x ϑ (𝒜.z f i) / aux_sym_416 c x 𝒜.D = 𝒞.optionDef_88 𝓜.inv v u f
            i) ∧
        ∀ f, mvpolyPolyEvalDef_8 c x ϑ (𝒜.β f) / aux_sym_416 c x 𝒜.D = 𝒞.auxDef_10592 b D v u f

def numberFieldPlaceFinrankDef_51 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) I (𝒞 : AuxNs471 Φ η ψ ζ) (n g Q : ℕ), AuxNs91 g 𝓜 I → 𝒞.AuxNs32 g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, mvpolyIdealAevalDef_2 I c → wittAlgHomDef 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        mvpolyIdealAevalDef_2 I c →
    AuxNs6637.auxDef_4822 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.aux_sym_201 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.aux_sym_201 v u (f₁ w) i) ≤ 1) →
    J ≤ g * aux_sym_4781.numberFieldPlaceLogDef_2 (𝒞.aux_sym_5421 v u) f₀ f₁ → mvpolyDef_267 (G g) (J / (Q + 1)) t

def AuxNs2726 : Prop := ∀ a G G', AuxNs57 a G G' → wittPolyPrimeDef_10 a G → wittPrimeSumDef a G'
def auxDef_5835 : Prop := AuxNs4726 → wittPrimeDef_13 → wittPrimeDef_5
def AuxNs4816 : Prop := ∀ a G G', AuxNs57 a G G' → wittPrimeSumDef a G → wittPrimeDef_7 a G'
def auxDef_2209 : Prop := AuxNs6637.wittPrimeCoeffDef_10 → ∀ a G G', AuxNs57 a G G' →
    AuxNs508.wittMvpolyIdealDef_2 G →
    wittPrimeFinsetDef G'
def auxDef_6049 : Prop := wittPrimeDef_5 → ∀ a G G', AuxNs57 a G G' → wittPrimeSumDef a G →
  wittPrimeDef_7 a G → wittPrimeFinsetDef G → mvpolyPrimeSumDef_5 a G → wittPrimeDef_4 a G'
def auxDef_4715 : Prop := ∀ a G G', AuxNs57 a G G' → wittPrimeDef_4 a G →
  wittPrimeOptionDef_2 G → (mvpolyPolyIdealDef_18 a G fun _ => True) → numberFieldPlaceFinrankDef_51 a G'

end aux_sym_4781.aux_sym_9190.AuxNs896
