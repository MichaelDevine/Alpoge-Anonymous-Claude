module
public import Proofs.Prime.PrimeMod5
public import Proofs.WittVector.WittMvpolySubmodule55
public import Proofs.Galois.GaloisNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10678.Core

abbrev AuxNs2085 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def AuxNs2085.aux_decl_961 (f : AuxNs2085 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def AuxNs2085.aux_decl_401 (f : AuxNs2085 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def AuxNs2085.sumDef_49 (l c W : ℕ) (f : AuxNs2085 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.aux_decl_961 = 0 then 0 else min (l + c + ∑ i, (f.aux_decl_961 i).natAbs) W) else W

abbrev optionDef_135 (γ Φ B : Type) (s A : ℕ) :=
  aux_sym_9507 γ (Fin s ⊕ AuxNs2085 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (AuxNs2085 B s A)

def mvpolyPolyAlgHomDef_33 (𝓜 : AuxNs400 γ s Φ B) (l c W D₀ : ℕ) (𝒜 : optionDef_135 γ Φ B s A) : Prop :=
  let aux_sym_9758 := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ AuxNs2085 B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.aux_sym_6848 f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map aux_sym_9758 ∧ (∀ f, 𝒜.aux_sym_7331 f none = Polynomial.X ∧ 𝒜.aux_sym_5344 f none = 0) ∧
  (∀ f i, 𝒜.aux_sym_7331 f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map aux_sym_9758 ∧ 𝒜.aux_sym_5344 f (some i) = (𝓜.el (𝓜.fr f.1 i)).map aux_sym_9758) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ AuxNs2085 B s A × Bool → S) (Θ : S),
    let D := aux_sym_3563 κ x 𝒜.D
    let dl := aux_sym_3563 κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * aux_sym_7206 κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ aux_sym_7206 κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.aux_decl_961 i + f.aux_decl_401)).toNat * aux_sym_7206 κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.aux_decl_961 i + f.aux_decl_401).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.sumDef_49 l c W * aux_sym_7206 κ x Θ (𝒜.be f) = D * el (𝓜.aux_sym_4184 f.1) ^ l ∧
      aux_sym_7206 κ x 0 (𝒜.aux_sym_5578 f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.aux_decl_961 i).toNat * aux_sym_7206 κ x Ξ (𝒜.aux_sym_5578 f (some i)) = D * u ^ (-f.aux_decl_961 i).toNat * Ξ

def auxDef_3416 : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : AuxNs400 γ s Φ B) (aux_sym_4494 : AuxNs2085 B s A),
  ∃ 𝒜 : optionDef_135 γ Φ B s A, 𝒜.inf = aux_sym_4494 ∧ mvpolyPolyAlgHomDef_33 𝓜 l c W D₀ 𝒜

def polyRingHomPrimeDef : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.AuxNs1608 c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : AuxNs6115 ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.aux_decl_26 β = M.gen (𝓜.aux_sym_4184 β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (aux_sym_3563 c T 𝓜.dl) → aux_sym_7206 c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, aux_sym_3563 c T 𝓜.dl * χ (M.gen f) = aux_sym_7206 c T Θ (𝓜.el f)

def AuxNs4990 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : optionDef_135 γ Φ B s A), mvpolyPolyAlgHomDef_33 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.AuxNs1608 κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => 2 ^ l + 1)
        (R : AuxNs2085 B s A → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDef_45 p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ submoduleDef_45 p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.AuxNs781 κ p (2 ^ l + 1) f Q₀ (R f)

def primeDef_157 : Prop := polyRingHomPrimeDef → (∀ (p : ℕ) [Fact p.Prime], auxDef_12423 p (aux_sym_1256.aux_sym_7932 p)) → AuxNs4990

def AuxNs6102 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, aux_sym_17 (κ g) ≤ J) → 𝓜.AuxNs1608 κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → aux_sym_3563 κ t 𝓜.dl ≠ 0 →
    aux_sym_7206 κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ aux_sym_17 v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def AuxNs6374 : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ aux_sym_2428 δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (aux_sym_4184 : B → Φ) (w : Nat.Primes → aux_sym_7730 L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + aux_sym_2428 ≤ A → v ≠ 0 → E ≠ 0 → aux_sym_17 v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, AuxNs4222 (w q) (x (fr (β q) i)))) →
  ∃ (a : AuxNs2085 B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → AuxNs2085 B s A)
    (aux_sym_4494 : AuxNs2085 B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : AuxNs2085 B s A => x (aux_sym_4184 f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.sumDef_49 l c W)
    let All := fun (f : AuxNs2085 B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.aux_decl_961 i + f.aux_decl_401) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.aux_decl_961 i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All aux_sym_4494 (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (aux_sym_7136 (w q) q (x (aux_sym_4184 (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (aux_sym_4184 βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (aux_sym_17 E + δ ^ 2) ≤
      (∑ q ∈ Ps, (aux_sym_7136 (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (aux_sym_2428 : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b aux_sym_4494)‖

def numberFieldDef_50 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_7730 L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |aux_sym_7136 w q y| ≤ padicValInt q v

def numberFieldDef_126 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_7730 L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → aux_sym_7136 w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → aux_sym_7136 w q (y * y') = aux_sym_7136 w q y + aux_sym_7136 w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ aux_sym_7136 w q y) ∧ (w.valuation L y = 1 ↔ aux_sym_7136 w q y = 0)

def auxDef_4851 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def logFinsetSumDef_21 : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (aux_sym_5119 : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → aux_sym_5119 q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = aux_sym_17 v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * aux_sym_17 v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = aux_sym_5119 q

def logFinsetSumDef_24 : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ aux_sym_17 v / A + aux_sym_17 E + δ ^ 2

def numberFieldRingHomComplexDef_20 : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def auxDef_4301 : Prop := auxDef_4851 → numberFieldRingHomComplexDef_20

def auxDef_6749 : Prop := galoisNumberFieldDef_4 → numberFieldDef_50 → numberFieldDef_126 → auxDef_4851 → logFinsetSumDef_21 → logFinsetSumDef_24 → numberFieldRingHomComplexDef_20 → AuxNs6374

def auxDef_1242 : Prop := auxDef_3416 → AuxNs4990 → AuxNs6102 → AuxNs6374 → logFinsetSumDef_21 → galoisNumberFieldPolyDef_9 → complexDef_624

end aux_sym_5167.aux_sym_10678.AuxNs5246
