module
public import Proofs.Derivation.DerivationMatrixSubmodule2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

structure aux_sym_10374 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  submodule_fld_4 : derivationSubmoduleDef (Submodule.span K (Set.range b))
  submodule_fld_2 : derivationSubmoduleDef (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, aux_sym_6468 f g (b (.inl x)) = 0
  ne_zero : aux_sym_6468 f g (b (.inr ())) ≠ 0
  radical : ∀ a x, aux_sym_6468 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  aux_sym_8781 : (Matrix.of fun a a' => aux_sym_6468 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def sumDef_173 (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def AuxNs1158 : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.AuxNs447 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.AuxNs74 X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.AuxNs74 X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (derivationSubmoduleDef (Submodule.span 𝒢.K (Set.range v)) → derivationSubmoduleDef (Submodule.span 𝒢'.K (Set.range v')))

def derivationSubmoduleDef_9 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.AuxNs1374 a X L 4 → 𝒢.AuxNs220 a X L f → (∀ i, 𝒢.aux_sym_8954 X L (g i)) → 𝒢.aux_sym_311 X L v → derivationSubmoduleDef W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.aux_sym_311 X (L + aux_sym_4185 a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ aux_sym_10374 f g b

def cardOptionSumDef : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → AuxNs3116 w 1 x u → AuxNs3116 w 1 x u' → (∀ i, aux_sym_5179 w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    aux_sym_5179 w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def derivationFinsetDef_10 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.AuxNs1374 a X L 4 → 𝒢.AuxNs220 a X L f → 𝒢.AuxNs220 a X L f₀ → (∀ i, 𝒢.aux_sym_8954 X L (g₀ i)) → 𝒢.aux_sym_311 X L b →
  LinearIndependent ℚ (𝒢.aux_sym_6674 b f).row → aux_sym_10374 f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  AuxNs6547 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (aux_sym_6468 f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, aux_sym_6468 (f ∘ I) γ (b x) = aux_sym_6468 f₀ g₀ (b x)) ∧ sumDef_173 R f γ ∧
    ∀ i, 𝒢.aux_sym_8954 X L (γ i) ∧ (aux_sym_5179 w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    AuxNs6593 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 (b ∘ .inl ∘ .inl) f) (𝒢.aux_sym_6674 (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def derivationDetCardDef : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.aux_sym_6674 v f
  𝒢.AuxNs1374 a X L 4 → R ≤ a → 𝒢.AuxNs220 a X L f → 𝒢.aux_sym_311 X L v → (∀ i, 𝒢.aux_sym_8954 X L (g i)) →
  (∀ I, (matrixDef_211 x V I).det ≠ 0 → logHeight ((matrixDef_211 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.AuxNs220 (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + aux_sym_4185 a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (matrixDef_211 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (matrixDef_211 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, aux_sym_6468 (f ∘ I) γ (v i) = g i) ∧ sumDef_173 R f' γ

def AuxNs1494 : Prop := derivationMvpolyLogDef → auxDef_10347 → AuxNs1158
def AuxNs2285 : Prop := derivationDef_72 → derivationMatrixDetDef_6 → derivationMvpolyLogDef → sumDef_148 → derivationSubmoduleDef_9
def AuxNs2727 : Prop := aux_sym_66.AuxNs1230 → AuxNs4600 → cardOptionSumDef
def AuxNs6041 : Prop := derivationDef_72 → aux_sym_66.AuxNs1230 → AuxNs2024 → matrixDetExpDef_3 → derivationMvpolyLogDef → sumDef_148 →
  cardOptionSumDef → derivationFinsetDef_10
def auxDef_991 : Prop := derivationMvpolyLogDef → derivationMatrixDetDef → derivationDetCardDef
def AuxNs2026 : Prop := aux_sym_66.AuxNs1230 → AuxNs4600 → auxDef_5383 → matrixDetDef_27 → AuxNs2024 → matrixDetExpDef_5 → logFinsetSumDef_13 →
  derivationMvpolyLogDef → sumDef_148 → auxDef_10347 → auxDef_78 → AuxNs207 → derivationMatrixDetDef → AuxNs1158 → derivationSubmoduleDef_9 →
  derivationFinsetDef_10 → derivationDetCardDef → derivationExpDef

end aux_sym_5167.V.AuxNs1303
