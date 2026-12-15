module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def wittMvpolyDef_6 (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    ArtinGaloisNs1088 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) K (l, q.2))
    (mvpolyPolyAbsDef_8 (den q.2) (num q.2) e u a E mon q.1)

def norm_iff_lem (G : ℕ → ℕ) : ℕ → Unit → MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) := fun j _ =>
  (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def log_exp_le_of_norm_lem_12 (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d)) :=
  null (ι := MvpolyPolyAbsStruct α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (wittMvpolyDef_6 p K n den num e u a E mon) (fun q => τ q.1) γ (norm_iff_lem p K n G) j

def wittMvpolyPolyDef_44 (j : Fin 4) (i : Fin d) : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inl j) : MvpolyPolyAbsStruct α β μ), i))

def wittMvpolyPolyDef_86 (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) K ((.inl (.inl l) : MvpolyPolyAbsStruct α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def wittMvpolyPolyDef_72 (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  IsPolynomialRingsExistsPred102 p _ K (rename (fun s => ((.inl (.inl (e s)) : MvpolyPolyAbsStruct α β μ), i)) h)

def prodWittMvpolyDef (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  ∏ i, (wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 1 i * wittMvpolyPolyDef_86 (β := β) (μ := μ) p K n den i) ^ E

def mvpolyPolyDef_712 [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inr (b, j, true))) : MvpolyPolyAbsStruct α β μ), i))

def wittMvpolyDef_32 [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  prodWittMvpolyDef (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (mvpolyPolyDef_712 (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def IsPrimeCoeffLePred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ submoduleAbsDef_20 p K n k r

def ArtinGaloisNs1768 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 1 i - wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 0 i * wittMvpolyPolyDef_86 (β := β) (μ := μ) p K n den i ∈
        submoduleAbsDef_20 p K n k (wittMvpolyDef_6 p K n den num e u a E mon) ∧
    wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 2 i -
        IsPolynomialRingsExistsPred102 p _ K (X ((.inl (.inl u) : MvpolyPolyAbsStruct α β μ), i)) ^ a * wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 1 i ^ E ∈
        submoduleAbsDef_20 p K n k (wittMvpolyDef_6 p K n den num e u a E mon) ∧
    (∀ b j, IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inr (b, j, true))) : MvpolyPolyAbsStruct α β μ), i)) -
        (IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inl b)) : MvpolyPolyAbsStruct α β μ), i)) *
            wittMvpolyPolyDef_72 (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          wittMvpolyPolyDef_44 (β := β) (μ := μ) p K n 3 i * IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inr (b, j, false))) : MvpolyPolyAbsStruct α β μ), i))) ∈
        submoduleAbsDef_20 p K n k (wittMvpolyDef_6 p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (submoduleAbsDef_20 p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i))).toLinearMap ≤
      submoduleAbsDef_20 p K n k (wittMvpolyDef_6 p K n den num e u a E mon)

def ArtinGaloisFrobeniusNs2 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, WittSubspaceNs468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      prodWittMvpolyDef (β := β) (μ := μ) p K n den E * ∏ i, wittMvpolyPolyDef_72 (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (log_exp_le_of_norm_lem_12 p K n k' den num e u a E mon τ γ G 1 ⊔ submoduleAbsDef_20 p K n k' (wittMvpolyDef_6 p K n den num e u a E mon)) *
          IsSubmoduleAbsLePred p _ K 1 c₁

def ArtinGaloisFrobeniusNs : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : MvpolyPolyAbsStruct α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    prodWittMvpolyDef (β := β) (μ := μ) p K n den E * ∏ i, wittMvpolyPolyDef_72 (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (log_exp_le_of_norm_lem_12 p K n k' den num e u a E mon τ γ G 1 ⊔ submoduleAbsDef_20 p K n k' (wittMvpolyDef_6 p K n den num e u a E mon)) *
        IsSubmoduleAbsLePred p _ K 1 c₁ →
    ∀ b : Fin d → μ, wittMvpolyDef_32 (β := β) p K n den mon h a' E G b ∈ log_exp_le_of_norm_lem_12 p K n k' den num e u a E mon τ γ G (d + 1)

def ArtinGaloisNs2256 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : ArtinGaloisNs1088 p (MvpolyPolyAbsStruct α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (wittMvpolyDef_32 (β := β) p K n den mon h a' E G b) ≠ 0

def IsWittSubspaceEqPred64 : Prop := PolynomialRingsNs54 → IsPrimeCoeffLePred2 → ArtinGaloisNs1768
def IsWittSubspaceEqPred1050 : Prop := PolynomialRingsNs54 → ArtinGaloisNs1768 → ArtinGaloisFrobeniusNs2
def IsWittSubspaceEqPred506 : Prop := IsSubmodulePrimeExistsPred4 → ArtinGaloisNs1768 → ArtinGaloisFrobeniusNs

theorem witt_subspace_prop_lem_766 (h_step_hyp_44604 : IsPrimeCoeffLePred2) (primePrimeDef_18 : IsWittSubspaceEqPred64) (one : IsWittSubspaceEqPred1050)
    (descend : IsWittSubspaceEqPred506) (last : ArtinGaloisNs2256) : IsWittSubspaceEqPred422 := by
  intro core_arithmetic_eq_lem_14920 core_arithmetic_eq_lem_18102 d N n k a a' κ E hn
  have hb := primePrimeDef_18 core_arithmetic_eq_lem_14920 h_step_hyp_44604
  obtain ⟨c₁, hc₁⟩ := one core_arithmetic_eq_lem_14920 hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend core_arithmetic_eq_lem_18102 hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_step_hyp_18768 hsurj hτ hs h_step_hyp_14332 h_le_hyp_8336
    hγ x hx => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ h_step_hyp_14332 h_le_hyp_8336
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn h_step_hyp_18768 hsurj hh coeff_ne_zero_of_val_lem
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden h_step_hyp_18768 hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
