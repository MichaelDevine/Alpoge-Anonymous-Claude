import Proofs.TensorLiouville.ParshinTensorLiouvilleNs154

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter
open scoped NNReal

def IsIntegralExistsPred {k : Type} [Field k] (β : Valuation k ℝ≥0) : AbsoluteValue k ℝ where
  toFun a := β a
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ β a + β b := (β.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem core_arithmetic_eq_lem_17096 {k : Type} [Field k] (β : Valuation k ℝ≥0) : ⇑(IsIntegralExistsPred β) = fun a => (β a : ℝ) := rfl

theorem core_arithmetic_eq_lem_6932 {k : Type} [Field k] (β : Valuation k ℝ≥0) : IsNonarchimedean (IsIntegralExistsPred β) := fun a b => by
  have h := β.map_add a b
  simp only [core_arithmetic_eq_lem_17096]
  exact_mod_cast h

section Mat

variable {k J : Type} [Field k] {r : ℕ} (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ)

def norm_integral_eq_of_measurable_lem (a : Fin r → k) : ℝ := ⨆ j, v (∑ i, a i * A i j) * ω j

def top : ℝ := ⨆ p : Fin r × J, v (A p.1 p.2) * ω p.2

def detProdDef : ℝ := ⨆ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j)

def coreArithmeticDef_98 : ℝ := max 1 (top v A ω) ^ r * max 1 (detProdDef v A ω)⁻¹

def val_lt_lem_294 (p : Fin r → k) : ℝ := (⨆ x : (Fin r → J) × Fin r,
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ Finset.univ.erase x.2, ω (x.1 j)) / detProdDef v A ω

end Mat

structure ConvexMeasureNs42 (K : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : K → k
  v : AbsoluteValue k ℝ

attribute [instance] ConvexMeasureNs42.field

variable {K : Type} [Field K]

variable (K) in
def gen : Filter (ConvexMeasureNs42 K) := ⨅ p : K × K,
  Filter.principal {τ | τ.φ (p.1 + p.2) = τ.φ p.1 + τ.φ p.2 ∧ τ.φ (p.1 * p.2) = τ.φ p.1 * τ.φ p.2 ∧ τ.φ 1 = 1}

theorem core_arithmetic_eq_lem_4046 : TensorLiouvilleNs154 (gen K) fun τ : ConvexMeasureNs42 K => τ.φ :=
  ⟨fun a b => mem_iInf_of_mem (a, b) fun _ h => h.1, fun a b => mem_iInf_of_mem (a, b) fun _ h => h.2.1,
    mem_iInf_of_mem (0, 0) fun _ h => h.2.2⟩

theorem core_arithmetic_eventually_lem_58 {I k : Type} [Field k] {U : Filter I} {φ : I → K → k} (h : TensorLiouvilleNs154 U (B := fun _ => k) φ)
    {p : ConvexMeasureNs42 K → Prop} (hp : ∀ᶠ τ in gen K, p τ) : ∀ᶠ i in U, ∀ v, p ⟨k, φ i, v⟩ := by
  have ht : Tendsto (fun x : I × AbsoluteValue k ℝ => (⟨k, φ x.1, x.2⟩ : ConvexMeasureNs42 K)) (U ×ˢ ⊤) (gen K) :=
    tendsto_iInf.mpr fun q => tendsto_principal.mpr
      (tendsto_fst.eventually ((h.add q.1 q.2).and ((h.mul q.1 q.2).and h.one)))
  have := ht.eventually hp
  rw [← principal_univ, eventually_prod_principal_iff] at this
  exact this.mono fun i hi v => hi v trivial

theorem matrix_linear_eq_lem_4724 {k : Type} [Field k] (φ : K →+* k) {p : ConvexMeasureNs42 K → Prop} (hp : ∀ᶠ τ in gen K, p τ)
    (v : AbsoluteValue k ℝ) : p ⟨k, φ, v⟩ :=
  (core_arithmetic_eventually_lem_58 (TensorLiouvilleNs154.tensor_liouville_eq_lem_142 (pure ()) (B := fun _ => k) fun _ => φ) hp :) v

def ConvexMeasureNs42.abs_eq_lem_14 (τ : ConvexMeasureNs42 K) (S : Finset K) : ℝ := ⨆ a : S, τ.v (τ.φ a)

variable (A : Subfield K)

def WittSubspaceNs1056 (f : ∀ τ : ConvexMeasureNs42 K, τ.k) : Prop := ∃ a ∈ A, ∀ᶠ τ in gen K, f τ = τ.φ a

def CombinatoricsGraphNs4 (f : ConvexMeasureNs42 K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ T, t ≠ 0) ∧
  ∀ᶠ τ in gen K, f τ = τ.abs_eq_lem_14 S / τ.abs_eq_lem_14 T

def MatrixLinearRingNs2 (f : ConvexMeasureNs42 K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ S, t ≠ 0) ∧
  (∃ t ∈ T, t ≠ 0) ∧ ∀ᶠ τ in gen K, f τ = Real.log (τ.abs_eq_lem_14 S) - Real.log (τ.abs_eq_lem_14 T)

end Arithmetic2.Parshin.LinearRecurrenceNs8
