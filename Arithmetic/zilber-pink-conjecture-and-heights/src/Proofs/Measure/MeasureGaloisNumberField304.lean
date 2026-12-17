module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldLe418
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def algHomNnrealSumDef (sc : AuxStruct286) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, integralNnrealFinsetDef_3 sc.n (a (γ, τ'))

def algHomNnrealSumDef_2 (sc : AuxStruct286) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, integralNnrealFinsetDef sc.n (a (γ, τ')) (a (γ, τ'))

structure AuxStruct302 (sc : AuxStruct286) (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  aux_sym_3123 : ∀ γ (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)), AuxNs2909 X → AuxNs3846 (part γ X)
  fix : ∀ γ (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)), AuxNs2909 X → aux_sym_1256.aux_sym_34 X (part γ X)
  fld_2934 : ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), (∀ γ, AuxNs2909 (X γ)) →
    w.AuxNs6522 sc a (fun γ => w.algHomDef_175 1 (X γ)) (aux_sym_4518 Finset.univ fun γ => part γ (X γ))
  fld_2005 : ∀ γ (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)), AuxNs2909 X → |aux_sym_6129 (part γ X) (aux_sym_9505 w.W X) - algHomNnrealSumDef sc a γ| ≤ o
  neg_le : ∀ γ (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)), AuxNs2909 X → ∀ B : aux_sym_788, aux_sym_2804 (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -algHomNnrealSumDef sc a γ - o ≤ aux_sym_6129 (part γ X) (B.aux_sym_191 w.W)
  gram : ∀ γ (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)), AuxNs2909 X → |aux_sym_2804 (part γ X) ^ 2 - algHomNnrealSumDef_2 sc a γ| ≤ o
  aux_sym_9005 : ∀ γ (X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)), AuxNs2909 X →
    aux_sym_2804 (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem eq_zero_of_nnreal_lem_9 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : integralNnrealFinsetDef n 0 b = 0 := by
  simp [integralNnrealFinsetDef]

private theorem eq_zero_of_nnreal_lem_27 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : integralNnrealFinsetDef n b 0 = 0 := by
  simp [integralNnrealFinsetDef]

private theorem aux_eq_zero_lem_857 (n : ℕ) : integralNnrealFinsetDef_3 n 0 = 0 := by
  simp [integralNnrealFinsetDef_3]

private theorem eq_of_nnreal_lem_533 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    integralNnrealFinsetDef n b b = integralNnrealFinsetDef_3 n b := by
  unfold integralNnrealFinsetDef integralNnrealFinsetDef_3
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem eq_of_alg_hom_nnreal_lem_3 (sc : AuxStruct286) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (aux_sym_3145 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : algHomNnrealSumDef_2 sc a γ = algHomNnrealSumDef sc a γ := by
  classical
  have hg : ∀ τ' τ'', integralNnrealFinsetDef sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then integralNnrealFinsetDef_3 sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', eq_of_nnreal_lem_533 _ _ (aux_sym_3145 γ)]
    · rw [hβ γ τ' h', eq_zero_of_nnreal_lem_9]
    · rw [hβ γ τ'' h, eq_zero_of_nnreal_lem_27]
  unfold algHomNnrealSumDef_2 algHomNnrealSumDef
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, aux_eq_zero_lem_857])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : AuxStruct286} {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def AuxStruct302.aux_sym_283 (Λ : w.AuxStruct302 sc ν aux_sym_4014 a o) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) : w.W.M.F :=
  aux_sym_4518 Finset.univ fun γ => Λ.part γ (X γ)

theorem AuxStruct302.aux_lem_22392 (Λ : w.AuxStruct302 sc ν aux_sym_4014 a o) {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : ∀ γ, AuxNs2909 (X γ)) :
    w.AuxNs6522 sc a (fun γ => w.algHomDef_175 1 (X γ)) (Λ.aux_sym_283 X) :=
  Λ.fld_2934 X hX

theorem AuxStruct302.card_sum_le_of_alg_hom_lem (Λ : w.AuxStruct302 sc ν aux_sym_4014 a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (aux_sym_3145 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)}
    (hX : AuxNs2909 (fun t γ => X γ t)) :
    |aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 - ∑ γ, algHomNnrealSumDef sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := aux_iff_lem_1763.mp hX
  have hx : ∀ γ, AuxNs3846 (Λ.part γ (X γ)) ∧ aux_sym_1256.aux_sym_34 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.aux_sym_3123 γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 = ∑ γ, aux_sym_2804 (Λ.part γ (X γ)) ^ 2 :=
    (aux_sym_2044 (h := w.toAuxStruct6) hI hx hx).2.1
  have hg : ∀ γ, algHomNnrealSumDef_2 sc a γ = algHomNnrealSumDef sc a γ := eq_of_alg_hom_nnreal_lem_3 sc β hβ aux_sym_3145
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (aux_sym_2804 (Λ.part γ (X γ)) ^ 2 - algHomNnrealSumDef sc a γ)|
      ≤ ∑ γ, |aux_sym_2804 (Λ.part γ (X γ)) ^ 2 - algHomNnrealSumDef sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h_step_26639 : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure AuxNs4423 (aux_sym_7801 : AuxStruct286) (σ : L ≃ₐ[ℚ] L) (κ : Type) (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  aux_sym_3394 : ∀ (α : κ) (N : ℕ) [NeZero N], aux_sym_7801.Y ^ aux_sym_7801.n * (β * aux_sym_7801.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ aux_sym_7801.T → w.AuxNs3805 aux_sym_7801 σ N (aux_sym_744 α)

variable {w}

def AuxNs4423.aux_sym_7570 {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ aux_sym_7801.Y ^ aux_sym_7801.n * (β * aux_sym_7801.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ aux_sym_7801.T

def AuxNs4423.aux_sym_10815 {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) (N : κ → ℕ) (hN : U.aux_sym_7570 N) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) : w.W.M.F :=
  aux_sym_4518 Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.aux_sym_3394 α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
