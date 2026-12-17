module
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureZmodPrimeNeZero8
public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureMatrixTendsto13
public import Proofs.Matrix.MatrixSubmoduleLinIndepEq7
public import Proofs.Measure.MeasureMatrixZmod31
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasurableMeasureIntegrable151

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1899
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_2444

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W) {n : ℕ}


theorem eq_of_zmod_nnreal_lem_91 {e f : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : aux_sym_5666 p β) :
    D.aux_sym_2265 β e ⊞₂ D.aux_sym_2265 β f = D.aux_sym_2265 β (fun ω => e ω + κ * f ω) ⊞₂ D.aux_sym_2265 β f ∧
      D.aux_sym_2265 β e ⊞₂ D.aux_sym_2265 β (fun ω => e ω + κ * f ω) = D.aux_sym_2265 β e ⊞₂ D.aux_sym_2265 β f := by
  obtain ⟨B, -, hF⟩ := aux_sym_9833.Cone.MeasureZmodNs95.zmod_sum_ne_zero_lem D he
  have aux_sym_7472 : ∀ s : OnePoint (ZMod p), aux_sym_5910 p 2 (zmodDef_275 s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra aux_sym_7560
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, h1]
    | coe s => simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, h0, h1]
  have aux_sym_8385 : ∀ s, AuxNs5099.aux_sym_378 B β s =
      D.aux_sym_2265 β (fun ω => ∑ α : Fin 2, (zmodDef_275 s) α * (![e, f] : Fin 2 → aux_sym_1797 → ZMod p) α ω) :=
    fun s => hF β (zmodDef_275 s) hβ (ne_zero_of_zmod_lem_21 s) (aux_sym_7472 s)
  have aux_sym_7933 : AuxNs5099.aux_sym_378 B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.aux_sym_2265 β e := by
    rw [aux_sym_8385]; congr 1; funext ω; simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, Fin.sum_univ_two]
  have h_step_4448 : AuxNs5099.aux_sym_378 B β (κ : OnePoint (ZMod p)) = D.aux_sym_2265 β (fun ω => e ω + κ * f ω) := by
    rw [aux_sym_8385]; congr 1; funext ω; simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, Fin.sum_univ_two]
  have h_step_23250 : AuxNs5099.aux_sym_378 B β OnePoint.infty = D.aux_sym_2265 β f := by
    rw [aux_sym_8385]; congr 1; funext ω; simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_step_42186 : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_step_50558 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (AuxNs5099.aux_eq_lem_14929 B hβ n0).1
  have v2 := (AuxNs5099.aux_eq_lem_14929 B hβ h_step_42186).1
  have v3 := (AuxNs5099.aux_eq_lem_14929 B hβ h_step_50558).1
  rw [aux_sym_7933, h_step_23250] at v1
  rw [h_step_4448, h_step_23250] at v2
  rw [aux_sym_7933, h_step_4448] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → aux_sym_1797 → ZMod p}

omit [W.IsDense] in
theorem aux_mem_lem_32 (hK : AuxNs938 K) (hm : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, aux_sym_5666 p (β i)) : (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i)) ∈ K :=
  (aux_sym_4366.aux_lem_24856 hK).aux_sym_4518 fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem aux_lem_158 (hK : AuxNs938 K) (hm : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (u i) ∈ K)
    (hu : ∀ i < n, AuxNs2909 (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, aux_sym_5666 p (β i)) (hβ' : ∀ i, aux_sym_5666 p (β' i)) :
    (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i + β' i) (u i)) =
      (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i)) ⊞₂ aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β' i) (u i) := by
  rw [← aux_sym_4366.aux_sym_8544 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact aux_sym_4366.aux_eq_lem_11186 fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem aux_lem_15722 (hK : AuxNs938 K) (hm : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, aux_sym_5666 p (β i))
    (hβ' : ∀ i, aux_sym_5666 p (β' i)) :
    (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i) ⊞₂ D.aux_sym_2265 (β' i) (v i)) =
      (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i)) ⊞₂ aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β' i) (v i) :=
  aux_sym_4366.aux_sym_8544 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem finset_sum_mem_of_nnreal_lem (hK : AuxNs938 K) (hm : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, aux_sym_5666 p (β i))
    (hβ' : ∀ i, aux_sym_5666 p (β' i)) :
    aux_sym_6129 (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i)) (aux_sym_4518 (Finset.range n) fun j => D.aux_sym_2265 (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, aux_sym_6129 (D.aux_sym_2265 (β' j) (v j)) (D.aux_sym_2265 (β i) (u i)) := by
  rw [aux_sym_4366.sum_eq_lem_800 hK (aux_mem_lem_32 D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aux_sym_876, aux_sym_4366.sum_eq_lem_800 hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem integral_finset_mem_of_nnreal_lem_2 (hK : AuxNs938 K) (hm : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (u i) ∈ K)
    (hu : ∀ i < n, AuxNs2909 (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, aux_sym_5666 p (β i)) (hβ' : ∀ i, aux_sym_5666 p (β' i)) :
    aux_sym_6129 (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i)) (aux_sym_4518 (Finset.range n) fun j => D.aux_sym_2265 (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [finset_sum_mem_of_nnreal_lem D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.aux_sym_4277 (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact aux_eq_zero_lem_338 (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.aux_sym_2841 (hβ' j)).aux_sym_3123 _ (hu j hj'))
      ((D.aux_sym_2841 (hβ' j)).eqv.aux_sym_35 (hu j hj')) ((D.aux_sym_2841 (hβ i)).eqv.aux_sym_35 (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem finset_of_nnreal_lem_8 (hK : AuxNs938 K) (hm : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, aux_sym_5666 p γ → D.aux_sym_2265 γ (v i) ∈ K) (hu : ∀ i < n, AuxNs2909 (u i)) (aux_sym_6589 : ∀ i < n, AuxNs2909 (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, aux_sym_5666 p (β i))
    (hβ' : ∀ i, aux_sym_5666 p (β' i)) :
    aux_sym_6129 (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (β i) (u i)) (aux_sym_4518 (Finset.range n) fun j => D.aux_sym_2265 (β' j) (v j)) =
      0 := by
  rw [finset_sum_mem_of_nnreal_lem D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact aux_eq_zero_lem_338 (hind i hi' j hj') ((D.aux_sym_2841 (hβ' j)).aux_sym_3123 _ (aux_sym_6589 j hj')) ((D.aux_sym_2841 (hβ' j)).eqv.aux_sym_35 (aux_sym_6589 j hj'))
    ((D.aux_sym_2841 (hβ i)).eqv.aux_sym_35 (hu i hi'))

end Sums

theorem integral_dist_mem_of_zmod_lem {E₁ V : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, aux_sym_5666 p (α i)) (hγ : ∀ i, aux_sym_5666 p (γ i)) :
    dist (aux_sym_4518 (Finset.range n) (fun i => D.aux_sym_2265 (α i) (aux_sym_1611 p i ∘ E₁)) ⊞₂
          aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ V))
        (aux_sym_4518 (Finset.range n) (fun i => D.aux_sym_2265 (α i) fun ω => b * aux_sym_1611 p i (E₁ ω) + k * aux_sym_1611 p i (V ω)) ⊞₂
          aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i) (aux_sym_1611 p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with h_step_53948
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → aux_sym_1797 → ZMod p := fun a => aux_sym_1611 p a.2 ∘ ![E₁, V] a.1 with h_step_26462
  have hΦ : AuxNs2909 fun ω a => Φ a ω := AuxNs2909.of_zmod_lem_277 hE
  set Ψ₁ : Fin 2 × Fin n → aux_sym_1797 → ZMod p := fun a ω =>
    if a.1 = 0 then aux_sym_1611 p a.2 (E₁ ω) + κ * aux_sym_1611 p a.2 (V ω) else aux_sym_1611 p a.2 (V ω) with h_step_7733
  set Ψ₂ : Fin 2 × Fin n → aux_sym_1797 → ZMod p := fun a ω =>
    if a.1 = 0 then aux_sym_1611 p a.2 (E₁ ω) else aux_sym_1611 p a.2 (E₁ ω) + κ * aux_sym_1611 p a.2 (V ω) with h_step_29362
  have h_step_30664 : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, aux_sym_1611 p i (E₁ ω) = aux_sym_1611 p i (E₁ ω') ∧ aux_sym_1611 p i (V ω) = aux_sym_1611 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have h_step_53466 : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, aux_sym_1611 p i (E₁ ω) = aux_sym_1611 p i (E₁ ω') ∧ aux_sym_1611 p i (V ω) = aux_sym_1611 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : aux_sym_1611 p i (E₁ ω) + κ * aux_sym_1611 p i (V ω) = aux_sym_1611 p i (E₁ ω') + κ * aux_sym_1611 p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : aux_sym_1611 p i (V ω) = aux_sym_1611 p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have h_step_41479 : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, aux_sym_1611 p i (E₁ ω) = aux_sym_1611 p i (E₁ ω') ∧ aux_sym_1611 p i (V ω) = aux_sym_1611 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : aux_sym_1611 p i (E₁ ω) = aux_sym_1611 p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : aux_sym_1611 p i (E₁ ω) + κ * aux_sym_1611 p i (V ω) = aux_sym_1611 p i (E₁ ω') + κ * aux_sym_1611 p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have h_step_48360 : AuxNs2909 fun ω a => Ψ₁ a ω := AuxNs2909.aux_lem_15845 hΦ fun ω ω' => by rw [h_step_30664, h_step_53466]
  have h_step_51116 : AuxNs2909 fun ω a => Ψ₂ a ω := AuxNs2909.aux_lem_15845 hΦ fun ω ω' => by rw [h_step_30664, h_step_41479]
  set e : ℕ → aux_sym_1797 → ZMod p := fun i => aux_sym_1611 p i ∘ E₁ with hed
  set f : ℕ → aux_sym_1797 → ZMod p := fun i => aux_sym_1611 p i ∘ V with hfd
  set g : ℕ → aux_sym_1797 → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have h_step_7710 : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have h_step_15689 : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have h_step_21384 : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have h_step_6234 : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have h_step_42483 : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have h_step_43876 : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have aux_sym_2519 : ∀ i < n, AuxNs2909 (e i) := fun i hi => by simpa [h_step_7710 i hi] using AuxNs2909.aux_sym_62 hΦ (0, ⟨i, hi⟩)
  have aux_sym_1959 : ∀ i < n, AuxNs2909 (f i) := fun i hi => by simpa [h_step_15689 i hi] using AuxNs2909.aux_sym_62 hΦ (1, ⟨i, hi⟩)
  have aux_sym_10248 : ∀ i < n, AuxNs2909 (g i) := fun i hi => by simpa [h_step_21384 i hi] using AuxNs2909.aux_sym_62 h_step_48360 (0, ⟨i, hi⟩)
  have h_step_17846 : ∀ i < n, AuxNs2909 (aux_sym_352 (e i) (f i)) := fun i hi => by
    simpa [h_step_7710 i hi, h_step_15689 i hi] using AuxNs1767.aux_lem_21941 hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have h_step_56042 : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [h_step_7710 i hi, h_step_7710 j hj] using
      (AuxNs1767.aux_lem_21941 hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).aux_lem_150
  have h_step_38579 : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [h_step_15689 i hi, h_step_15689 j hj] using
      (AuxNs1767.aux_lem_21941 hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).aux_lem_150
  have h_step_20017 : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [h_step_21384 i hi, h_step_21384 j hj] using
      (AuxNs1767.aux_lem_21941 h_step_48360 (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).aux_lem_150
  have h_step_43462 : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [h_step_7710 i hi, h_step_15689 j hj] using
      (AuxNs1767.aux_lem_21941 hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).aux_lem_150
  have h_step_41460 : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [h_step_7710 j hj, h_step_15689 i hi] using
      (AuxNs1767.aux_lem_21941 hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).aux_lem_150
  have h_step_20907 : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [h_step_21384 i hi, h_step_6234 j hj] using
      (AuxNs1767.aux_lem_21941 h_step_48360 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).aux_lem_150
  have h_step_53272 : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [h_step_21384 j hj, h_step_6234 i hi] using
      (AuxNs1767.aux_lem_21941 h_step_48360 (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).aux_lem_150
  have h_step_43746 : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [h_step_42483 i hi, h_step_43876 j hj] using
      (AuxNs1767.aux_lem_21941 h_step_51116 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).aux_lem_150
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat h_step_48360
  obtain ⟨K₃, hK₃, h_step_49666, -, -⟩ := D.flat h_step_51116
  have h_step_15143 : ∀ i < n, ∀ β, aux_sym_5666 p β → D.aux_sym_2265 β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_step_7710 i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have h_step_46234 : ∀ i < n, ∀ β, aux_sym_5666 p β → D.aux_sym_2265 β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_step_15689 i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have h_step_50083 : ∀ i < n, ∀ β, aux_sym_5666 p β → D.aux_sym_2265 β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [h_step_21384 i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have h_step_24981 : ∀ i < n, ∀ β, aux_sym_5666 p β → D.aux_sym_2265 β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [h_step_6234 i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have h_step_36459 : ∀ i < n, ∀ β, aux_sym_5666 p β → D.aux_sym_2265 β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_step_42483 i hi] using h_step_49666 β (0, ⟨i, hi⟩) hβ
  have h_step_696 : ∀ i < n, ∀ β, aux_sym_5666 p β → D.aux_sym_2265 β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_step_43876 i hi] using h_step_49666 β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, aux_sym_5666 p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, aux_sym_5666 p (α i - γ i) := fun i => (hα i).aux_sym_60 (hγ i).1
  have aux_sym_5513 : ∀ i, aux_sym_5666 p (γ i - α i) := fun i => (hγ i).aux_sym_60 (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i) fun ω => b * aux_sym_1611 p i (E₁ ω) + k * aux_sym_1611 p i (V ω)) =
      aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i) (g i) := by
    refine aux_sym_4366.aux_eq_lem_11186 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * aux_sym_1611 p i (E₁ ω) + k * aux_sym_1611 p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * aux_sym_1611 p i (E₁ ω) + k * aux_sym_1611 p i (V ω) = b * (aux_sym_1611 p i (E₁ ω) + κ * aux_sym_1611 p i (V ω))
      rw [h_step_53948, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.aux_sym_303 (hα i) (aux_sym_10248 i hi') hb]
  rw [hg']
  change dist ((aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i) (e i)) ⊞₂
      aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i) (f i))
      ((aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i) (g i)) ⊞₂
      aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i) (f i)) ^ 2 = _
  have aux_sym_10768 : (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i) (e i)) =
      (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i ⊓ γ i) (e i)) ⊞₂
        aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i - γ i) (e i) := by
    rw [← aux_lem_158 D hK₁ h_step_15143 aux_sym_2519 hμ hδ]
    exact aux_sym_4366.aux_eq_lem_11186 fun i _ => by rw [← eα i]
  have aux_sym_8766 : (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i) (f i)) =
      (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i ⊓ γ i) (f i)) ⊞₂
        aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i - α i) (f i) := by
    rw [← aux_lem_158 D hK₁ h_step_46234 aux_sym_1959 hμ aux_sym_5513]
    exact aux_sym_4366.aux_eq_lem_11186 fun i _ => by rw [← eγ i]
  have sA' : (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i) (g i)) =
      (aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i ⊓ γ i) (g i)) ⊞₂
        aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i - γ i) (g i) := by
    rw [← aux_lem_158 D hK₂ h_step_50083 aux_sym_10248 hμ hδ]
    exact aux_sym_4366.aux_eq_lem_11186 fun i _ => by rw [← eα i]
  rw [aux_sym_10768, aux_sym_8766, sA']
  set A₁ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i ⊓ γ i) (e i) with hA₁
  set A₂ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i - γ i) (e i) with hA₂
  set B₁ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i ⊓ γ i) (f i) with hB₁
  set B₂ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (γ i - α i) (f i) with hB₂
  set B₃ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i - γ i) (f i) with h_step_1611
  set C₁ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i ⊓ γ i) (g i) with hC₁
  set C₂ := aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := aux_mem_lem_32 D hK₁ h_step_15143 hμ
  have a₂ : A₂ ∈ K₁ := aux_mem_lem_32 D hK₁ h_step_15143 hδ
  have b₁ : B₁ ∈ K₁ := aux_mem_lem_32 D hK₁ h_step_46234 hμ
  have b₂ : B₂ ∈ K₁ := aux_mem_lem_32 D hK₁ h_step_46234 aux_sym_5513
  have b₃ : B₃ ∈ K₁ := aux_mem_lem_32 D hK₁ h_step_46234 hδ
  have c₁ : C₁ ∈ K₂ := aux_mem_lem_32 D hK₂ h_step_50083 hμ
  have c₂ : C₂ ∈ K₂ := aux_mem_lem_32 D hK₂ h_step_50083 hδ
  have b₁' : B₁ ∈ K₂ := aux_mem_lem_32 D hK₂ h_step_24981 hμ
  have b₂' : B₂ ∈ K₂ := aux_mem_lem_32 D hK₂ h_step_24981 aux_sym_5513
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [aux_sym_7494 A₁ A₂, hK₁.aux_lem_58 a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.aux_lem_58 a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [aux_sym_7494 C₁ C₂, hK₂.aux_lem_58 c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.aux_lem_58 c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← aux_lem_15722 D hK₂ h_step_50083 h_step_24981 hμ hμ, ← aux_lem_15722 D hK₁ h_step_15143 h_step_46234 hμ hμ]
    exact aux_sym_4366.aux_eq_lem_11186 fun i hi =>
      ((eq_of_zmod_nnreal_lem_91 D (h_step_17846 i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, h_step_1611, hA₂, ← aux_lem_15722 D hK₃ h_step_36459 h_step_696 hδ hδ, ← aux_lem_15722 D hK₁ h_step_15143 h_step_46234 hδ hδ]
    exact aux_sym_4366.aux_eq_lem_11186 fun i hi => (eq_of_zmod_nnreal_lem_91 D (h_step_17846 i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : aux_sym_6129 G (A₂ ⊞₂ C₂) = aux_sym_6129 G A₂ + aux_sym_6129 G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : aux_sym_6129 G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [aux_sym_876, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        finset_of_nnreal_lem_8 D hK₁ h_step_46234 h_step_15143 aux_sym_1959 aux_sym_2519 h_step_41460 hδ hμ, integral_finset_mem_of_nnreal_lem_2 D hK₁ h_step_46234 aux_sym_1959 h_step_38579 hδ hμ,
        integral_finset_mem_of_nnreal_lem_2 D hK₁ h_step_46234 aux_sym_1959 h_step_38579 hδ aux_sym_5513, hδδ', zero_add, add_zero]
    have l₂ : aux_sym_6129 G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [aux_sym_876, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        integral_finset_mem_of_nnreal_lem_2 D hK₂ h_step_50083 aux_sym_10248 h_step_20017 hδ hμ, finset_of_nnreal_lem_8 D hK₂ h_step_50083 h_step_24981 aux_sym_10248 aux_sym_1959 h_step_20907 hδ hμ,
        finset_of_nnreal_lem_8 D hK₂ h_step_50083 h_step_24981 aux_sym_10248 aux_sym_1959 h_step_20907 hδ aux_sym_5513, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := aux_sym_6944 G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := aux_mem_lem_32 D hK₃ h_step_36459 hδ
  have c₂' : C₂ ∈ K₃ := aux_mem_lem_32 D hK₃ h_step_696 hδ
  have hd : dist A₂ C₂ ^ 2 = aux_sym_2804 A₂ ^ 2 + aux_sym_2804 C₂ ^ 2 - 2 * aux_sym_6129 A₂ C₂ := by simp only [aux_sym_6129]; ring
  rw [hd, ← aux_sym_2604, ← aux_sym_2604, integral_finset_mem_of_nnreal_lem_2 D hK₃ h_step_36459 aux_sym_2519 h_step_56042 hδ hδ,
    integral_finset_mem_of_nnreal_lem_2 D hK₃ h_step_696 aux_sym_10248 h_step_20017 hδ hδ, finset_of_nnreal_lem_8 D hK₃ h_step_36459 h_step_696 aux_sym_2519 aux_sym_10248 h_step_43746 hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end aux_sym_9833.AuxNs1899
