module

public import Proofs.WittVector.MeasurableMeasureWitt
public import Proofs.Measure.MeasureMatrixPrime10
public import Proofs.Measure.MeasureMatrixZmodEqZero
public import Proofs.Measure.MeasurableMeasureZmod32
import Proofs.Measure.MeasureSubmoduleLinIndepLe5
import Proofs.Submodule.SubmoduleLinearMapZmod19
import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_lem_19081 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := by
  have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [aux_sym_2772]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

omit [NeZero p] in
theorem eventually_filter_lem_8 {P : OnePoint (aux_sym_7932 p) → Prop}
    (h : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → P ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} :
    Set (OnePoint (aux_sym_7932 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem aux_le_lem_2634 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, nnrealDef_51 (m + 1) y → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) ≤
        AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) η) ∧
    (nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 c U) →
      η.aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) ∧
    aux_sym_2804 η ^ 2 = primeSumDef p (m + 1) (aux_sym_10075 c U) (aux_sym_10075 c U) ∧
    (∀ s, aux_sym_34 (fun (ω : aux_sym_1797) (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω) (η.aux_sym_347 s)) ∧
    (∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η) ∧
    ∀ B : aux_sym_788, -aux_sym_8858 p (m + 1) (aux_sym_10075 c U) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η := by
  classical
  have aux_sym_5944 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := aux_lem_19081 ι
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := AuxNs4303.aux_sym_2285 S ι hφ hU hUI ok hξ hX hc hη
  have h_step_14260 : aux_sym_2804 η ^ 2 = primeSumDef p (m + 1) (aux_sym_10075 c U) (aux_sym_10075 c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7932 p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← AuxNs4528.aux_eq_lem_8989 η ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ← aux_sym_2604, hf]
    exact of_nnreal_lem_52 S hU hUI ok hξ hc hc aux_sym_5944 _
  have hT : auxDef_3059 (m + 1) (aux_sym_10075 c U) := AuxNs6437.of_measurable_nnreal_lem_25 hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, h_step_14260, AuxNs4303.aux_sym_35 S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := AuxNs4528.aux_le_lem_9326 η ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
      (zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0)
    have aux_sym_10464 : aux_sym_2804 (zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) ^ 2 =
        primeSumDef p (m + 1) (aux_sym_10075 c U) (aux_sym_10075 c U) := by
      rw [← aux_sym_2604]
      exact aux_eq_lem_2989 S hT hT aux_sym_5944 (some 0)
    have hf : aux_sym_2804 (η.aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) ^ 2 = primeSumDef p (m + 1) (aux_sym_10075 c U) (aux_sym_10075 c U) := by
      rw [AuxNs4528.aux_eq_lem_8989]
      exact h_step_14260
    apply aux_sym_10020.AuxNs3948.aux_eq_lem_10541
    rw [hf, aux_sym_10464, aux_sym_876]
    linarith
  · refine ge_of_tendsto (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ u) η) (eventually_filter_lem_8 fun s hs => ?_)
    rw [AuxNs4528.aux_eq_lem_12057, hη.fib s hs, aux_sym_876]
    exact aux_le_lem_8794 S hU hUI ok hξ hc aux_sym_5944 _ hu
  · refine ge_of_tendsto (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η) (eventually_filter_lem_8 fun s hs => ?_)
    rw [AuxNs4528.aux_eq_lem_12057, hη.fib s hs, aux_sym_876]
    exact aux_le_lem_7148 S hU hUI ok hξ hc aux_sym_5944 _ B

end aux_sym_10207.AuxNs829.AuxNs2881
