module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasureMatrixSubmoduleEq7
public import Proofs.Measure.MeasureMatrixDet22
import Proofs.Measure.MeasureSubmoduleLinIndepLe5
import Proofs.Measure.MeasurableMeasureIntegral80

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881.AuxNs4303
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem aux_lem_26336 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := by
  have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [aux_sym_2772]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

omit [NeZero p] in
private theorem eventually_filter_lem_28 {P : OnePoint (aux_sym_7932 p) → Prop}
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

private theorem nnreal_lt_lem_10 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) =
      aux_sym_10075 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [aux_sym_10075, aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem nnreal_lt_lem (k : Fin (r + 1) → ℕ) (n : ℕ) :
    nnrealDef_51 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem aux_lem_19524 (n : ℕ) (U : Set ℝ) :
    auxDef_11061 p (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem aux_eq_lem_4853 {n : ℕ} {a b b' : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b)
    (hb' : auxDef_3059 n b') : primeSumDef p n (b + b') a = primeSumDef p n b a + primeSumDef p n b' a := by
  unfold primeSumDef
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => aux_sym_9833.eq_of_nnreal_lem_260 (hb i) (hb' i) (ha i)

theorem aux_sym_2285 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, nnrealDef_51 (m + 1) y → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) ≤
        AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have aux_sym_5944 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := aux_lem_26336 ι
  have h_step_14736 : MeasurableSet U := hU.measurableSet
  have hk : nnrealDef_51 (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := nnreal_lt_lem (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have h_step_53039 : (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) = aux_sym_10075 (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := nnreal_lt_lem_10 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : nnrealDef_51 (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : aux_sym_10075 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) := by
    rw [h_step_53039]
    funext i j μ
    simp only [aux_sym_10075, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have h_step_4636 : auxDef_3059 (m + 1) (aux_sym_10075 y U) := AuxNs6437.of_measurable_nnreal_lem_25 hy h_step_14736 hUI
  have h_step_13241 : auxDef_3059 (m + 1) (aux_sym_10075 c U) := AuxNs6437.of_measurable_nnreal_lem_25 hc h_step_14736 hUI
  have hTi : auxDef_3059 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) := by
    rw [h_step_53039]
    exact AuxNs6437.of_measurable_nnreal_lem_25 hk h_step_14736 hUI
  have hTs : auxDef_3059 (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) := by
    rw [← hsum]
    exact AuxNs6437.of_measurable_nnreal_lem_25 hy2 h_step_14736 hUI
  have h_step_2895 : auxDef_11061 p (aux_sym_10075 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [aux_sym_10075, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have h_step_39347 : auxDef_11061 p (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) := by
    rw [← hsum]
    exact h_step_2895
  have h_step_6058 : zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 =
      zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 ⊞₂ zmodDef_34 S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 :=
    aux_eq_lem_12746 S h_step_4636 hTi aux_sym_5944 (some 0)
  have h_step_29190 := (aux_eq_lem_2641 S ι hφ (r := r) hU hUI ok hX).1
  have h_step_1592 := MeasureMatrixNs23.of_nnreal_lem_484 S ι hφ hU hUI ok hX hy
  have h_step_33655 : (auxDef_3521 hφ (X := X) r).up ⊞₂ zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 =
      zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0 := by
    have hcan := (auxDef_3521 hφ (X := X) r).aux_sym_2786.symm.aux_eq_lem_8972 h_step_1592.symm
    rw [h_step_6058, ← h_step_29190, aux_sym_7494]
    exact hcan
  have h_step_18177 : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 →
      aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) (η.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) =
        primeSumDef p (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (aux_sym_10075 c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact MeasureMatrixNs3.of_nnreal_lem_426 S hU hUI ok hξ hc hy2 h_step_2895 aux_sym_5944
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ (zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0)) η
  simp only [AuxNs4528.aux_eq_lem_12057] at hlim
  have aux_sym_398 : ∀ᶠ t in Filter.cofinite,
      aux_sym_6129 (zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0) (η.aux_sym_347 t) = primeSumDef p (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (aux_sym_10075 c U) :=
    eventually_filter_lem_28 h_step_18177
  have h_step_44339 : aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0)) η = primeSumDef p (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (aux_sym_10075 c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (aux_sym_398.mono fun s h => h.symm))
  have hdn : aux_sym_6129 (auxDef_3521 hφ (X := X) r).aux_sym_9054 (nnrealDef_52 (U := U) (m := m) S ι c) = primeSumDef p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (aux_sym_10075 c U) := by
    rw [h_step_29190, nnrealDef_52, ← aux_eq_lem_5180 S hTi (aux_lem_19524 (m + 1) U) aux_sym_5944 1]
    exact aux_eq_lem_2989 S hTi h_step_13241 aux_sym_5944 (some 1)
  have h_step_14546 := aux_eq_lem_4853 (p := p) h_step_13241 h_step_4636 hTi
  have aux_sym_903 := AuxNs4528.aux_le_lem_10053 η ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (auxDef_3521 hφ (X := X) r).up
    (zmodDef_34 S (m + 1) (aux_sym_10075 y U + (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))) (fun ω α => aux_sym_2772 (m := m) ι r α ω) 0)
  rw [h_step_33655, hη.aux_sym_2285, h_step_44339, hdn, h_step_14546] at aux_sym_903
  linarith

end aux_sym_10207.AuxNs829.AuxNs2881.AuxNs4303
