module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixZmodEqZero
public import Proofs.Measure.MeasurableMeasureZmod32
public import Proofs.Measure.MeasurableMeasureMatrix9
public import Proofs.Measure.MeasurableMeasurePrimeEq3
public import Proofs.Measure.MeasureMatrixPrimeLe3
public import Proofs.Measure.MeasureMatrixDetEq14
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem aux_lem_21701 : AuxNs2909 (fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω) := by
  have h := aux_lem_18355 (p := p) (m := m) (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  simpa [aux_sym_2772, aux_sym_1256.aux_sym_53] using h

private theorem nnreal_lt_lem_5 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) =
      aux_sym_10075 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [aux_sym_10075, aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem nnreal_lt_lem_9 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    nnrealDef_51 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem aux_lem_22587 (n : ℕ) (U : Set ℝ) :
    auxDef_11061 p (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem nnreal_le_lem_35 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) (hfc : AuxNs3837 p (aux_sym_10075 c U)) :
    η.aux_sym_92 ≤ primeFinsetSumDef_8 p (m + 1) (aux_sym_10075 c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * primeSumDef p (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (aux_sym_10075 c U) ≤
      AuxNs4528.aux_sym_281 OnePoint.infty (x • zmodDef_173 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 (m := m) ι r α ω)) η) ∧
    (∀ y, nnrealDef_51 (m + 1) y → AuxNs3837 p (aux_sym_10075 y U) → nnrealDef_23 p (aux_sym_9676 U) (aux_sym_10075 y U) →
      primeSumDef p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) ≤ AuxNs4528.aux_sym_281 OnePoint.infty (zmodDef_173 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω)) η) ∧
    ∀ y, nnrealDef_51 (m + 1) y → AuxNs3837 p (aux_sym_10075 y U) → ∀ v : AuxNs269,
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v)) η = primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
  classical
  have aux_sym_5944 : AuxNs2909 (fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω) := aux_lem_21701 ι
  have h_step_14736 : MeasurableSet U := hU.measurableSet
  have ha : auxDef_3059 (m + 1) (aux_sym_10075 c U) := AuxNs6437.of_measurable_nnreal_lem_25 hc h_step_14736 hUI
  have h_step_46353 : auxDef_3059 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) := by
    rw [nnreal_lt_lem_5 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact AuxNs6437.of_measurable_nnreal_lem_25 (nnreal_lt_lem_9 _ _) h_step_14736 hUI
  have hdn : aux_sym_6129 (auxDef_3521 hφ (X := X) r).aux_sym_9054 (nnrealDef_52 (U := U) (m := m) S ι c) =
      primeSumDef p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (aux_sym_10075 c U) := by
    rw [(aux_eq_lem_2641 S ι hφ hU hUI ok hX).1, nnrealDef_52, ← aux_eq_lem_5180 S h_step_46353 (aux_lem_22587 (m + 1) U) aux_sym_5944 1]
    exact aux_eq_lem_2989 S h_step_46353 ha aux_sym_5944 (some 1)
  have aux_sym_10764 := AuxNs4647.aux_lem_32075 S ι hφ hU hUI ok hX hc hfc
  have aux_sym_8921 := AuxNs4647.of_measurable_lem_7 (r := r) h_step_14736 hUI hc
  refine ⟨?_, ?_, AuxNs4647.aux_le_lem_3700 S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : AuxNs4528.aux_sym_281 OnePoint.infty (zmodDef_173 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U))
        (fun ω α => aux_sym_2772 (m := m) ι r α ω)) η = primeSumDef p (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (aux_sym_10075 c U) := by
      rw [← (aux_eq_lem_2641 S ι hφ hU hUI ok hX).2, hη.fld_543, aux_sym_10764, neg_neg]
    have h1 := AuxNs4528.aux_lem_17396 η OnePoint.infty 0 (zmodDef_173 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U))
      (fun ω α => aux_sym_2772 (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [AuxNs4528.aux_eq_zero_lem_1836, aux_sym_4249.aux_sym_10020.AuxNs3948.eq_of_nnreal_lem_538 _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : aux_sym_7932 p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : aux_sym_7932 p) →
        aux_sym_6129 (zmodDef_159 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v) (η.aux_sym_347 (t : OnePoint (aux_sym_7932 p))) =
          primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
      intro t aux_sym_9449 aux_sym_799 htv
      have hf := hη.fib (Units.mk0 t aux_sym_9449) (by simpa using aux_sym_799)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact AuxNs4647.of_nnreal_lem_492 (Z := aux_sym_2772 (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy aux_sym_5944 _
      | some k =>
        simp only [Option.getD_some] at htv
        refine of_nnreal_lem_151 (Z := aux_sym_2772 (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy aux_sym_5944 ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (aux_sym_7932 p))).coeff 0 = t - (k : aux_sym_7932 p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (aux_sym_7932 p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
        (((v.getD 0 : ℤ) : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} : Set (OnePoint (aux_sym_7932 p))).Finite := by
      simp
    have aux_sym_398 : ∀ᶠ s in cofinite,
        aux_sym_6129 (zmodDef_159 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v) (η.aux_sym_347 s) =
          primeDef_70 p (m + 1) (aux_sym_10075 y U) (aux_sym_10075 c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ (zmodDef_159 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 (m := m) ι r α ω) v)) η
    simp only [AuxNs4528.aux_eq_lem_12057] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (aux_sym_398.mono fun s h => h.symm))

end aux_sym_10207.AuxNs829.AuxNs2881
