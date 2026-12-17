module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Measure.MeasureSubmoduleLinIndepLe5
public import Proofs.Measure.MeasureFilterEnnrealEq11
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Submodule.SubmodulePrimeNnreal4
public import Proofs.Topology.PrimeEventuallyFilter9
public import Proofs.Submodule.SubmoduleZmodPrime8

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs829.MeasureMatrixNs29
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem aux_eq_lem_2083 (v : aux_sym_7019 p m) : aux_sym_4249.AuxNs4096.aux_decl_292 v (m + 1) = aux_sym_251 v := by
  unfold aux_sym_4249.AuxNs4096.aux_decl_292
  simp

omit [Fact p.Prime] in
theorem aux_eq_lem_4179 (v : aux_sym_7019 p m) : aux_sym_4249.AuxNs4096.aux_decl_292 v 0 = ⊥ := by
  unfold aux_sym_4249.AuxNs4096.aux_decl_292
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem aux_lem_6608 (l : ℕ) : AuxStruct11 (1 : aux_sym_2902 p m) (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold aux_decl_431
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [AuxNs1518.aux_lem_32901, aux_eq_lem_2083]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, AuxNs1518.aux_lem_32901, aux_eq_lem_2083]
    · simp [h, aux_eq_lem_4179]

theorem aux_lem_17232 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aux_sym_8814 (0 : R) Z = Z := by
  funext i
  simp only [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem aux_eq_zero_lem_2037 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (z : X) : aux_sym_6129 z (0 : X) = 0 := by
  simp [aux_sym_6129, aux_sym_2804]

theorem finsupp_sum_eq_lem_2 {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem eq_of_finset_lem_145 {R : Type} [CommRing R] {M N : aux_sym_3844.{0} R} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (h : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : aux_sym_3844.aux_decl_926 φ h (aux_sym_4518 s u) = aux_sym_4518 s fun l => aux_sym_3844.aux_decl_926 φ h (u l) := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp [aux_sym_3844.aux_eq_zero_lem_1355]
  | cons l L ih => simp [aux_sym_3844.aux_sym_1736, ih]

end aux_sym_10207.AuxNs829.MeasureMatrixNs29

namespace aux_sym_10207.AuxNs829.AuxNs3775
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

theorem finsupp_sum_lem_3 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (b : Fin (r + 1) → ℕ) :
    zmodDef_34 S (m + 1) (fun i => b i • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 0 =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : aux_sym_8188 p (aux_sym_9676 U) := ok.pf
  have h_step_11735 := S.aux_lem_24436 ok (ι := ι) (1 : aux_sym_2902 p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) ∈
      {y | Cone (S.aux_sym_10683 (aux_sym_9676 U) lam ι '' {N | AuxStruct11 (1 : aux_sym_2902 p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, MeasureMatrixNs29.aux_lem_6608 l, rfl⟩)
  have h_step_8435 : ∀ α : Fin (r + 1), aux_sym_9833.zmodPrimeNnrealDef_6 S (m + 1) (b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))
      (fun ω => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) = ((b α : ℕ) : ℝ≥0) • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m)) := by
    intro α
    have hE : AuxNs2909 (fun ω => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) := aux_lem_19671
    have htop : S.G (aux_sym_9833.aux_sym_23 p ((b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) m -
        (b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (m + 1))) (m + 1) (m + 1) (fun ω => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m)) := by
      have e1 : aux_sym_9833.aux_sym_23 p ((b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) m -
          (b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • aux_sym_9676 U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [aux_sym_9833.aux_sym_23, aux_sym_9833.Cone.auxDef_5939, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : aux_sym_9676 U μ = 0 := Set.indicator_of_notMem hμ _
          simp [aux_sym_9833.aux_sym_23, aux_sym_9833.Cone.auxDef_5939, Set.indicator_apply, h0]
      rw [e1, S.aux_eq_lem_8545 hpf _ le_rfl hE, ← S.aux_eq_lem_15536 hpf aux_lem_29658 le_rfl, MeasureMatrixNs29.aux_eq_lem_2083,
        S.aux_eq_lem_9022 (Submodule.fg_span_singleton _)]
    unfold aux_sym_9833.zmodPrimeNnrealDef_6
    rw [h_step_11735.aux_eq_lem_3505 (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : aux_sym_9833.aux_sym_23 p ((b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) j -
          (b α • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (j + 1)) = (0 : ℝ≥0) • aux_sym_9676 U := by
        funext μ
        simp [aux_sym_9833.aux_sym_23, aux_sym_9833.Cone.auxDef_5939, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.aux_eq_lem_8545 hpf _ (by omega) hE, aux_sym_10020.zero_smul']
  have hL : zmodDef_34 S (m + 1) (fun i => b i • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))
      (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 0 =
      aux_sym_4518 Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m)) := by
    unfold zmodDef_34 aux_sym_9833.Cone.aux_decl_413
    simp only [Int.cast_zero, MeasureMatrixNs29.aux_lem_17232]
    exact congrArg _ (funext h_step_8435)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with h_step_4589
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [h_step_4589, MeasureMatrixNs29.finsupp_sum_eq_lem_2]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 k).up =
      aux_sym_4518 k.support fun l => ((k l).toNat : ℝ≥0) • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) := by
    rw [nnreal_eq_lem_11 X hk, MeasureMatrixNs29.eq_of_finset_lem_145]
    refine aux_eq_lem_11186 fun l _ => ?_
    rw [aux_sym_3844.aux_sym_10195, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine h_step_11735.ext (h_step_11735.aux_mem_lem_868 fun α _ => hmem _ _) (h_step_11735.aux_mem_lem_868 fun l _ => hmem _ _) fun z hz => ?_
  rw [h_step_11735.sum_lem_175 hz fun α _ => hmem _ _, h_step_11735.sum_lem_175 hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [h_step_4589, MeasureMatrixNs29.finsupp_sum_eq_lem_2]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [aux_sym_10020.zero_smul', MeasureMatrixNs29.aux_eq_zero_lem_2037]

end aux_sym_10207.AuxNs829.AuxNs3775
