module
public import Proofs.WittVector.MeasureWittMatrix11
public import Proofs.Measure.MeasureZmodPrime74
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Submodule.SubmodulePrimeNnreal4
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.ZMod.ZmodPrimeFinset4
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Measure.MeasureFilterEnnrealEq11
public import Proofs.Measure.MeasureMatrixSubmodule10
public import Proofs.Measure.MeasurableMeasureSubmodule5
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureSubmoduleLinearMap17

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs829.AuxNs2881.AuxNs5371.MeasureMatrixNs47
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

theorem eq_of_finset_lem_184 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {σ : Type} {s : Finset σ} {u v : σ → M.F}
    (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  unfold aux_sym_4518
  rw [List.map_congr_left (fun i hi => h i (Finset.mem_toList.1 hi))]

theorem eq_of_finset_lem_79 {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ)
    {σ : Type} (s : Finset σ) (u : σ → M.F) : aux_sym_2222 h (aux_sym_4518 s u) = aux_sym_4518 s fun i => aux_sym_2222 h (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact aux_sym_3844.aux_eq_zero_lem_1355 _ _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (aux_sym_3844.aux_sym_1736 _ _ _ _).trans (congrArg (aux_sym_2222 h (u i) ⊞₂ ·) ih)

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_28518 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} (N : AuxNs5727 Ω) : N.AuxNs5301 0 := (N.aux_sym_2786.aux_sym_6701 0).2 (by simp)

theorem of_nnreal_lem_40 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.aux_sym_122 p D c y) (hc : 0 ≤ c)
    (a : ℝ≥0) : N.aux_sym_122 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using AuxNs5727.aux_sym_122.aux_lem_19617 (N := N) (p := p) (D := D) (aux_lem_28518 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [aux_sym_6440.aux_sym_10291 ha, aux_sym_6440.aux_sym_10291 ha, e]
    exact h1

theorem of_nnreal_lem_466 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 Ω} {y : Ω.F} (h : AuxNs3780 N p fun _ (_ : Unit) => y) (a : ℝ≥0) :
    AuxNs3780 N p fun _ (_ : Unit) => a • y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => of_nnreal_lem_40 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem of_finset_lem_133 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 Ω} {σ : Type} (s : Finset σ) {u : σ → Ω.F}
    (h : ∀ i, AuxNs3780 N p fun _ (_ : Unit) => u i) : AuxNs3780 N p fun _ (_ : Unit) => aux_sym_4518 s u := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact AuxNs3780.aux_lem_19617 fun _ _ => aux_lem_28518 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (h i).box ih

theorem aux_lem_15841 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M} {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) {y : M.F}
    (hy : AuxNs3780 N p fun _ (_ : Unit) => y) : AuxNs3780 (N.map h) p fun _ (_ : Unit) => aux_sym_2222 h y := by
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, hc.mono fun D hD i => (AuxNs5727.aux_sym_122.aux_iff_lem_23 h).2 (hD i)⟩

def aux_sym_9279 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : aux_sym_7019 p m :=
  ∑ l : Fin (r + 1), (((l : ℕ).choose (i : ℕ) : ℕ) : ZMod (p ^ (m + 1))) • (aux_sym_253 l : aux_sym_7019 p m)

theorem aux_eq_lem_10498 {m : ℕ} (r : ℕ) (i : Fin (r + 1)) : (aux_sym_9279 (p := p) (m := m) r i) i = 1 := by
  simp [aux_sym_9279, Finsupp.finset_sum_apply, Finsupp.single_apply, Fin.val_inj]

theorem zmod_lem_9 {m : ℕ} (ι : ℕ ↪ ℕ) (r : ℕ) (i : Fin (r + 1)) :
    (fun ω => aux_sym_8814 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => aux_sym_2772 (p := p) (m := m) ι r β ω) i) =
      aux_sym_4243 ι (aux_sym_9279 (p := p) (m := m) r i) := by
  funext ω
  rw [aux_sym_9279, aux_sym_4243, aux_sym_7945.aux_lem_17585]
  simp [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct, aux_sym_2772, aux_sym_4249.aux_sym_1256.aux_sym_378]

theorem eq_of_nnreal_lem_504 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (i : Fin (r + 1)) (k : ℕ) :
    aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U i k - aux_sym_10075 c U i (k + 1)) = (c i k - c i (k + 1)) • aux_sym_4249.AuxNs4096.aux_sym_9676 U := by
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, aux_sym_10075, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have hU : μ ∉ U := fun h => hμ (hUI h)
    simp [aux_sym_9833.aux_sym_23, hμ, aux_sym_4249.AuxNs4096.aux_sym_9676, hU]

end aux_sym_10207.AuxNs829.AuxNs2881.AuxNs5371.MeasureMatrixNs47

namespace aux_sym_10207.AuxNs829.AuxNs2881.AuxNs5371
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_lem_31597 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c) :
    AuxNs3780 (auxDef_3521 hφ (X := X) r) p fun _ (_ : Unit) => zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1 := by
  classical
  have hcell : ∀ α : Fin (r + 1), ∀ k ∈ Finset.range (m + 1),
      S.G (aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U α k - aux_sym_10075 c U α (k + 1))) (m + 1) (k + 1)
          (fun ω => aux_sym_8814 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun β => aux_sym_2772 ι r β ω) α) =
        aux_sym_2222 hφ ((c α k - c α (k + 1)) • X.ζ (aux_decl_292 (MeasureMatrixNs47.aux_sym_9279 (p := p) (m := m) r α) (k + 1))) := by
    intro α k hk
    have hk' : k + 1 ≤ m + 1 := by have := Finset.mem_range.1 hk; omega
    have hu : auxDef_11798 (MeasureMatrixNs47.aux_sym_9279 (p := p) (m := m) r α) := aux_lem_21015 (MeasureMatrixNs47.aux_eq_lem_10498 r α)
    have hfg : (aux_decl_292 (MeasureMatrixNs47.aux_sym_9279 (p := p) (m := m) r α) (k + 1)).FG := Submodule.fg_span_singleton _
    rw [MeasureMatrixNs47.eq_of_nnreal_lem_504 hUI, MeasureMatrixNs47.zmod_lem_9]
    show _ = aux_sym_3844.aux_decl_926 φ (hφ Unit) _
    rw [aux_sym_3844.aux_sym_10195, hX _ (Or.inl hfg), S.aux_eq_lem_9022 hfg, S.aux_eq_lem_15536 ok.pf hu hk',
      S.aux_eq_lem_8545 ok.pf _ hk' (aux_lem_10788 (ι := ι) hu)]
  have key : zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1 =
      aux_sym_2222 hφ (aux_sym_4518 Finset.univ fun α : Fin (r + 1) => aux_sym_4518 (Finset.range (m + 1)) fun k =>
        (c α k - c α (k + 1)) • X.ζ (aux_decl_292 (MeasureMatrixNs47.aux_sym_9279 (p := p) (m := m) r α) (k + 1))) := by
    rw [MeasureMatrixNs47.eq_of_finset_lem_79, zmodDef_34, aux_sym_9833.Cone.aux_decl_413]
    refine MeasureMatrixNs47.eq_of_finset_lem_184 fun α _ => ?_
    rw [MeasureMatrixNs47.eq_of_finset_lem_79, aux_sym_9833.zmodPrimeNnrealDef_6]
    exact MeasureMatrixNs47.eq_of_finset_lem_184 (hcell α)
  rw [key]
  exact MeasureMatrixNs47.aux_lem_15841 (N := X.aux_decl_439 (-finsuppSumDef_6 r)) hφ
    (MeasureMatrixNs47.of_finset_lem_133 _ fun α => MeasureMatrixNs47.of_finset_lem_133 _ fun k => MeasureMatrixNs47.of_nnreal_lem_466 (aux_sym_10207.AuxNs829.aux_lem_20425 X _ _ _) _)

end aux_sym_10207.AuxNs829.AuxNs2881.AuxNs5371

end
