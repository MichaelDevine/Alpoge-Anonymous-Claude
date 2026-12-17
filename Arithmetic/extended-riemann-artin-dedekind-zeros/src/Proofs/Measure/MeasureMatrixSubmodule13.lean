module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs3775.MeasureMatrixNs20
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

section h_step_28160

variable {p : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)}

private theorem aux_lem_4278 (N : AuxNs5727 Ω) : N.AuxNs5301 0 := (N.aux_sym_2786.aux_sym_6701 0).2 (by simp)

private theorem of_nnreal_lem_136 {N : AuxNs5727 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.aux_sym_122 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.aux_sym_122 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using AuxNs5727.aux_sym_122.aux_lem_19617 (N := N) (p := p) (D := D) (aux_lem_4278 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [aux_sym_6440.aux_sym_10291 ha, aux_sym_6440.aux_sym_10291 ha, e]
    exact h1

private theorem of_nnreal_lem_127 {N : AuxNs5727 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : AuxNs3780 N p y) (a : ℝ≥0) :
    AuxNs3780 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => of_nnreal_lem_136 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem of_finset_lem_260 {N : AuxNs5727 Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, AuxNs3780 N p fun _ (_ : Unit) => u i) : AuxNs3780 N p fun _ (_ : Unit) => aux_sym_4518 s u := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact AuxNs3780.aux_lem_19617 fun _ _ => aux_lem_4278 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem eq_of_finset_lem_167 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    aux_sym_3844.aux_decl_926 φ (hφ Unit) (aux_sym_4518 s u) = aux_sym_4518 s fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp [aux_sym_3844.aux_eq_zero_lem_1355]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_3844.aux_sym_1736, ih]

private theorem sum_eq_of_zmod_finset_lem_4 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : aux_sym_1797) :
    aux_sym_1256.aux_sym_198 q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * aux_sym_1256.aux_sym_198 q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_1256.aux_sym_198]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_sym_1256.aux_lem_32335, aux_sym_1256.aux_eq_lem_4425]
    simp only [ih]

private def zmodSumDef (p r m : ℕ) (α : Fin (r + 1)) : aux_sym_7019 p m :=
  ∑ l : Fin (r + 1), matrixDef_314 r (1 : ZMod (p ^ (m + 1))) α l • (aux_sym_253 (l : ℕ) : aux_sym_7019 p m)

private theorem aux_eq_lem_4782 (r m : ℕ) (α : Fin (r + 1)) : zmodSumDef p r m α (α : ℕ) = 1 := by
  unfold zmodSumDef
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_314, aux_sym_253]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [aux_sym_253, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem aux_lem_4196 (r m : ℕ) (α : Fin (r + 1)) : auxDef_11798 (zmodSumDef p r m α) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodDef_53, Finsupp.mapRange_apply, aux_eq_lem_4782, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [aux_sym_1611] at h1

private theorem zmod_lem_52 (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => aux_sym_8814 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p m) ω) α) =
      aux_sym_4243 ι (zmodSumDef p r m α) := by
  funext ω
  simp only [aux_sym_4243, zmodSumDef, sum_eq_of_zmod_finset_lem_4, aux_sym_8814, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem eq_of_nnreal_lem_461 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U α j - aux_sym_10075 c U α (j + 1)) = (c α j - c α (j + 1)) • aux_sym_9676 U := by
  funext μ
  simp only [aux_sym_9833.aux_sym_23, aux_sym_10075, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [aux_sym_4249.AuxNs4096.aux_sym_9676, hμ]


private theorem of_finset_lem_116 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : AuxNs5727 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.AuxNs5301 (u α)) : N.AuxNs5301 (aux_sym_4518 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.AuxNs5301 (u α)) → N.AuxNs5301 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.aux_sym_2786.aux_sym_5039 N.aux_sym_2786.aux_sym_5519 0
    | cons a l ih =>
      intro hl
      exact N.aux_sym_2786.aux_lem_29127 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private def finsuppSumDef_14 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem aux_eq_lem_6936 (r : ℕ) (l : Fin (r + 1)) : finsuppSumDef_14 r (l : ℕ) = r := by
  unfold finsuppSumDef_14
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem aux_mem_lem_1483 (r m : ℕ) (α : Fin (r + 1)) : zmodSumDef p r m α ∈ finsuppDef_46 p m (finsuppSumDef_14 r) (r : ℤ) := by
  unfold zmodSumDef finsuppDef_46
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (aux_eq_lem_6936 r l)

private theorem aux_lem_31874 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    AuxNs5223 (finsuppSumDef_14 r) (aux_decl_292 (zmodSumDef p r m α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => aux_decl_292 (zmodSumDef p r m α) i ⊓ finsuppDef_46 p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (aux_mem_lem_1483 r m α)))

end h_step_28160

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

theorem finsupp_sum_eq_of_nnreal_lem_2 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) :
    ∃ y : Ω.F, (X.aux_decl_439 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).AuxNs5301 y ∧
      aux_sym_2222 hφ y = zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 1 := by
  classical
  have hγ : aux_sym_8188 p (aux_sym_9676 U) := of_measurable_lem_2 hU.measurableSet hUI
  refine ⟨aux_sym_4518 Finset.univ fun α : Fin (r + 1) => aux_sym_4518 (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (aux_decl_292 (zmodSumDef p r m α) (j + 1)), ?_, ?_⟩
  · exact of_finset_lem_116 _ _ _ fun α _ => of_finset_lem_116 _ _ _ fun j _ =>
      (X.aux_decl_439 _).aux_sym_2786.aux_sym_5039 (X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) (aux_lem_31874 r m α (j + 1))) _
  · show aux_sym_3844.aux_decl_926 φ (hφ Unit) _ = _
    rw [eq_of_finset_lem_167]
    unfold zmodDef_34 aux_sym_9833.Cone.aux_decl_413
    congr 1
    funext α
    rw [eq_of_finset_lem_167]
    unfold aux_sym_9833.zmodPrimeNnrealDef_6 aux_sym_4518
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (aux_decl_292 (zmodSumDef p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : auxDef_11798 (zmodSumDef p r m α) := aux_lem_4196 r m α
    have hE := zmod_lem_52 (p := p) ι r m α
    rw [aux_sym_3844.aux_sym_10195, hX (aux_decl_292 (zmodSumDef p r m α) (j + 1)) (Or.inl hN), S.aux_eq_lem_9022 hN, S.aux_eq_lem_15536 hγ hu hj',
      eq_of_nnreal_lem_461 hUI, ← S.aux_eq_lem_8545 hγ _ hj' (aux_lem_10788 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end aux_sym_10207.AuxNs829.AuxNs3775.MeasureMatrixNs20
