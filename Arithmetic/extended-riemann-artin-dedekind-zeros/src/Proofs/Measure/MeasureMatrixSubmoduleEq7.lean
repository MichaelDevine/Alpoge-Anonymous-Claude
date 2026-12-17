module
public import Proofs.WittVector.MeasureWittMatrix11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs23
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

section AuxNs5072

variable {p : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)}

private theorem aux_eq_lem_8084 {R : Type*} [CommRing R] (r : ℕ) : matrixDef_314 r (0 : R) = 1 := by
  ext i l
  simp only [matrixDef_314, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem aux_eq_lem_11112 {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    aux_sym_8814 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [aux_sym_8814, aux_eq_lem_8084]

private theorem aux_eq_lem_5071 (r : ℕ) (l : Fin (r + 1)) : finsuppSumDef_6 r (l : ℕ) = l := by
  unfold finsuppSumDef_6
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem aux_mem_lem_1268 (r m : ℕ) (α : Fin (r + 1)) :
    (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ∈ finsuppDef_46 p m (-finsuppSumDef_6 r) (-(α : ℤ)) := by
  unfold finsuppDef_46
  simp only [aux_sym_253]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-finsuppSumDef_6 r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, aux_eq_lem_5071]

private theorem aux_lem_16913 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    AuxNs5223 (-finsuppSumDef_6 r) (aux_decl_292 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => aux_decl_292 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) i ⊓ finsuppDef_46 p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (aux_mem_lem_1268 r m α)))

private theorem aux_lem_29658 (m : ℕ) (a : ℕ) : auxDef_11798 (aux_sym_253 a : aux_sym_7019 p m) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [zmodDef_53, aux_sym_253, aux_sym_1611] at h1

private theorem of_finset_lem_208 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : AuxNs5727 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.AuxNs5301 (u α)) : N.AuxNs5301 (aux_sym_4518 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.AuxNs5301 (u α)) → N.AuxNs5301 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.aux_sym_2786.aux_sym_5039 N.aux_sym_2786.aux_sym_5519 0
    | cons a l ih =>
      intro hl
      exact N.aux_sym_2786.aux_lem_29127 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem eq_of_finset_lem_424 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    aux_sym_3844.aux_decl_926 φ (hφ Unit) (aux_sym_4518 s u) = aux_sym_4518 s fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp [aux_sym_3844.aux_eq_zero_lem_1355]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_3844.aux_sym_1736, ih]

private theorem eq_of_nnreal_lem_375 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U α j - aux_sym_10075 c U α (j + 1)) = (c α j - c α (j + 1)) • aux_sym_9676 U := by
  funext μ
  simp only [aux_sym_9833.aux_sym_23, aux_sym_10075, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [aux_sym_4249.AuxNs4096.aux_sym_9676, hμ]

end AuxNs5072

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

theorem of_nnreal_lem_484 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : nnrealDef_51 (m + 1) y) :
    aux_sym_6440.AuxNs5301 (auxDef_3521 hφ (X := X) r).up (auxDef_3521 hφ (X := X) r).aux_sym_9054
      (zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 ι r α ω) 0) := by
  classical
  have hγ : aux_sym_8188 p (aux_sym_9676 U) := of_measurable_lem_2 hU.measurableSet hUI
  have h_step_1592 : (X.aux_decl_439 (-finsuppSumDef_6 r)).AuxNs5301 (aux_sym_4518 Finset.univ fun α : Fin (r + 1) =>
      aux_sym_4518 (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (aux_decl_292 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) (j + 1))) :=
    of_finset_lem_208 _ _ _ fun α _ => of_finset_lem_208 _ _ _ fun j _ =>
      (X.aux_decl_439 _).aux_sym_2786.aux_sym_5039 (X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) (aux_lem_16913 r m α (j + 1))) _
  have h_step_5657 : aux_sym_3844.aux_decl_926 φ (hφ Unit) (aux_sym_4518 Finset.univ fun α : Fin (r + 1) =>
      aux_sym_4518 (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (aux_decl_292 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) (j + 1))) =
      zmodDef_34 S (m + 1) (aux_sym_10075 y U) (fun ω α => aux_sym_2772 ι r α ω) 0 := by
    rw [eq_of_finset_lem_424]
    unfold zmodDef_34 aux_sym_9833.Cone.aux_decl_413
    congr 1
    funext α
    rw [eq_of_finset_lem_424]
    unfold aux_sym_9833.zmodPrimeNnrealDef_6 aux_sym_4518
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (aux_decl_292 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : auxDef_11798 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) := aux_lem_29658 m _
    have hE : (fun ω => aux_sym_8814 ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => aux_sym_2772 ι r l ω) α) =
        aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) := by
      funext ω
      rw [aux_eq_lem_11112]
      rfl
    rw [aux_sym_3844.aux_sym_10195, hX (aux_decl_292 (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) (j + 1)) (Or.inl hN), S.aux_eq_lem_9022 hN, S.aux_eq_lem_15536 hγ hu hj',
      eq_of_nnreal_lem_375 hUI, ← S.aux_eq_lem_8545 hγ _ hj' (aux_lem_10788 (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← h_step_5657]
  exact (aux_sym_1256.aux_lem_13510 φ (hφ Unit)).2 h_step_1592

end aux_sym_10207.AuxNs829.MeasureMatrixNs23
