module

public import Proofs.Measure.MeasurableMeasureIntegrableDefs
public import Proofs.Finset.FinsetMod17

@[expose] public section

open Set
noncomputable section
namespace aux_sym_4249.AuxNs6200
open aux_sym_1917
set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : aux_sym_1917 N} {Y Y' : aux_sym_384 N}

def aux_sym_8338 (I : Finset N) (x : aux_sym_1917 N) (t : ℝ) : ℝ := aux_sym_6188 I (x.aux_decl_158 I t)

theorem eq_of_finset_lem_277 (x : aux_sym_1917 N) (I : Finset N) : x.aux_sym_217 I = auxDef_14205 (aux_sym_8338 I x) := rfl

theorem aux_decl_740 (h : x.AuxNs6217 I) : AuxNs224 (aux_sym_6188 I (aux_sym_3124 I)) (aux_sym_8338 I x) where
  anti _ _ st := le_of_finset_lem_111 I (aux_lem_7015 h st)
  left t := (h.left t).imp fun _ aux_sym_3679 => ⟨aux_sym_3679.1, fun s hs => by rw [aux_sym_8338, aux_sym_8338, aux_sym_1917.aux_decl_158, aux_sym_3679.2 s hs, aux_sym_1917.aux_decl_158]⟩
  low := h.low.imp fun a ha t ht => by
    rw [aux_sym_8338, aux_sym_1917.aux_decl_158, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [aux_sym_8338, aux_sym_1917.aux_decl_158, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, eq_zero_of_finset_lem_53]

theorem integral_eq_lem_2 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), u r = v r) :
    ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), u r = ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (le_of_finset_lem_73 _ _)] at hr))

section AuxNs896
variable {r : ℝ}

theorem aux_eq_lem_4668 (x : aux_sym_1917 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.aux_sym_226 ξ).aux_sym_217 I r = ξ * x.aux_sym_217 I r := by
  rw [aux_sym_1917.aux_sym_217, aux_sym_1917.aux_sym_217, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem aux_eq_lem_15975 (h : x.AuxNs6217 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) :
    (x.lift ϱ I).aux_sym_217 I r = ϱ + x.aux_sym_217 I r :=
  aux_eq_lem_1642 (e := aux_sym_8338 I (x.lift ϱ I)) fun t => by
    rw [aux_sym_8338, aux_eq_lem_9700, ← sub_le_iff_le_add', eq_of_finset_lem_277, (aux_decl_740 h).aux_iff_lem_2106 hr, aux_sym_8338]

theorem aux_eq_lem_14456 {a : ℝ} (h : ∀ t, x.aux_decl_158 I t = if t ≤ a then aux_sym_3124 I else ⊤)
    (hr : r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) : x.aux_sym_217 I r = a :=
  aux_eq_lem_1642 (e := aux_sym_8338 I x) fun t => by
    rw [aux_sym_8338, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [eq_zero_of_finset_lem_53]; exact hr.1.not_ge) ht

theorem aux_le_lem_10331 (h : Y.aux_sym_7508 I) (hr : r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) :
    (F Y).aux_sym_217 I r = if r ≤ aux_sym_6188 I Y then 1 else 0 :=
  aux_eq_lem_1642 (e := aux_sym_8338 I (F Y)) fun t => by
    rw [aux_sym_8338, aux_le_lem_4363 h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [eq_zero_of_finset_lem_53]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [eq_zero_of_finset_lem_53]; exact hr.1.not_ge) ‹_›

theorem aux_eq_lem_6615 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) : (x.move g).aux_sym_217 I = x.aux_sym_217 I := by
  funext r
  simp only [aux_sym_1917.aux_sym_217, aux_eq_lem_11063 hg, (hg.aux_eq_lem_6048 (of_finset_lem_96 x I _)).2]

end AuxNs896

theorem aux_eq_zero_lem_1845 (x : aux_sym_1917 N) : aux_sym_4755 I x aux_sym_256 = 0 := by
  rw [aux_sym_4755, integral_eq_lem_2 (v := fun _ => 0) fun r hr => by rw [aux_eq_lem_14456 aux_le_lem_1916 hr, mul_zero],
    intervalIntegral.integral_zero]

theorem aux_eq_lem_12805 (h : Y.aux_sym_7508 I) (le : Y ≤ Y') : aux_sym_4755 I (F Y) (F Y') = aux_sym_6188 I Y' := by
  have h' : Y'.aux_sym_7508 I := h.trans le
  have val : ∀ r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), (F Y).aux_sym_217 I r * (F Y').aux_sym_217 I r =
      indicator {r | r ≤ aux_sym_6188 I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [aux_le_lem_10331 h hr, aux_le_lem_10331 h' hr, indicator_apply]
    by_cases hr' : r ≤ aux_sym_6188 I Y'
    · simp [hr', hr'.trans (le_of_finset_lem_111 I le)]
    · simp [hr']
  rw [aux_sym_4755, integral_eq_lem_2 val, intervalIntegral.integral_indicator ⟨le_of_finset_lem_73 _ _, le_of_finset_lem_111 I h'⟩]
  simp

theorem aux_eq_lem_5404 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') (t : ℝ) :
    aux_sym_8338 (I ∪ I') (x.add x') t = aux_sym_8338 I x t + aux_sym_8338 I' x' t := by
  rw [aux_sym_8338, aux_eq_lem_3444 h h' hd, aux_eq_lem_1216 hd (of_finset_lem_96 _ _ _) (of_finset_lem_96 _ _ _), aux_sym_8338, aux_sym_8338]

theorem aux_eq_lem_13171 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    aux_sym_4755 (I ∪ I') (x.add x') (x.add x') = aux_sym_4755 I x x + aux_sym_4755 I' x' x' :=
  (aux_decl_740 h).integral_lem_9 (aux_decl_740 h') (aux_decl_740 (h.add h' hd)) (aux_eq_lem_5404 h h' hd)

theorem aux_le_lem_1604 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (hd : Disjoint I D) (hc : AuxNs6159 (I ∪ D) x x')
    (hD : aux_sym_6188 D (aux_sym_3124 D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.aux_decl_158 I s ≤ x'.aux_decl_158 I t := by
  have comp := hc.2.2 s t
  rw [aux_eq_lem_16512 h hd, aux_eq_lem_16512 h' hd, aux_le_lem_1916, aux_le_lem_1916, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact aux_le_lem_8482 (of_finset_lem_96 _ _ _) (of_finset_lem_96 _ _ _) hd le
  · have top : ⊤ ≤ aux_sym_3124 D := aux_le_lem_8482 le_top le_rfl hd.symm
      (inf_le_right.trans ((of_finset_lem_96 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, eq_zero_of_finset_lem_53]) hD

theorem aux_lem_12108 (h : AuxNs6159 I x x') : AuxNs6159 I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem aux_eq_lem_7480 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (hd : Disjoint I D) (hc : AuxNs6159 (I ∪ D) x x') :
    aux_sym_4755 (I ∪ D) x x' = aux_sym_4755 I x x' := by
  have h_step_55979 : (aux_sym_256 : aux_sym_1917 N).AuxNs6217 D := aux_lem_14245
  have more : ∀ {y : aux_sym_1917 N}, y.AuxNs6217 I → ∀ t, aux_sym_8338 (I ∪ D) y t = aux_sym_8338 I y t + aux_sym_8338 D aux_sym_256 t := fun hy t => by
    rw [← aux_eq_lem_5404 hy h_step_55979 hd, aux_sym_627]
  have drop : ∀ t, aux_sym_8338 D (aux_sym_256 : aux_sym_1917 N) t = if t ≤ 0 then aux_sym_6188 D (aux_sym_3124 D) else 0 := fun t => by
    rw [aux_sym_8338, aux_le_lem_1916, apply_ite (aux_sym_6188 D), eq_zero_of_finset_lem_53]
  rw [← add_zero (aux_sym_4755 I x x'), ← aux_eq_zero_lem_1845 (I := D) aux_sym_256]
  refine (AuxNs224.integral_lem_2 (aux_decl_740 h) (aux_decl_740 h') (aux_decl_740 h_step_55979) (aux_decl_740 h_step_55979) (aux_decl_740 hc.1)
    (aux_decl_740 hc.2.1) fun s t => ?_ :)
  have pos := le_of_finset_lem_73 D (aux_sym_3124 D)
  rw [more h, more h', drop, drop]
  by_cases hD : aux_sym_6188 D (aux_sym_3124 D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : aux_sym_8338 I x' t ≤ aux_sym_8338 I x s := le_of_finset_lem_111 I (aux_le_lem_1604 h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : aux_sym_8338 I x s ≤ aux_sym_8338 I x' t := le_of_finset_lem_111 I (aux_le_lem_1604 h' h hd (aux_lem_12108 hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem aux_eq_lem_2688 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (le : I ⊆ I') (hc : AuxNs6159 I' x x') :
    aux_sym_4755 I' x x' = aux_sym_4755 I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact aux_eq_lem_7480 h h' Finset.disjoint_sdiff hc

theorem aux_lem_15274 (h : x.AuxNs6217 I) : AuxNs6159 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => aux_lem_7015 h st) fun aux_sym_7758 => aux_lem_7015 h aux_sym_7758⟩

theorem aux_eq_lem_14504 (h : x.AuxNs6217 I) (h₀ : aux_sym_4755 I x x = 0) : x = aux_sym_256 := by
  obtain ⟨above, below⟩ := (aux_decl_740 h).eq_zero_of_integral_lem h₀
  funext t
  rw [AuxNs2836.aux_sym_24]
  split_ifs with ht
  · rw [h.neg t ht, ← aux_eq_lem_3685 (Y := aux_sym_3124 I) le_rfl (of_finset_lem_96 x I t) (below t ht).ge, aux_eq_lem_15359]
  · rw [← aux_eq_lem_14159 h (not_le.1 ht)]
    exact aux_eq_lem_3685 (of_finset_lem_96 x I t) le_top ((above t (not_le.1 ht)).trans (eq_zero_of_finset_lem_53 I).symm).le

end aux_sym_4249.AuxNs6200
