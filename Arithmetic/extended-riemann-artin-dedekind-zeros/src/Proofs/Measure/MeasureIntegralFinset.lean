module
public import Proofs.Measure.MeasurableMeasureIntegrableDefs6
public import Proofs.Finset.FinsetMod39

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
  anti _ _ hst := le_of_finset_lem_111 I (aux_lem_7015 h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [aux_sym_8338, aux_sym_1917.aux_decl_158, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [aux_sym_8338, aux_sym_1917.aux_decl_158, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [aux_sym_8338, aux_sym_1917.aux_decl_158, top_le_iff.1 (hb.ge.trans (h.mono ht)), eq_zero_of_finset_lem_53]⟩

theorem integral_eq_lem_2 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), u r = v r) :
    ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), u r = ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), v r := by
  simp only [intervalIntegral.integral_of_le (le_of_finset_lem_73 I (aux_sym_3124 I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section AuxNs896
variable {r : ℝ}

theorem aux_eq_lem_4668 (x : aux_sym_1917 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.aux_sym_226 ξ).aux_sym_217 I r = ξ * x.aux_sym_217 I r :=
  by
  open Pointwise in
  have e : {t | r ≤ aux_sym_6188 I ((x.aux_sym_226 ξ).aux_decl_158 I t)} = ξ • {t | r ≤ aux_sym_6188 I (x.aux_decl_158 I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', aux_sym_1917.aux_decl_158, aux_sym_1917.aux_sym_226, div_eq_inv_mul]
  show sSup {t | r ≤ aux_sym_6188 I ((x.aux_sym_226 ξ).aux_decl_158 I t)} = ξ * sSup {t | r ≤ aux_sym_6188 I (x.aux_decl_158 I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem aux_eq_lem_15975 (h : x.AuxNs6217 I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) :
    (x.lift ϱ I).aux_sym_217 I r = ϱ + x.aux_sym_217 I r := by
  rw [eq_of_finset_lem_277, eq_of_finset_lem_277]
  refine aux_eq_lem_1642 fun t => ?_
  show r ≤ aux_sym_6188 I ((x.lift ϱ I).aux_decl_158 I t) ↔ _
  rw [aux_eq_lem_9700]
  exact ((aux_decl_740 h).aux_iff_lem_2106 hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem aux_eq_lem_14456 {a : ℝ} (h : ∀ t, x.aux_decl_158 I t = if t ≤ a then aux_sym_3124 I else ⊤)
    (hr : r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) : x.aux_sym_217 I r = a := by
  rw [eq_of_finset_lem_277]
  refine aux_eq_lem_1642 fun t => ?_
  simp only [aux_sym_8338, h]
  split_ifs with ht <;> simp [ht, eq_zero_of_finset_lem_53, hr.1, hr.2]

theorem aux_le_lem_10331 (h : Y.aux_sym_7508 I) (hr : r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) :
    (F Y).aux_sym_217 I r = if r ≤ aux_sym_6188 I Y then 1 else 0 := by
  rw [eq_of_finset_lem_277]
  refine aux_eq_lem_1642 fun t => ?_
  simp only [aux_sym_8338, aux_le_lem_4363 h]
  split_ifs <;> (try rw [eq_zero_of_finset_lem_53]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem aux_eq_lem_6615 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) : (x.move g).aux_sym_217 I = x.aux_sym_217 I := by
  funext r
  simp only [aux_sym_1917.aux_sym_217, aux_eq_lem_11063 hg, (hg.aux_eq_lem_6048 (of_finset_lem_96 x I _)).2]

end AuxNs896

theorem aux_eq_zero_lem_1845 (x : aux_sym_1917 N) : aux_sym_4755 I x aux_sym_256 = 0 := by
  have hz : ∀ r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), x.aux_sym_217 I r * (aux_sym_256 : aux_sym_1917 N).aux_sym_217 I r = 0 :=
    fun r hr => by rw [aux_eq_lem_14456 (a := 0) aux_le_lem_1916 hr, mul_zero]
  show ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), x.aux_sym_217 I r * (aux_sym_256 : aux_sym_1917 N).aux_sym_217 I r = 0
  rw [integral_eq_lem_2 hz]
  simp

theorem aux_eq_lem_12805 (h : Y.aux_sym_7508 I) (le : Y ≤ Y') : aux_sym_4755 I (F Y) (F Y') = aux_sym_6188 I Y' := by
  have h' : Y'.aux_sym_7508 I := le_trans h le
  have hc : aux_sym_6188 I Y' ≤ aux_sym_6188 I Y := le_of_finset_lem_111 I le
  have key : ∀ r ∈ Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)),
      (F Y).aux_sym_217 I r * (F Y').aux_sym_217 I r = (Iic (aux_sym_6188 I Y')).indicator 1 r := fun r hr => by
    rw [aux_le_lem_10331 h hr, aux_le_lem_10331 h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), (F Y).aux_sym_217 I r * (F Y').aux_sym_217 I r = _
  rw [integral_eq_lem_2 key, intervalIntegral.integral_of_le (le_of_finset_lem_73 _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (le_of_finset_lem_111 I h)),
    Real.volume_real_Ioc_of_le (le_of_finset_lem_73 _ _), sub_zero]

theorem aux_eq_lem_5404 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') (t : ℝ) :
    aux_sym_8338 (I ∪ I') (x.add x') t = aux_sym_8338 I x t + aux_sym_8338 I' x' t := by
  simp only [aux_sym_8338, aux_eq_lem_3444 h h' hd, aux_eq_lem_1216 hd (of_finset_lem_96 _ _ _) (of_finset_lem_96 _ _ _)]

theorem aux_eq_lem_13171 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    aux_sym_4755 (I ∪ I') (x.add x') (x.add x') = aux_sym_4755 I x x + aux_sym_4755 I' x' x' :=
  (aux_decl_740 h).integral_lem_9 (aux_decl_740 h') (aux_decl_740 (h.add h' hd)) (aux_eq_lem_5404 h h' hd)

theorem aux_le_lem_1604 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (hd : Disjoint I D) (hc : AuxNs6159 (I ∪ D) x x')
    (hD : aux_sym_6188 D (aux_sym_3124 D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.aux_decl_158 I s ≤ x'.aux_decl_158 I t := by
  have hxs : x.aux_decl_158 (I ∪ D) s = x.aux_decl_158 I s ⊓ aux_sym_3124 D := by simp [aux_eq_lem_16512 h hd, aux_le_lem_1916, hs]
  have hxt : x'.aux_decl_158 (I ∪ D) t = x'.aux_decl_158 I t := by simp [aux_eq_lem_16512 h' hd, aux_le_lem_1916, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact aux_le_lem_8482 (of_finset_lem_96 _ _ _) (of_finset_lem_96 _ _ _) hd hle
  ·
    have hIE : aux_sym_3124 I ≤ aux_sym_3124 D := le_trans (le_trans (of_finset_lem_96 x' I t) hle) inf_le_right
    have e := aux_eq_lem_1216 hd (Y := aux_sym_3124 I) (Y' := aux_sym_3124 D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, aux_eq_lem_13047 Finset.subset_union_left (Y := aux_sym_3124 I) le_rfl] at e
    exact absurd (by linarith) hD

theorem aux_lem_12108 (h : AuxNs6159 I x x') : AuxNs6159 I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem aux_eq_lem_7480 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (hd : Disjoint I D) (hc : AuxNs6159 (I ∪ D) x x') :
    aux_sym_4755 (I ∪ D) x x' = aux_sym_4755 I x x' := by
  have aux_sym_849 : 0 ≤ aux_sym_6188 D (aux_sym_3124 D) := le_of_finset_lem_73 _ _
  have hf : ∀ s, aux_sym_8338 D aux_sym_256 s = if s ≤ 0 then aux_sym_6188 D (aux_sym_3124 D) else 0 := fun s => by
    split_ifs with hs <;> simp [aux_sym_8338, aux_le_lem_1916, hs, eq_zero_of_finset_lem_53]
  have hg : ∀ y : aux_sym_1917 N, y.AuxNs6217 I → ∀ s, aux_sym_8338 (I ∪ D) y s = aux_sym_8338 I y s + aux_sym_8338 D aux_sym_256 s :=
    fun y hy s => by
    simp only [aux_sym_8338, aux_eq_lem_16512 hy hd, aux_eq_lem_1216 hd (of_finset_lem_96 _ _ _) (of_finset_lem_96 _ _ _)]
  have h_step_45611 := aux_eq_zero_lem_1845 (I := D) (aux_sym_256 : aux_sym_1917 N)
  simp only [aux_sym_1917.aux_sym_4755, eq_of_finset_lem_277] at h_step_45611 ⊢
  have hz := aux_decl_740 (x := aux_sym_256) (I := D) aux_lem_14245
  rw [AuxNs224.integral_lem_2 (aux_decl_740 h) (aux_decl_740 h') hz hz (aux_decl_740 (h.aux_lem_256 Finset.subset_union_left))
    (aux_decl_740 (h'.aux_lem_256 Finset.subset_union_left)) ?_, h_step_45611, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (aux_sym_6188 D (aux_sym_3124 D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, aux_sym_8338, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [le_of_finset_lem_111 I (aux_le_lem_1604 h h' hd hc hF hs ht)]
    | linarith [le_of_finset_lem_111 I (aux_le_lem_1604 h' h hd (aux_lem_12108 hc) hF ht hs)]

theorem aux_eq_lem_2688 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (le : I ⊆ I') (hc : AuxNs6159 I' x x') :
    aux_sym_4755 I' x x' = aux_sym_4755 I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact aux_eq_lem_7480 h h' Finset.disjoint_sdiff hc

theorem aux_lem_15274 (h : x.AuxNs6217 I) : AuxNs6159 I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (aux_lem_7015 h ·) (aux_lem_7015 h ·)⟩

theorem aux_eq_lem_14504 (h : x.AuxNs6217 I) (h₀ : aux_sym_4755 I x x = 0) : x = aux_sym_256 := by
  obtain ⟨hp, hn⟩ := (aux_decl_740 h).eq_zero_of_integral_lem h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : aux_sym_3124 I = x.aux_decl_158 I t := aux_eq_lem_3685 le_rfl (of_finset_lem_96 x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, aux_eq_lem_15359]
    simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← aux_eq_lem_14159 h ht', aux_eq_lem_3685 (of_finset_lem_96 x I t) le_top (by rw [eq_zero_of_finset_lem_53]; exact (hp t ht').le)]
    simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F, ht]

end aux_sym_4249.AuxNs6200
