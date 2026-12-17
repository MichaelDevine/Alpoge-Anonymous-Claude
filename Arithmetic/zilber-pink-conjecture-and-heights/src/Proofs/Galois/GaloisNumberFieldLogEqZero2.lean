module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Measure.MeasureGaloisNumberField325
public import Proofs.Galois.GaloisNumberFieldDist25
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, aux_sym_1797 → Γ k) (s : κ → ℝ≥0)

theorem aux_eq_zero_lem_1928 : AuxNs5943 {y : h.W.M.F | y.aux_sym_181 = 0} where
  zero := aux_sym_6440.aux_sym_8397
  smul c x hx := by
    show (c • x).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080, show x.aux_sym_181 = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, show x.aux_sym_181 = 0 from hx, show y.aux_sym_181 = 0 from hy, add_zero]

theorem aux_eq_lem_9758 {y : h.W.M.F} (hy : y.aux_sym_181 = 0) : y.aux_sym_2728 = y := by
  unfold aux_sym_6440.aux_sym_2728
  rw [hy, neg_zero, aux_sym_6440.aux_eq_lem_6083]

theorem aux_eq_zero_lem_1710 (hL : ∀ k, Loc (Z k)) : (aux_sym_4646 h.W Z s).aux_sym_181 = 0 :=
  (aux_eq_zero_lem_1928 h).aux_sym_4518 fun k _ => (aux_eq_zero_lem_1928 h).smul _ _ (h.W.aux_eq_zero_lem_665 (aux_lem_15041 (hL k))).1

theorem finset_eq_lem_127 (aux_sym_5944 : AuxNs2970 Z) {Θ : κ → Type} {A : ∀ k, aux_sym_1797 → Θ k} (h_step_32148 : ∀ k, Loc (A k))
    (h_step_7981 : ∀ k, auxDef_10189 (A k) (Z k)) :
    aux_sym_9505 h.W (fun o k => A k o) = aux_sym_4518 Finset.univ fun k => aux_sym_9505 h.W (A k) := by
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  apply MulAction.injective g
  beta_reduce
  rw [eq_of_finset_lem_52, aux_sym_7913 g (aux_lem_10195 h_step_32148)]
  have h1 : (fun k => g • aux_sym_9505 h.W (A k)) = fun k => aux_sym_9505 h.W (aux_decl_574 g (A k)) :=
    funext fun k => aux_sym_7913 g (h_step_32148 k)
  rw [h1]
  exact finset_eq_lem_125 h.W (Z := fun k => aux_decl_574 g (A k))
    (fun k => fun _ _ hxy => h_step_7981 k _ _ (h_step_32633 k hxy)) hd

theorem log_card_le_lem_97 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, aux_sym_1797 → Θ k} (hA : ∀ k, AuxNs2909 (A k)) (h_step_7981 : ∀ k, auxDef_10189 (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ aux_sym_6129 (aux_sym_9505 h.W (fun o k => A k o)) (aux_sym_4646 h.W Z s) := by
  have h_step_32148 : ∀ k, Loc (A k) := fun k => (hL k).aux_decl_1006 (h_step_7981 k)
  rw [finset_eq_lem_127 h Z aux_sym_5944 h_step_32148 h_step_7981, show aux_sym_4646 h.W Z s = aux_sym_4518 Finset.univ (fun k => s k • aux_sym_9505 h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.aux_lem_6289
  have key := (dist_finset_eq_lem_9 (W := h.W) aux_sym_5944 (aux_sym_4249.aux_sym_1256.AuxNs325.aux_lem_29309 (aux_lem_10195 hL))
    (𝒦 := fun k => {y : h.W.M.F | AuxNs3846 y ∧ aux_sym_1256.aux_sym_34 (Z k) y}) (fun k => aux_lem_24811 (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => aux_sym_9505 h.W (A k)) (x' := fun k => s k • aux_sym_9505 h.W (Z k))
    (fun k => ⟨aux_lem_13361 (h_step_32148 k), (aux_sym_9660 (h_step_32148 k)).mono (h_step_7981 k)⟩)
    (fun k => of_nnreal_lem_288 (h := h) (hL k) (fun _ _ e => e) (s k))
    ((aux_lem_5172 _).1.zero) ((aux_lem_5172 _).1.zero)).2.2.1
  simp only [aux_sym_4274, aux_eq_zero_lem_1076, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [eq_of_nnreal_lem_359, aux_sym_876, aux_eq_lem_981 (hL k) (h_step_7981 k), (hA k).H]

theorem log_card_le_lem_92 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, aux_sym_1797 → Θ k} (hA : ∀ k, AuxNs2909 (A k)) (h_step_7981 : ∀ k, auxDef_10189 (A k) (Z k)) (p : aux_sym_360 L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.aux_sym_195 p).b (aux_sym_9505 h.W (fun o k => A k o)) ((h.aux_sym_195 p).aux_sym_344 (aux_sym_4646 h.W Z s)) := by
  have h_step_32148 : ∀ k, Loc (A k) := fun k => (hL k).aux_decl_1006 (h_step_7981 k)
  have h1 := MeasureGaloisNs222.aux_le_lem_1175 h p (aux_sym_9505 h.W (fun o k => A k o)) (aux_sym_4646 h.W Z s)
  have hm : (aux_sym_9505 h.W (fun o k => A k o)).aux_sym_181 = 0 := (h.W.aux_eq_zero_lem_665 (aux_lem_15041 (aux_lem_10195 h_step_32148))).1
  rw [aux_eq_lem_9758 h hm, aux_eq_lem_9758 h (aux_eq_zero_lem_1710 h Z s hL)] at h1
  exact (log_card_le_lem_97 h Z s aux_sym_5944 hL hA h_step_7981).trans h1

theorem aux_lem_32525 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ k, Loc (Z k)) : AuxNs3846 (aux_sym_4646 h.W Z s) :=
  ((aux_lem_24811 (h := h) (fun o k => Z k o)).aux_sym_4518 fun k _ =>
    of_nnreal_lem_288 (h := h) (aux_lem_10195 hL) (fun _ _ e => congrFun e k) (s k)).1

theorem aux_lem_23852 (hL : ∀ k, Loc (Z k)) : aux_sym_34 (fun o k => Z k o) (aux_sym_4646 h.W Z s) :=
  (aux_lem_5172 _).1.aux_sym_4518 fun k _ => (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (hL k)).mono fun _ _ e => congrFun e k)

theorem list_i_union_eq_of_nnreal_lem {ι : Type} [DecidableEq ι] (I : ι → Finset aux_sym_247)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → aux_sym_1917 aux_sym_247)
    (hy : ∀ a, (y a).AuxNs6217 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, h.W.aux_sym_7334⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : aux_sym_1917 aux_sym_247, xa.AuxNs6217 (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, by rw [h0, aux_sym_10020.nnreal_eq_zero_lem_2]; exact h.W.aux_sym_7334⟩
      · exact ⟨(y a).aux_sym_226 (t a), (hy a).aux_sym_226 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem aux_lem_32886 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ k, Loc (Z k)) : AuxNs6591 h (aux_sym_4646 h.W Z s) := by
  classical
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have hy : ∀ k, (aux_sym_1917.F (Setoid.ker (aux_decl_574 g (Z k)))).AuxNs6217 (I k) :=
    fun k => aux_sym_1917.aux_lem_28911 (iff_of_finset_lem_54.mp (h_step_32633 k))
  obtain ⟨x, hx, hF⟩ := list_i_union_eq_of_nnreal_lem h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • aux_sym_4646 h.W Z s = aux_sym_4518 Finset.univ fun k => s k • h.W.F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g (Z k)))) := by
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext k
    rw [smul_comm g (s k), aux_sym_7913 g (hL k)]
    rfl
  have hP : x.AuxNs392 := ⟨_, hx⟩
  have hx' : h.W.F x = g • aux_sym_4646 h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : AuxNs4763 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.aux_eq_lem_11722 (g⁻¹) hP, ← h.W.aux_eq_lem_22, hx', inv_smul_smul]

theorem aux_lem_30863 (aux_sym_5944 : AuxNs2970 Z) (hL : ∀ k, Loc (Z k)) :
    aux_sym_2804 (aux_sym_4646 h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← aux_sym_2604, eq_of_nnreal_lem_197 h.W ⟨2, two_ne_zero, by norm_num⟩ aux_sym_5944 hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end aux_sym_9833.Field.AuxNs305.AuxNs3481
