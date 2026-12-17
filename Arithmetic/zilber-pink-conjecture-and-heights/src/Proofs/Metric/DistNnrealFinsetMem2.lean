module

public import Proofs.General.NnrealEqZero4
public import Proofs.Metric.DistLogNnrealLe23
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Finset.FinsetIUnionNe

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

theorem mem_of_list_lem_60 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : Set X} (hK : AuxNs5943 K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem dist_list_of_finset_lem {A : aux_sym_279} {σ : Type} [DecidableEq σ] (L : σ → Finset aux_sym_247) (y b : σ → A.M.F)
    (hy : ∀ k, AuxNs6681 (L k) (y k)) (hb : ∀ k, AuxNs6681 (L k) (b k)) (hy0 : ∀ k, (y k).aux_sym_181 = 0)
    (aux_sym_989 : ∀ k, (b k).aux_sym_181 = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, AuxNs6681 (L k) (u k)) →
        (aux_sym_788.aux_decl_51 (L j)).aux_sym_10349 A.toAuxStruct53 ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show AuxNs1285 _ (L j) ((1 : auxDef_4947)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact AuxNs6681.aux_sym_90 (mem_of_list_lem_60 (of_finset_lem_31 _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : AuxNs5943 {x : A.M.F | AuxNs6681 (L j) x ∧ x.aux_sym_181 = 0} :=
      ⟨⟨(of_finset_lem_31 _).1.zero, aux_sym_6440.aux_sym_8397⟩, fun c u hu => ⟨(of_finset_lem_31 _).1.smul c u hu.1, by
        rw [aux_sym_6440.aux_sym_1080, hu.2, mul_zero]⟩, fun u hu v aux_sym_6589 => ⟨(of_finset_lem_31 _).1.box u hu.1 v aux_sym_6589.1, by
        rw [aux_sym_6440.aux_eq_lem_2289, hu.2, aux_sym_6589.2, add_zero]⟩⟩
    have h := (dist_eq_lem_41 (B := aux_sym_788.aux_decl_51 (L j)) hK (fun x hx => ⟨aux_lem_17726 hx.2, AuxNs2796.iff_of_finset_lem_6.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, aux_sym_989 j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : AuxNs1686)

theorem dist_finset_eq_zero_lem {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (aux_sym_7616 : (aux_sym_1797 → Γ) → w.A.M.F) (h_step_51467 : Eqv aux_sym_7616)
    (h_step_34274 : ∀ X, AuxNs2909 X → (aux_sym_7616 X).aux_sym_181 = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω))
    (I : Fin N → Finset aux_sym_247) (hIn : ∀ i, DependsOn (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (I i : Set aux_sym_247))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (aux_sym_7616 (aux_sym_2741 i)) ≤ ε') ∧
      dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, aux_sym_34 (aux_sym_352 (aux_sym_2741 j) (h_step_16142 j)) u → aux_sym_6129 (y i) u = 0 := by
  classical
  obtain ⟨h_step_54534, -⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))).mp hU
  have h_step_45997 : ∀ i, AuxNs2909 (aux_sym_2741 i) := fun i => (aux_sym_3104.mp (h_step_54534 i)).1
  have h_step_37235 : ∀ i, DependsOn (aux_sym_2741 i) (I i : Set aux_sym_247) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose aux_sym_3129 h_step_12035 h_step_36144 using fun i => hy₀ (aux_sym_2741 i) (h_step_45997 i)
  choose K hK using fun i => aux_exists_lem_83 (h_step_12035 i).fin
  obtain ⟨g, J, h_step_31856, h_step_16957⟩ := finset_ne_lem_8 Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have h_step_16481 : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (h_step_31856 i (Finset.mem_univ i)).2).2).mono_right (h_step_16481 j)
  have h_step_43513 : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have h_step_55918 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (h_step_31856 i (Finset.mem_univ i)).1.renaming.1
  have h_step_48003 : ∀ i, aux_decl_574 (g i) (aux_sym_2741 i) = aux_sym_2741 i := fun i => Renaming.eq_of_finset_lem_117 (h_step_55918 i) (h_step_43513 i) (h_step_37235 i)
  have hBg : ∀ i, g i • aux_sym_7616 (aux_sym_2741 i) = aux_sym_7616 (aux_sym_2741 i) := fun i => by rw [h_step_51467 (g i) (aux_sym_2741 i) (h_step_45997 i), h_step_48003 i]
  have hyL : ∀ i, AuxNs6681 (I i ∪ J i) (g i • aux_sym_3129 i) := fun i =>
    AuxNs6681.aux_sym_8974 ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (h_step_31856 i (Finset.mem_univ i)).1 (h_step_43513 i).symm
  have h_step_27164 : ∀ i, AuxNs6681 (I i ∪ J i) (aux_sym_7616 (aux_sym_2741 i)) := fun i =>
    (h_step_51467.aux_sym_35 (h_step_45997 i)).aux_sym_7447 ((h_step_37235 i).mono (by exact_mod_cast Finset.subset_union_left))
  have h_step_14446 : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, h_step_16957 i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have h_step_33282 : ∀ i, dist (g i • aux_sym_3129 i) (aux_sym_7616 (aux_sym_2741 i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact h_step_36144 i
  refine ⟨fun i => g i • aux_sym_3129 i, fun i => IsRat.g w.aux_sym_8186 (h_step_12035 i) (g i), h_step_33282, ?_, ?_⟩
  · have hsq := dist_list_of_finset_lem (fun i => I i ∪ J i) (fun i => g i • aux_sym_3129 i) (fun i => aux_sym_7616 (aux_sym_2741 i)) hyL h_step_27164
      (fun i => (IsRat.g w.aux_sym_8186 (h_step_12035 i) (g i)).mean) (fun i => h_step_34274 _ (h_step_45997 i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_step_14446 hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • aux_sym_3129 k) (aux_sym_7616 (aux_sym_2741 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • aux_sym_3129 k) (aux_sym_7616 (aux_sym_2741 k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (h_step_33282 i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_33282 ⟨0, hN⟩)
    have h2 : dist (aux_sym_4518 Finset.univ fun i => g i • aux_sym_3129 i) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (aux_sym_4518 Finset.univ fun i => g i • aux_sym_3129 i) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact eq_zero_of_finset_lem_24 ((h_step_14446 hij).mono_right Finset.subset_union_left) (aux_lem_17726 (IsRat.g w.aux_sym_8186 (h_step_12035 i) (g i)).mean)
      (hyL i) (hu.aux_sym_7447 (hIn j))

end aux_sym_9833
