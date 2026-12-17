module

public import Proofs.Galois.GaloisNumberFieldDist4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_10207.AuxNs404.AuxNs6828
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem dist_finset_le_lem_5 {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (aux_sym_7616 : ∀ b, (aux_sym_1797 → Γ b) → w.W.M.F) (h_step_51467 : ∀ b, Eqv (aux_sym_7616 b)) (h_step_34274 : ∀ b X, AuxNs2909 X → AuxNs3846 (aux_sym_7616 b X))
    {R δ : ℝ} (D e : β → ℝ) (aux_sym_2741 : ∀ b, aux_sym_1797 → Γ b) (h_step_45997 : ∀ b, AuxNs2909 (aux_sym_2741 b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (aux_sym_7616 b (aux_sym_2741 b)) ≤ e b ∧ aux_sym_2804 (aux_sym_10645 y₀) ≤ δ)
    (I : β → Finset aux_sym_247) (h_step_37235 : ∀ b, DependsOn (aux_sym_2741 b) (I b : Set aux_sym_247))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose aux_sym_3129 h_step_12035 h_step_36144 h_step_55674 using hy₀
  choose K hK using fun b => GaloisNumberFieldNs81.aux_exists_lem_83 w.toExt (h_step_12035 b).fin
  obtain ⟨g, J, h_step_31856, h_step_16957⟩ := finset_ne_lem_8 Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have h_step_16481 : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (h_step_31856 a (Finset.mem_univ a)).2).2).mono_right (h_step_16481 c)
  have h_step_43513 : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have h_step_55918 : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (h_step_31856 b (Finset.mem_univ b)).1.renaming.1
  have h_step_48003 : ∀ b, aux_decl_574 (g b) (aux_sym_2741 b) = aux_sym_2741 b := fun b => Renaming.eq_of_finset_lem_117 (h_step_55918 b) (h_step_43513 b) (h_step_37235 b)
  have hBg : ∀ b, g b • aux_sym_7616 b (aux_sym_2741 b) = aux_sym_7616 b (aux_sym_2741 b) := fun b => by
    rw [h_step_51467 b (g b) (aux_sym_2741 b) (h_step_45997 b), h_step_48003 b]
  have hyL : ∀ b, AuxNs6681 (I b ∪ J b) (g b • aux_sym_3129 b) := fun b =>
    AuxNs6681.aux_sym_8974 ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (h_step_31856 b (Finset.mem_univ b)).1 (h_step_43513 b).symm
  have h_step_27164 : ∀ b, AuxNs6681 (I b ∪ J b) (aux_sym_7616 b (aux_sym_2741 b)) := fun b =>
    ((h_step_51467 b).aux_sym_35 (h_step_45997 b)).aux_sym_7447 ((h_step_37235 b).mono (by exact_mod_cast Finset.subset_union_left))
  have h_step_14446 : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, h_step_16957 a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have h_step_33282 : ∀ b, dist (g b • aux_sym_3129 b) (aux_sym_7616 b (aux_sym_2741 b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact h_step_36144 b
  have hyp : ∀ b, aux_sym_10645 (g b • aux_sym_3129 b) = aux_sym_10645 (aux_sym_3129 b) := fun b => (aux_eq_lem_6955 (g b) (aux_sym_3129 b)).1
  have hB0 : ∀ b, AuxNs3846 (aux_sym_7616 b (aux_sym_2741 b)) := fun b => h_step_34274 b _ (h_step_45997 b)
  have h_step_9408 : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • aux_sym_3129 b, fun b => AuxNs1686.IsRat.g w (h_step_12035 b) (g b), ?_⟩
  have h1 : dist (aux_sym_4518 Finset.univ fun b => g b • aux_sym_3129 b) (aux_sym_4518 Finset.univ fun b => w.aux_sym_267 (g b • aux_sym_3129 b)) ≤
      Fintype.card β * δ := by
    refine (GaloisNumberFieldNs81.dist_sum_le_lem_4 _ _ _).trans ?_
    rw [h_step_9408]
    have : ∀ b, dist (g b • aux_sym_3129 b) (w.aux_sym_267 (g b • aux_sym_3129 b)) ≤ δ := fun b => by
      rw [dist_comm, (w.dist_eq_lem_33 (g b • aux_sym_3129 b)).2.2, hyp b]; exact h_step_55674 b
    calc ∑ b, dist (g b • aux_sym_3129 b) (w.aux_sym_267 (g b • aux_sym_3129 b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := dist_list_of_finset_lem (h := w.toAuxStruct6) (fun b => I b ∪ J b) (fun b => w.aux_sym_267 (g b • aux_sym_3129 b))
    (fun b => aux_sym_7616 b (aux_sym_2741 b)) (fun b => (w.of_finset_lem_27 (g b • aux_sym_3129 b) (I b ∪ J b) (aux_sym_2741 b)).1 (hyL b)) h_step_27164
    (fun b => (w.dist_eq_lem_33 (g b • aux_sym_3129 b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_step_14446 hac)
  have hrd : ∀ b, dist (w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_7616 b (aux_sym_2741 b)) ≤ e b := fun b => by
    calc dist (w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_7616 b (aux_sym_2741 b)) = dist (w.aux_sym_267 (g b • aux_sym_3129 b)) (w.aux_sym_267 (aux_sym_7616 b (aux_sym_2741 b))) := by
          rw [w.aux_eq_lem_10252 _ (hB0 b)]
      _ ≤ dist (g b • aux_sym_3129 b) (aux_sym_7616 b (aux_sym_2741 b)) := w.dist_le_lem_304 _ _
      _ ≤ e b := h_step_33282 b
  have hs : ∑ b, dist (w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_7616 b (aux_sym_2741 b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have h_step_52276 : dist (aux_sym_4518 Finset.univ fun b => w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (aux_sym_4518 Finset.univ fun b => w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b)) ^ 2 =
        ∑ b, dist (w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_7616 b (aux_sym_2741 b)) ^ 2 := by
      rw [← h_step_9408]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (aux_sym_4518 Finset.univ fun b => w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h_step_52276
  linarith [dist_triangle (aux_sym_4518 Finset.univ fun b => g b • aux_sym_3129 b)
    (aux_sym_4518 Finset.univ fun b => w.aux_sym_267 (g b • aux_sym_3129 b)) (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b))]

end aux_sym_10207.AuxNs404.AuxNs6828
