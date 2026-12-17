module
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero5
public import Proofs.Galois.GaloisNumberFieldDistLe47
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Galois.GaloisNumberFieldNnreal22
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Finset.FinsetIUnionNe
public import Proofs.Metric.DistNnrealFinsetMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs81

theorem aux_lem_10155 {R : Type} [CommRing R] {M : AuxStruct26 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) : AuxStruct26.AuxNs457 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem aux_exists_lem_83 (h : Ext L) {y : h.W.M.F} (hy : h.AuxNs1526 y) : ∃ I : Finset aux_sym_247, AuxNs6681 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset aux_sym_247 := fun S =>
    if hS : h.W.AuxNs457 S then (aux_exists_lem_524 (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, of_finset_lem_191 fun t => aux_sym_3844.aux_sym_7752 ?_⟩
  have hw : h.W.AuxNs457 (y.step t) := hy.2 t
  have hf : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (aux_exists_lem_524 (W := h.W) hw).choose_spec
  exact aux_lem_10155 (subset_of_finset_lem_5 (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem aux_eq_zero_lem_55 (h : Ext L) {a : h.W.M.F} (ha : AuxNs3846 a) (c : h.W.M.F) : aux_sym_6129 (aux_sym_10645 a) (aux_sym_10645 c) = 0 := by
  rw [← h.aux_eq_lem_15013 a (aux_sym_10645 c) (h.eq_of_nnreal_lem_22 c c 0 1).1]
  exact (h.aux_iff_lem_2107 a).1 ha _ (h.eq_of_nnreal_lem_22 c c 0 1).1

theorem aux_sym_9522 (h : Ext L) {I J : Finset aux_sym_247} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') (hu : AuxNs6681 J u) (hu' : AuxNs6681 J u') (hN : AuxNs3846 x) (hN' : AuxNs3846 x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.aux_decl_263 I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.aux_decl_263 I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have aux_sym_7858 := (h.aux_decl_263 I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [aux_eq_zero_lem_55 h hN, aux_eq_zero_lem_55 h hN', add_zero] at e1 e2 aux_sym_7858
  rw [dist_lem (x ⊞₂ u), dist_lem x x', dist_lem u u', ← aux_sym_2604 (x ⊞₂ u), ← aux_sym_2604 (x' ⊞₂ u'),
    ← aux_sym_2604 x, ← aux_sym_2604 x', ← aux_sym_2604 u, ← aux_sym_2604 u', e1, e2, aux_sym_7858]
  ring

theorem dist_sum_le_lem_4 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

end GaloisNumberFieldNs81

theorem dist_list_of_finset_lem {h : AuxStruct6 L} {σ : Type} [DecidableEq σ] (aux_sym_5109 : σ → Finset aux_sym_247) (y b : σ → h.W.M.F)
    (hy : ∀ k, AuxNs6681 (aux_sym_5109 k) (y k)) (hb : ∀ k, AuxNs6681 (aux_sym_5109 k) (b k)) (hy0 : ∀ k, AuxNs3846 (y k))
    (aux_sym_989 : ∀ k, AuxNs3846 (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (aux_sym_5109 a) (aux_sym_5109 c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (aux_sym_5109 j) (l.toFinset.biUnion aux_sym_5109) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, AuxNs6681 (aux_sym_5109 k) (u k)) →
        AuxNs6681 (l.toFinset.biUnion aux_sym_5109) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      aux_sym_9833.mem_of_list_lem_60 (of_finset_lem_31 _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem aux_sym_5109 (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact GaloisNumberFieldNs81.aux_sym_9522 h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (aux_sym_989 j)

variable (w : AuxNs1686 L)

theorem dist_finset_eq_zero_lem {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (aux_sym_7616 : (aux_sym_1797 → Γ) → w.W.M.F) (h_step_51467 : Eqv aux_sym_7616)
    (h_step_34274 : ∀ X, AuxNs2909 X → AuxNs3846 (aux_sym_7616 X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε' ∧ aux_sym_2804 (aux_sym_10645 y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω))
    (I : Fin N → Finset aux_sym_247) (hIn : ∀ i, DependsOn (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (I i : Set aux_sym_247))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (aux_sym_7616 (aux_sym_2741 i)) ≤ ε') ∧
      (∀ i, aux_sym_2804 (aux_sym_10645 (y i)) ≤ δ) ∧
      dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, AuxNs3846 u → aux_sym_34 (aux_sym_352 (aux_sym_2741 j) (h_step_16142 j)) u → aux_sym_6129 (y i) u = 0 := by
  classical
  obtain ⟨h_step_54534, -⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))).mp hU
  have h_step_45997 : ∀ i, AuxNs2909 (aux_sym_2741 i) := fun i => (aux_sym_3104.mp (h_step_54534 i)).1
  have h_step_37235 : ∀ i, DependsOn (aux_sym_2741 i) (I i : Set aux_sym_247) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose aux_sym_3129 h_step_12035 h_step_36144 h_step_55674 using fun i => hy₀ (aux_sym_2741 i) (h_step_45997 i)
  choose K hK using fun i => GaloisNumberFieldNs81.aux_exists_lem_83 w.toExt (h_step_12035 i).fin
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
  have hyp : ∀ i, aux_sym_10645 (g i • aux_sym_3129 i) = aux_sym_10645 (aux_sym_3129 i) := fun i => (aux_eq_lem_6955 (g i) (aux_sym_3129 i)).1
  have hB0 : ∀ i, AuxNs3846 (aux_sym_7616 (aux_sym_2741 i)) := fun i => h_step_34274 _ (h_step_45997 i)
  have h_step_9408 : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • aux_sym_3129 i, fun i => AuxNs1686.IsRat.g w (h_step_12035 i) (g i), h_step_33282, fun i => (hyp i) ▸ h_step_55674 i, ?_, ?_⟩
  · have h1 : dist (aux_sym_4518 Finset.univ fun i => g i • aux_sym_3129 i) (aux_sym_4518 Finset.univ fun i => w.aux_sym_267 (g i • aux_sym_3129 i)) ≤
        N * δ := by
      refine (GaloisNumberFieldNs81.dist_sum_le_lem_4 _ _ _).trans ?_
      rw [h_step_9408]
      have : ∀ i, dist (g i • aux_sym_3129 i) (w.aux_sym_267 (g i • aux_sym_3129 i)) ≤ δ := fun i => by
        rw [dist_comm, (w.dist_eq_lem_33 (g i • aux_sym_3129 i)).2.2, hyp i]; exact h_step_55674 i
      calc ∑ i, dist (g i • aux_sym_3129 i) (w.aux_sym_267 (g i • aux_sym_3129 i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := dist_list_of_finset_lem (h := w.toAuxStruct6) (fun i => I i ∪ J i) (fun i => w.aux_sym_267 (g i • aux_sym_3129 i))
      (fun i => aux_sym_7616 (aux_sym_2741 i)) (fun i => (w.of_finset_lem_27 (g i • aux_sym_3129 i) (I i ∪ J i) (aux_sym_2741 i)).1 (hyL i)) h_step_27164
      (fun i => (w.dist_eq_lem_33 (g i • aux_sym_3129 i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_step_14446 hac)
    have hrd : ∀ i, dist (w.aux_sym_267 (g i • aux_sym_3129 i)) (aux_sym_7616 (aux_sym_2741 i)) ≤ ε' := fun i => by
      calc dist (w.aux_sym_267 (g i • aux_sym_3129 i)) (aux_sym_7616 (aux_sym_2741 i)) = dist (w.aux_sym_267 (g i • aux_sym_3129 i)) (w.aux_sym_267 (aux_sym_7616 (aux_sym_2741 i))) := by
            rw [w.aux_eq_lem_10252 _ (hB0 i)]
        _ ≤ dist (g i • aux_sym_3129 i) (aux_sym_7616 (aux_sym_2741 i)) := w.dist_le_lem_304 _ _
        _ ≤ ε' := h_step_33282 i
    have hs : (Finset.univ.toList.map fun k => dist (w.aux_sym_267 (g k • aux_sym_3129 k)) (aux_sym_7616 (aux_sym_2741 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [h_step_9408]
      calc ∑ i, dist (w.aux_sym_267 (g i • aux_sym_3129 i)) (aux_sym_7616 (aux_sym_2741 i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_33282 ⟨0, hN⟩)
    have h_step_52276 : dist (aux_sym_4518 Finset.univ fun i => w.aux_sym_267 (g i • aux_sym_3129 i)) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (aux_sym_4518 Finset.univ fun i => w.aux_sym_267 (g i • aux_sym_3129 i)) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' h_step_52276 (by positivity) |>.2
    linarith [dist_triangle (aux_sym_4518 Finset.univ fun i => g i • aux_sym_3129 i)
      (aux_sym_4518 Finset.univ fun i => w.aux_sym_267 (g i • aux_sym_3129 i)) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i))]
  · intro i j hij u hu hfix
    have h_step_35218 : AuxNs6681 (I j) u := hfix.aux_sym_7447 (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (h_step_14446 hij).mono_right Finset.subset_union_left
    rw [(w.aux_decl_263 (I i ∪ J i) (I j) hd (g i • aux_sym_3129 i) 0 u 0 (hyL i) (of_finset_lem_31 _).1.zero h_step_35218
      (of_finset_lem_31 _).1.zero).2.1, aux_sym_876 (aux_sym_10645 (g i • aux_sym_3129 i)) (aux_sym_10645 u)]
    exact GaloisNumberFieldNs81.aux_eq_zero_lem_55 w.toExt hu _

end aux_sym_9833.Field.AuxNs305
