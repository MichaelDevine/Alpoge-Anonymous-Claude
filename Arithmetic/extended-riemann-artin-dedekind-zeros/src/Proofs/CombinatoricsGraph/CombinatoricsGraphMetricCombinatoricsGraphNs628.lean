module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphMetricTwistCombinatoricsGraphStruc

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs52.CombinatoricsGraphMetricNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

structure CombinatoricsGraphNs628 (g : convexMeasureDef_312) (I I' : Finset CombinatoricsGraphNs16) : Prop where
  core_arithmetic_eq_lem_22754 : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16}

theorem CombinatoricsGraphNs628.combinatorics_graph_mem_lem_274 (h : CombinatoricsGraphNs628 g I I') (ω : towerBound) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem CombinatoricsGraphNs628.combinatorics_graph_mem_lem_344 (h : CombinatoricsGraphNs628 g I I') (ω : towerBound) {n : CombinatoricsGraphNs16} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  combinatorics_graph_iff_lem_384.1 (h.core_arithmetic_eq_lem_22754.1 ω) n hn

theorem CombinatoricsGraphNs628.congr (h : CombinatoricsGraphNs628 g I I') {ω ω' : towerBound} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  combinatorics_graph_iff_lem_488.1 (h.core_arithmetic_eq_lem_22754.2 ω ω' (combinatorics_graph_iff_lem_488.2 hω))

theorem CombinatoricsGraphNs628.witt_subspace_eq_lem_34 (h : CombinatoricsGraphNs628 g I I') {ω ω' : towerBound} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  combinatorics_graph_iff_lem_488.1 (h.core_arithmetic_eq_lem_22754.core_arithmetic_eq_lem_90.2 ω ω' (combinatorics_graph_iff_lem_488.2 hω))

def IsCombinatoricsGraphLtPred14 (h : CombinatoricsGraphNs628 g I I') (ω : towerBound) : Equiv.Perm (CombinatoricsGraphStruct6 I') where
  toFun x := IsPrimeLePred116 I' (g.1 (core_arithmetic_exists_of_log_surj_lem I' ω x))
  invFun x := IsPrimeLePred116 I' (g.1.symm (core_arithmetic_exists_of_log_surj_lem I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', core_arithmetic_exists_of_log_surj_lem I' ω (IsPrimeLePred116 I' (g.1 (core_arithmetic_exists_of_log_surj_lem I' ω x))) n = g.1 (core_arithmetic_exists_of_log_surj_lem I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [combinatorics_graph_eq_lem_1800 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [combinatorics_graph_mem_lem_198 _ _ h', h.keep _ n hI, combinatorics_graph_mem_lem_198 _ _ h']
    funext m
    have e' := h.witt_subspace_eq_lem_34 e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (core_arithmetic_exists_of_log_surj_lem I' ω (IsPrimeLePred116 I' (g.1 (core_arithmetic_exists_of_log_surj_lem I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, combinatorics_graph_eq_lem_1800 _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', core_arithmetic_exists_of_log_surj_lem I' ω (IsPrimeLePred116 I' (g.1.symm (core_arithmetic_exists_of_log_surj_lem I' ω x))) n = g.1.symm (core_arithmetic_exists_of_log_surj_lem I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [combinatorics_graph_eq_lem_1800 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [combinatorics_graph_mem_lem_198 _ _ h', h.combinatorics_graph_mem_lem_274 _ n hI, combinatorics_graph_mem_lem_198 _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (core_arithmetic_exists_of_log_surj_lem I' ω (IsPrimeLePred116 I' (g.1.symm (core_arithmetic_exists_of_log_surj_lem I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, combinatorics_graph_eq_lem_1800 _ _ m.2]

theorem CombinatoricsGraphNs628.combinatorics_graph_mem_lem_238 (h : CombinatoricsGraphNs628 g I I') (ω : towerBound) : IsPrimeLePred116 I' (g.1 ω) = IsCombinatoricsGraphLtPred14 h ω (IsPrimeLePred116 I' ω) := by
  show IsPrimeLePred116 I' (g.1 ω) = IsPrimeLePred116 I' (g.1 (core_arithmetic_exists_of_log_surj_lem I' ω (IsPrimeLePred116 I' ω)))
  rw [combinatorics_graph_lt_lem_502]

theorem CombinatoricsGraphNs628.core_arithmetic_eq_lem_13856 (h : CombinatoricsGraphNs628 g I I') {ω ω' : towerBound} (hω : ∀ n ∈ I, ω n = ω' n) : IsCombinatoricsGraphLtPred14 h ω = IsCombinatoricsGraphLtPred14 h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', core_arithmetic_exists_of_log_surj_lem I' ω x n = core_arithmetic_exists_of_log_surj_lem I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [combinatorics_graph_eq_lem_1800 _ _ h', combinatorics_graph_eq_lem_1800 _ _ h']
    · rw [combinatorics_graph_mem_lem_198 _ _ h', combinatorics_graph_mem_lem_198 _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem CombinatoricsGraphNs628.disjoint_exists_lem_56 (h : CombinatoricsGraphNs628 g I I') (ω : towerBound) : g.1 ω = core_arithmetic_exists_of_log_surj_lem I' ω (IsCombinatoricsGraphLtPred14 h ω (IsPrimeLePred116 I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [combinatorics_graph_eq_lem_1800 _ _ h', ← h.combinatorics_graph_mem_lem_238]
    rfl
  · rw [combinatorics_graph_mem_lem_198 _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.combinatorics_graph_mem_lem_344 ω (by simp [hI, h'])

theorem disjoint_prop_lem_4 {Γ : Type} {T : towerBound → Γ} (hT : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is T) (hg : convex_measure_eq_lem_1760 g T = T) :
    ∃ I' : Finset CombinatoricsGraphNs16, Disjoint I I' ∧ CombinatoricsGraphNs628 g I I' := by
  obtain ⟨S, hS⟩ := (show ConvexMeasureNs1526 g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = coreArithmeticDef_826 I := CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (coreArithmeticDef_826 I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact combinatorics_graph_iff_lem_488.1 hf n hn

theorem CombinatoricsGraphNs628.conj (hg : CombinatoricsGraphNs628 g I I') (hI : Disjoint I I') {e : convexMeasureDef_312} {I₂ : Finset CombinatoricsGraphNs16} (he : CombinatoricsGraphNs702 e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : CombinatoricsGraphNs628 (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, h_step_hyp_6472, hfix⟩ := he
  have heR := (show CombinatoricsGraphNs702 e I' I₂ from ⟨τ, hτ, hinv, h_step_hyp_6472, hfix⟩).renaming
  have hE : ∀ (ω : towerBound) (n : CombinatoricsGraphNs16), e.1 ω n = ω (convexMeasureDef_94 τ n) := fun ω n => by
    rw [hτ, ← CombinatoricsGraphNs104.combinatorics_graph_eq_lem_2634 hinv, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  have hee : ∀ (ω : towerBound) (n : CombinatoricsGraphNs16), e.1 ω (convexMeasureDef_94 τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : convexMeasureDef_312 => f.1 ω n) heR.2
  have hoff : ∀ (ω : towerBound) (n : CombinatoricsGraphNs16), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => combinatorics_graph_iff_lem_384.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', convexMeasureDef_94 τ n ∈ I₂ := fun n hn => h_step_hyp_6472 ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, convexMeasureDef_94 τ n ∈ I' := fun n hn => by
    rw [← h_step_hyp_6472] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : towerBound, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨combinatorics_graph_prop_lem_300 (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have h_step_hyp_56662 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : convexMeasureDef_94 τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.combinatorics_graph_mem_lem_344 _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.combinatorics_graph_mem_lem_344  _ (by simp [h_step_hyp_56662, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end ArtinDedekindLSeries.PolynomialRingsNs52.CombinatoricsGraphMetricNs
