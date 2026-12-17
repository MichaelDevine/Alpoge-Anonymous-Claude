module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2399
universe u

variable {R : Type} [CommRing R] {M : AuxStruct318.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_7107 (A B C : M.toAuxStruct26.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (aux_le_lem_7259 M A B C) (aux_le_lem_7259 M C B A)

scoped instance h_step_12031 : PseudoEMetricSpace (M.toAuxStruct26.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [aux_eq_zero_lem_1373, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := aux_le_lem_7107

theorem aux_eq_lem_3077 (A B : M.toAuxStruct26.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem aux_le_lem_3030 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem aux_le_lem_7354 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_nhds_iff_of_filter_lem {α : Type*} {l : Filter α} {A : α → M.toAuxStruct26.Sub ι} {B : M.toAuxStruct26.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, aux_eq_lem_3077]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem aux_iff_lem_24 {A : ℕ → M.toAuxStruct26.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  refine ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => (aux_le_lem_3030 _ _).trans (hk m hm n hn).le,
    fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  obtain ⟨k, hk⟩ := h (δ / 2) (ENNReal.half_pos h₀.ne')
  refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ h₁⟩
  rw [← ENNReal.add_halves δ]
  exact add_le_add (hk m hm n hn) (hk n hn m hm)

theorem eq_of_tendsto_nhds_lem_3 {N : AuxStruct328.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.toAuxStruct26.Sub ι}
    {B C : N.toAuxStruct26.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h : edist B C = 0 := (tendsto_nhds_unique_inseparable hB hC).edist_eq_zero
  exact le_antisymm (N.strict (add_eq_zero.1 h).1) (N.strict (add_eq_zero.1 h).2)

theorem continuous_lem_128 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (aux_le_lem_7259 M _ q.1 _).trans (add_le_add le_rfl (aux_le_lem_7259 M _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((aux_le_lem_3030 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((aux_le_lem_7354 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_lem_188 {f : M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_lem_148 {f : M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toAuxStruct26.Sub ι} {S S' : M.toAuxStruct26.Sub ι} {B : α → M.toAuxStruct26.Sub κ}
  {T : M.toAuxStruct26.Sub κ}
theorem tendsto_nhds_lem_214 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_lem_128.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_nhds_of_matrix_lem (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_lem_188 (aux_le_lem_1306 M t)).tendsto S).comp h
theorem tendsto_nhds_of_matrix_lem_2 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).aux_sym_254 t) l (𝓝 (T.aux_sym_254 t)) :=
  ((continuous_lem_188 (le_of_matrix_lem_122 M t)).tendsto T).comp h
theorem tendsto_nhds_lem_5 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using
    ((continuous_lem_148 (aux_le_lem_10618 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_nhds_lem_2 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  simpa only [Function.comp_def] using
    ((continuous_lem_148 (aux_le_lem_1911 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
end Tendsto

private theorem sum_lem_88 (hM : M.AuxNs416) (u : ℕ → M.toAuxStruct26.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toAuxStruct26.Sub ι, ∀ n, (∀ k, M.rel (u (k + n)) (D n) = 0) ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have run : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤
      ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := fun n k => by
    induction k with
    | zero => simpa using aux_eq_zero_lem_1373 M _
    | succ k ih =>
      rw [Finset.sum_range_succ_comm]
      refine (aux_le_lem_7259 M _ (partialSups (fun j => u (j + n)) k) _).trans (add_le_add ?_ ih)
      rw [partialSups_add_one, sup_comm, aux_eq_lem_15046, Nat.add_right_comm]
      exact aux_le_lem_9646 M _ (le_partialSups (fun j => u (j + n)) k)
  have hb : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) :=
    fun n k => (run n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => hM.up (partialSups fun j => u (j + n)) (partialSups _).monotone
    (ne_top_of_le_ne_top (hfin n) (iSup_le fun k => by simpa using hb n k))
  refine ⟨D, fun n => ⟨fun k => le_zero_iff.1 ?_, ?_⟩⟩
  · exact (aux_le_lem_5168 M (le_partialSups (fun j => u (j + n)) k) _).trans (hD n k).le
  · refine ge_of_tendsto' (by simpa using (hlim n).add_const _) fun k =>
      (aux_le_lem_7259 M _ _ _).trans (add_le_add le_rfl (hb n k))

private theorem tendsto_nhds_exists_of_sum_lem (hM : M.AuxNs416) (u : ℕ → M.toAuxStruct26.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => aux_le_lem_7354 _ _)
  obtain ⟨D, hD⟩ := sum_lem_88 hM u h'
  have h_step_32482 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  let E : ℕ → M.toAuxStruct26.Sub ι := fun n => (Finset.range (n + 1)).inf D
  have hE : Antitone E := fun m n hmn => Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have h_step_10826 : ∀ n, E n ≤ D n := fun n => Finset.inf_le (Finset.self_mem_range_succ n)
  have h_step_15817 : ∀ n, M.rel (u n) (E n) = 0 := fun n => by
    refine Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.aux_sym_7315 le_top) (fun X hX Y hY => ?_)
      fun k hk => ?_
    · simpa [hX, hY] using aux_le_lem_10618 M (u n) X (u n) Y
    · simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] using (hD k).1 (n - k)
  have aux_sym_7917 : ∀ n, M.rel (E 0) (E n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (aux_le_lem_7259 M _ (u 0) _).trans (add_le_add ((aux_le_lem_5168 M (h_step_10826 0) _).trans (hD 0).2) ?_)
    refine (aux_le_lem_7259 M _ (u n) _).trans ?_
    rw [h_step_15817, add_zero]
    exact (aux_le_lem_3030 _ _).trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _))
  obtain ⟨F, hF, hlim⟩ := hM.down E hE (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le aux_sym_7917))
  refine ⟨F, tendsto_nhds_iff_of_filter_lem.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h_step_32482) (fun _ => zero_le) fun n => add_le_add ?_ ?_)⟩
  · simpa [h_step_15817] using aux_le_lem_7259 M (u n) (E n) F
  · simpa [hF] using (aux_le_lem_7259 M F (E n) (u n)).trans (add_le_add le_rfl (aux_le_lem_5168 M (h_step_10826 n) _))

theorem aux_lem_25329 (hM : M.AuxNs416) : CompleteSpace (M.toAuxStruct26.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => tendsto_nhds_exists_of_sum_lem hM u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]

theorem aux_lem_21994 (hM : M.AuxNs416) {A : ℕ → M.toAuxStruct26.Sub ι} (hA : CauchySeq A) : ∃ B, Tendsto A atTop (𝓝 B) :=
  have := aux_lem_25329 (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem le_of_ennreal_nnreal_lem_17 {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  obtain ⟨k, hk⟩ : ∃ k, ⨆ n, a n < a k + ε := by
    by_contra! hcon
    have := iSup_le hcon
    rw [← ENNReal.iSup_add] at this
    exact (ENNReal.lt_add_right h hε.ne').not_ge this
  exact ⟨k, fun m => (le_iSup a m).trans (hk.le.trans_eq (add_comm _ _))⟩

theorem of_i_sup_lem_4 {A : ℕ → M.toAuxStruct26.Sub ι} (hA : Monotone A) (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) :
    CauchySeq A := by
  refine aux_iff_lem_24.2 fun ε hε => (le_of_ennreal_nnreal_lem_17 h hε).imp fun k hk m hm n hn => ?_
  refine (aux_le_lem_9646 M _ (hA hn)).trans ?_
  have fin : M.rel (A k) (A 0) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  rw [← ENNReal.add_le_add_iff_right fin, ← M.rel_add (hA k.zero_le) (hA hm)]
  exact hk m

theorem of_i_sup_lem_3 {A : ℕ → M.toAuxStruct26.Sub ι} (hA : Antitone A) (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) :
    CauchySeq A := by
  refine aux_iff_lem_24.2 fun ε hε => (le_of_ennreal_nnreal_lem_17 h hε).imp fun k hk m hm n hn => ?_
  refine (aux_le_lem_5168 M (hA hm) _).trans ?_
  have fin : M.rel (A 0) (A k) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  rw [← ENNReal.add_le_add_iff_left fin, ← M.rel_add (hA hn) (hA k.zero_le), add_comm]
  exact hk n

theorem of_tendsto_nhds_lem_20 (h : ∀ ι [Fintype ι] (A : ℕ → M.toAuxStruct26.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.AuxNs416 where
  up A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (of_i_sup_lem_4 hA hb)
    refine ⟨B, fun n => ?_, by simpa [aux_eq_zero_lem_1373] using tendsto_nhds_lem_214 (tendsto_const_nhds (x := B)) hB⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_nhds_lem_214 (tendsto_const_nhds (x := A n)) hB) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.aux_sym_7315 (hA hm)
  down A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (of_i_sup_lem_3 hA hb)
    refine ⟨B, fun n => ?_, by simpa [aux_eq_zero_lem_1373] using tendsto_nhds_lem_214 hB (tendsto_const_nhds (x := B))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_nhds_lem_214 hB (tendsto_const_nhds (x := A n))) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.aux_sym_7315 (hA hm)

end aux_sym_4249.AuxNs2399
