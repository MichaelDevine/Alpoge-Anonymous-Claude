module

public import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3498
variable {R : Type} [CommRing R] {M : AuxStruct328.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_7107 (A B C : M.toAuxStruct26.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.aux_le_lem_7259 A B C) (M.aux_le_lem_7259 C B A)

theorem aux_eq_lem_553 {A B : M.toAuxStruct26.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance h_step_12031 : EMetricSpace (M.toAuxStruct26.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.aux_eq_zero_lem_1373, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := aux_le_lem_7107
  eq_of_edist_eq_zero := aux_eq_lem_553

theorem aux_eq_lem_3077 (A B : M.toAuxStruct26.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem aux_le_lem_3030 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem aux_le_lem_7354 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_nhds_iff_of_filter_lem {α : Type*} {l : Filter α} {A : α → M.toAuxStruct26.Sub ι} {B : M.toAuxStruct26.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, aux_eq_lem_3077]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem continuous_lem_128 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.aux_le_lem_7259 _ q.1 _).trans (add_le_add le_rfl (M.aux_le_lem_7259 _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((aux_le_lem_3030 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((aux_le_lem_7354 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous_lem_188 {f : M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_lem_148 {μ : Type} [Fintype μ] {f : M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub κ → M.toAuxStruct26.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem continuous_of_matrix_lem (t : Matrix κ ι R) : Continuous (AuxStruct26.Sub.map (M := M.toAuxStruct26) t) :=
  continuous_lem_188 (M.aux_le_lem_1306 t)
theorem continuous_of_matrix_lem_2 (t : Matrix κ ι R) : Continuous (AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) t) :=
  continuous_lem_188 (M.le_of_matrix_lem_122 t)
theorem continuous_lem_5 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => p.1 ⊓ p.2 :=
  continuous_lem_148 M.aux_le_lem_10618
theorem continuous_lem : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => p.1 ⊔ p.2 :=
  continuous_lem_148 M.aux_le_lem_1911
theorem continuous_lem_158 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub κ => p.1.aux_sym_6126 p.2 :=
  continuous_lem_148 fun A A' B B' => (M.aux_eq_lem_368 A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toAuxStruct26.Sub ι} {S S' : M.toAuxStruct26.Sub ι} {B : α → M.toAuxStruct26.Sub κ}
  {T : M.toAuxStruct26.Sub κ}
theorem tendsto_nhds_lem_214 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_lem_128.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_nhds_of_matrix_lem (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_matrix_lem t).tendsto S).comp h
theorem tendsto_nhds_of_matrix_lem_2 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).aux_sym_254 t) l (𝓝 (T.aux_sym_254 t)) := ((continuous_of_matrix_lem_2 t).tendsto T).comp h
theorem tendsto_nhds_lem_5 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (continuous_lem_5.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_nhds_lem_159 (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).aux_sym_6126 (B x)) l (𝓝 (S.aux_sym_6126 T)) := by
  simpa only [Function.comp_def] using (continuous_lem_158.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem aux_sym_320 : IsClosed {p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.aux_sym_7315, M.strict⟩
  rw [h]
  exact isClosed_eq continuous_lem_128 continuous_const

private def auxDef_2315 (u : ℕ → M.toAuxStruct26.Sub ι) (n : ℕ) : ℕ → M.toAuxStruct26.Sub ι
  | 0 => u n
  | k + 1 => auxDef_2315 u n k ⊔ u (k + 1 + n)

private theorem aux_le_lem_4468 (u : ℕ → M.toAuxStruct26.Sub ι) (n k : ℕ) : u (k + n) ≤ auxDef_2315 u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem aux_mono_lem_104 (u : ℕ → M.toAuxStruct26.Sub ι) (n : ℕ) : Monotone (auxDef_2315 u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem aux_le_lem_8475 (u : ℕ → M.toAuxStruct26.Sub ι) (n k : ℕ) : auxDef_2315 u (n + 1) k ≤ auxDef_2315 u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [auxDef_2315, add_comm])).trans (aux_le_lem_4468 u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem finset_sum_le_lem_60 (u : ℕ → M.toAuxStruct26.Sub ι) (n k : ℕ) :
    M.rel (auxDef_2315 u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.aux_eq_zero_lem_1373 _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.aux_le_lem_7259 _ (auxDef_2315 u n k) _).trans (add_le_add ?_ ih)
    rw [auxDef_2315, M.aux_eq_lem_3497, Nat.add_right_comm]
    exact M.aux_le_lem_9646 _ (aux_le_lem_4468 u n k)

private theorem sum_lem_88 (u : ℕ → M.toAuxStruct26.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toAuxStruct26.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (auxDef_2315 u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (finset_sum_le_lem_60 u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (auxDef_2315 u n) (aux_mono_lem_104 u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (auxDef_2315 u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (auxDef_2315 u n k) + c) ?_ fun k =>
      (M.aux_le_lem_7259 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.aux_le_lem_5168 (aux_le_lem_8475 u n k) _).trans (hD n (k + 1)).le

theorem tendsto_nhds_exists_of_sum_lem (u : ℕ → M.toAuxStruct26.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => aux_le_lem_7354 _ _)
  obtain ⟨D, hanti, hD⟩ := sum_lem_88 u h'
  have h_step_32482 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have aux_sym_7917 : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.aux_le_lem_7259 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.aux_le_lem_9646 _ (hD n).1).trans ((aux_le_lem_3030 _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le aux_sym_7917))
  refine ⟨E, tendsto_nhds_iff_of_filter_lem.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h_step_32482) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.aux_le_lem_5168 (hD n).1 _) (M.aux_le_lem_5168 (M.strict (hE n)) _)

scoped instance aux_lem_25329 : CompleteSpace (M.toAuxStruct26.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => tendsto_nhds_exists_of_sum_lem u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end aux_sym_3498

end aux_sym_4249
