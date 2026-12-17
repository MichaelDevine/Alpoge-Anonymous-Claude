module

public import Proofs.Matrix.MatrixFilterEnnrealEq2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs5431
open aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_tendsto_nhds_lem_21 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toAuxStruct318.aux_le_lem_5168 (hX n) Y).trans (T.toAuxStruct318.aux_le_lem_9646 _ (hY n))

theorem tendsto_nhds_lem_307 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toAuxStruct318.aux_le_lem_7067 _ _ _

theorem tendsto_nhds_le_of_ennreal_lem (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem tendsto_nhds_le_of_ennreal_lem_2 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem aux_ne_lem_121 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.aux_sym_3054 φ S) (T.aux_sym_9569 φ (T.o.pow ι)) ≠ ∞ :=
  AuxStruct262.aux_ne_lem_71 (N := T.toAuxStruct262) ⟨_, aux_mem_lem_1058 φ hS⟩ ⟨_, aux_mem_lem_162 φ⟩

theorem aux_eq_lem_15613 (n : ℕ) (S : T.Sub ι) : T.aux_sym_3054 (n + 1 : ℕ) S ⊔ T.aux_sym_9569 n (T.o.pow ι) = T.aux_sym_3054 n S :=
  aux_eq_lem_5387 (Nat.cast_le.2 n.le_succ) S

theorem tendsto_nhds_le_lem_17 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.aux_sym_3054 n S ≤ T.aux_sym_3054 n (A k)) ∧ Tendsto (fun k => T.rel (T.aux_sym_3054 n (A k)) (T.aux_sym_3054 n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendsto_nhds_le_of_ennreal_lem (A := fun k => T.aux_sym_3054 n (A k))
    (fun k => aux_mem_lem_1058 n (hA k)) (fun k k' h => aux_le_lem_822 n (anti h)) (aux_ne_lem_121 n (hA 0))
    fun k => T.toAuxStruct318.aux_le_lem_9646 _ (aux_le_lem_5947 n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_tendsto_nhds_lem_21 (tendsto_nhds_lem_307 (lim (n + 1)) _) (fun k => (le n k).trans (aux_eq_lem_15613 n _).ge) fun _ => le_rfl)
    (le_of_tendsto_nhds_lem_21 (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (aux_eq_lem_15613 n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.aux_sym_3054 n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem tendsto_nhds_le_lem_27 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.aux_sym_3054 n (A k) ≤ T.aux_sym_3054 n S) ∧ Tendsto (fun k => T.rel (T.aux_sym_3054 n S) (T.aux_sym_3054 n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendsto_nhds_le_of_ennreal_lem_2 (A := fun k => T.aux_sym_3054 n (A k))
    (fun k => aux_mem_lem_1058 n (hA k)) (fun k k' h => aux_le_lem_822 n (mono h)) (aux_ne_lem_121 n hU)
    fun k => (T.toAuxStruct318.aux_le_lem_5168 (aux_le_lem_822 n (hAU k)) _).trans
      (T.toAuxStruct318.aux_le_lem_9646 _ (aux_le_lem_5947 n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_tendsto_nhds_lem_21 (lim n) (fun _ => le_rfl)
      fun k => (aux_eq_lem_15613 n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (le_of_tendsto_nhds_lem_21 (tendsto_nhds_lem_307 (lim (n + 1)) _) (fun _ => le_rfl) fun k => (aux_eq_lem_15613 n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.aux_sym_3054 n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem aux_eq_lem_16206 {s : Set (T.Sub ι)} (h : T.AuxNs4482 s S) : T.aux_sym_9910 s = S := by
  have ex : ∃ S, T.AuxNs4482 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [aux_sym_9910, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem aux_eq_lem_3211 {s : Set (T.Sub ι)} (h : T.AuxNs1647 s S) : T.auxDef_54 s = S := by
  have ex : ∃ S, T.AuxNs1647 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [auxDef_54, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem tendsto_nhds_exists_lem_11 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.AuxNs4482 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.aux_sym_3054 φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendsto_nhds_le_lem_17 (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => aux_le_lem_7928 hS (hA t) fun n => ?_,
    fun B hB le => aux_le_lem_7928 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (aux_le_lem_5036 n S).trans (((h n).1 ⌈t⌉₊).trans (aux_le_lem_822 n (anti (Nat.le_ceil t))))
  · exact le_of_tendsto_nhds_lem_21 (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (aux_le_lem_5036 n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toAuxStruct318.aux_le_lem_5168 ((anti (Nat.floor_le ht)).trans (aux_le_lem_5036 _ _)) _).trans
      (T.toAuxStruct318.aux_le_lem_9646 _ (aux_le_lem_5700 (Nat.le_ceil φ) S))

theorem tendsto_nhds_exists_of_nnreal_lem {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.AuxNs1647 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.aux_sym_3054 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendsto_nhds_le_lem_27 (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => aux_le_lem_7928 (hA t) hS fun n => ?_,
    fun B hB le => aux_le_lem_7928 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (aux_le_lem_5036 n _)).trans ((h n).1 ⌈t⌉₊)
  · exact le_of_tendsto_nhds_lem_21 (h n).2 (fun _ => aux_le_lem_5036 n S) fun k => aux_le_lem_822 n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toAuxStruct318.aux_le_lem_5168 (aux_le_lem_5036 _ S) _).trans (T.toAuxStruct318.aux_le_lem_9646 _
      ((aux_le_lem_5700 (Nat.le_ceil φ) _).trans (aux_le_lem_822 φ (mono (Nat.floor_le zero_le)))))

theorem aux_ne_lem_189 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (aux_mem_lem_1058 0 hS)).1 (T.toAuxStruct318.aux_le_lem_5168 (aux_le_lem_5036 0 S) _)

theorem aux_mem_lem_224 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := tendsto_nhds_le_of_ennreal_lem (A := fun n => T.aux_sym_3054 n S) (fun n => aux_mem_lem_1058 n hS)
    (fun n n' hn => aux_le_lem_5700 (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (aux_mem_lem_1058 (0 : ℕ) hS)).1, h⟩)
    fun n => (T.aux_le_lem_7259 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toAuxStruct318.aux_le_lem_9646 _ (aux_le_lem_5036 n S)) _)
  rwa [le_antisymm (le_of_tendsto_nhds_lem_21 lim (fun n => aux_le_lem_5036 n S) fun _ => le_rfl) (aux_le_lem_7928 (T.fld_1412 ι hB) hS le)]

end aux_sym_4249.AuxNs5431
