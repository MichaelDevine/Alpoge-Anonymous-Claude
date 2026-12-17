module
public import Proofs.Matrix.MatrixFilterEnnrealEq5

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs5431
open aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_tendsto_nhds_lem_21 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.aux_le_lem_5168 (hX n) Y).trans (T.aux_le_lem_9646 _ (hY n))

theorem tendsto_nhds_lem_307 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.aux_le_lem_7067 _ _ X

theorem tendsto_nhds_le_of_ennreal_lem (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem tendsto_nhds_le_of_ennreal_lem_2 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem aux_ne_lem_121 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.aux_sym_3054 φ S) (T.aux_sym_9569 φ (T.o.pow ι)) ≠ ∞ :=
  T.aux_ne_lem_71 ⟨_, aux_mem_lem_1058 φ hS⟩ ⟨_, aux_mem_lem_162 φ⟩

theorem aux_eq_lem_15613 (n : ℕ) (S : T.Sub ι) : T.aux_sym_3054 (n + 1 : ℕ) S ⊔ T.aux_sym_9569 n (T.o.pow ι) = T.aux_sym_3054 n S :=
  aux_eq_lem_5387 (by exact_mod_cast n.le_succ) S

theorem tendsto_nhds_le_lem_17 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.aux_sym_3054 n S ≤ T.aux_sym_3054 n (A k)) ∧
      Tendsto (fun k => T.rel (T.aux_sym_3054 n (A k)) (T.aux_sym_3054 n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := tendsto_nhds_le_of_ennreal_lem (A := fun k => T.aux_sym_3054 n (A k)) (fun k => aux_mem_lem_1058 _ (hA k))
    (fun k l h => aux_le_lem_822 _ (anti h)) (aux_ne_lem_121 n (hA 0)) fun k =>
      T.aux_le_lem_9646 _ (aux_le_lem_5947 _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.aux_sym_9569 n (T.o.pow ι) := by
    have hs := by simpa only [aux_eq_lem_15613] using tendsto_nhds_lem_307 (hlim (n + 1)) (T.aux_sym_9569 n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.aux_sym_9569 n (T.o.pow ι) ≤ T.aux_sym_3054 n (A k) :=
      aux_eq_lem_15613 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_tendsto_nhds_lem_21 (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (le_of_tendsto_nhds_lem_21 (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.aux_sym_3054 n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem tendsto_nhds_le_lem_27 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.aux_sym_3054 n (A k) ≤ T.aux_sym_3054 n S) ∧
        Tendsto (fun k => T.rel (T.aux_sym_3054 n S) (T.aux_sym_3054 n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := tendsto_nhds_le_of_ennreal_lem_2 (A := fun k => T.aux_sym_3054 n (A k)) (fun k => aux_mem_lem_1058 _ (hA k))
    (fun k l h => aux_le_lem_822 _ (mono h)) (aux_ne_lem_121 n hU) fun k =>
      (T.aux_le_lem_5168 (aux_le_lem_822 _ (hAU k)) _).trans (T.aux_le_lem_9646 _ (aux_le_lem_5947 _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.aux_sym_9569 n (T.o.pow ι) := by
    have hs := by simpa only [aux_eq_lem_15613] using tendsto_nhds_lem_307 (hlim (n + 1)) (T.aux_sym_9569 n (T.o.pow ι))
    have le k : T.aux_sym_3054 n (A k) ≤ L (n + 1) ⊔ T.aux_sym_9569 n (T.o.pow ι) :=
      aux_eq_lem_15613 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_tendsto_nhds_lem_21 (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (le_of_tendsto_nhds_lem_21 (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.aux_sym_3054 n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem aux_eq_lem_16206 {s : Set (T.Sub ι)} (h : T.AuxNs4482 s S) : T.aux_sym_9910 s = S := by
  have e : ∃ S, T.AuxNs4482 s S := ⟨S, h⟩
  simp only [aux_sym_223.aux_sym_9910, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem aux_eq_lem_3211 {s : Set (T.Sub ι)} (h : T.AuxNs1647 s S) : T.auxDef_54 s = S := by
  have e : ∃ S, T.AuxNs1647 s S := ⟨S, h⟩
  simp only [aux_sym_223.auxDef_54, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem tendsto_nhds_exists_lem_11 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.AuxNs4482 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.aux_sym_3054 φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := tendsto_nhds_le_lem_17 (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => aux_le_lem_7928 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact aux_le_lem_7928 hS (hA t) fun n =>
      ((aux_le_lem_5036 _ S).trans ((hle n).1 ⌈t⌉₊)).trans (aux_le_lem_822 _ (anti (Nat.le_ceil t)))
  · exact le_of_tendsto_nhds_lem_21 (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (aux_le_lem_5036 _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.aux_le_lem_5168 ((anti (Nat.floor_le ht)).trans (aux_le_lem_5036 _ _)) _).trans
      (T.aux_le_lem_9646 _ (aux_le_lem_5700 (Nat.le_ceil φ) S))

theorem tendsto_nhds_exists_of_nnreal_lem {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.AuxNs1647 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.aux_sym_3054 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := tendsto_nhds_le_lem_27 (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => aux_le_lem_7928 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact aux_le_lem_7928 (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (aux_le_lem_5036 _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact le_of_tendsto_nhds_lem_21 (A := fun _ => _) (hle n).2 (fun _ => aux_le_lem_5036 _ _)
      fun k => aux_le_lem_822 _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.aux_le_lem_9646 _
      ((aux_le_lem_822 _ (mono (Nat.floor_le t.2))).trans (aux_le_lem_5700 (Nat.le_ceil φ) _))).trans
      (T.aux_le_lem_5168 (aux_le_lem_5036 _ S) _)

theorem aux_ne_lem_189 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (aux_mem_lem_1058 0 hS)).1 (T.aux_le_lem_5168 (aux_le_lem_5036 0 S) _)

theorem aux_mem_lem_224 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := tendsto_nhds_le_of_ennreal_lem (A := fun n : ℕ => T.aux_sym_3054 n S) (fun n => aux_mem_lem_1058 _ hS)
    (fun m n h => aux_le_lem_5700 (Nat.cast_le.2 h) S) h fun n =>
      (T.aux_le_lem_9646 _ (aux_le_lem_5036 _ S)).trans <| (T.aux_eq_lem_3497 _ S).le.trans <|
        T.aux_le_lem_5168 (T.aux_sym_2354 _ (Nat.cast_nonneg 0) _ (T.fld_1412 ι (T.aux_sym_2712 ι))) S
  exact le_antisymm (aux_le_lem_7928 (T.fld_1412 ι hB) hS hBS)
    (le_of_tendsto_nhds_lem_21 (B := fun _ => B) hlim (fun _ => aux_le_lem_5036 _ S) fun _ => le_rfl) ▸ hB

end aux_sym_4249.AuxNs5431
