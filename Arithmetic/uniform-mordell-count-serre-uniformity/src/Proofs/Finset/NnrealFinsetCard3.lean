module

public import Proofs.Measure.MeasureFilterDistEqZero

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_4366
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem aux_lem_24856 (h : AuxNs938 𝒦) : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by simp [aux_sym_4518]
theorem aux_eq_lem_11186 (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem aux_sym_670 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  rw [aux_sym_4518, aux_sym_4518]
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons a l ih => exact (aux_sym_7451 c _ _).trans (congrArg _ ih)

theorem aux_eq_lem_11881 (h : AuxNs938 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.aux_lem_58 hx hy (h.box _ hz _ hw), ← h.aux_lem_58 hy hz hw, aux_sym_7494 y z, h.aux_lem_58 hz hy hw,
    ← h.aux_lem_58 hx hz (h.box _ hy _ hw)]

theorem aux_sym_8544 (h : AuxNs938 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) :
    (aux_sym_4518 s fun i => u i ⊞₂ v i) = aux_sym_4518 s u ⊞₂ aux_sym_4518 s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => aux_sym_6589 i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 h ha fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi), eq_of_finset_lem_289 h ha hu, eq_of_finset_lem_289 h ha aux_sym_6589,
      ih hu' hv', aux_eq_lem_11881 h (hu a (by simp)) (aux_sym_6589 a (by simp)) ((aux_lem_24856 h).aux_sym_4518 hu') ((aux_lem_24856 h).aux_sym_4518 hv')]

theorem nnreal_card_eq_of_finset_lem (h : AuxNs938 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (aux_sym_4518 s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [eq_of_finset_lem_289 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← aux_sym_2792, one_smul]

theorem sum_eq_lem_800 (h : AuxNs938 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_6129 z (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 h ha hu, h.add _ (hu a (by simp)) _ ((aux_lem_24856 h).aux_sym_4518 hu') _ hz, ih hu', Finset.sum_insert ha]

theorem eq_of_finset_lem_98 (h : AuxNs938 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    aux_sym_4518 (t.map f) u = aux_sym_4518 t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, eq_of_finset_lem_289 h (by simpa using ha) (by simpa using hu), eq_of_finset_lem_289 h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem finset_eq_lem_73 (h : AuxNs938 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    aux_sym_4518 (Finset.range (n + 1)) u = aux_sym_4518 (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, eq_of_finset_lem_289 h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    aux_sym_7494]
theorem finset_eq_lem_29 (h : AuxNs938 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    aux_sym_4518 (Finset.range (n + 1)) u = u 0 ⊞₂ aux_sym_4518 (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', eq_of_finset_lem_289 h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    eq_of_finset_lem_98 h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem finset_eq_lem_106 (h : AuxNs938 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    aux_sym_4518 (Finset.range n) u = aux_sym_4518 Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, eq_of_finset_lem_98 h _ fun i _ => hu _ i.2]
  rfl
theorem finset_eq_lem_12 (h : AuxNs938 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : aux_sym_4518 (Finset.range n) u = aux_sym_4518 (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [finset_eq_lem_73 h mem, h0 n hj n.lt_succ_self, aux_sym_4274, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem aux_sym_5697 {n n' : X} (h : n ⊞₂ n' = 0) : AuxNs5943 {z | aux_sym_5591 n n' z} :=
  ⟨aux_lem_28813 n n', fun c _ hx => aux_sym_5591.smul hx c, fun _ hx _ hy => aux_sym_5591.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
theorem eq_zero_of_finset_lem_39 {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (aux_sym_2786 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, aux_sym_5591 (n i) (n' i) (n l) ∧ aux_sym_5591 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, AuxNs3846 (n i) ∧ auxDef_10762 (n i)) (hn' : ∀ i ∈ s, AuxNs3846 (n' i) ∧ auxDef_10762 (n' i)) :
    aux_sym_4518 s n ⊞₂ aux_sym_4518 s n' = 0 ∧ AuxNs3846 (aux_sym_4518 s n) ∧ AuxNs3846 (aux_sym_4518 s n') ∧
      ∀ z, (∀ i ∈ s, aux_sym_5591 (n i) (n' i) z) → aux_sym_5591 (aux_sym_4518 s n) (aux_sym_4518 s n') z := by
  simp only [← Finset.mem_toList] at aux_sym_2786 comm hn hn' ⊢
  unfold aux_sym_4518
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, aux_sym_5591 (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        aux_sym_5591 (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ AuxNs3846 ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      AuxNs3846 ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, aux_sym_5591 (n i) (n' i) z) →
        aux_sym_5591 ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨aux_lem_28813 _ _, aux_lem_28813 _ _⟩, aux_sym_4274 _, fun q _ => (aux_eq_zero_lem_1076 q).le,
      fun q _ => (aux_eq_zero_lem_1076 q).le, fun z _ => by simp [aux_sym_5591]⟩
  | cons a l ih =>
    obtain ⟨aux_sym_4773, aux_sym_1109, aux_sym_3123, aux_sym_4151, aux_sym_10934⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := aux_lem_24100 (aux_sym_2786 a ha) aux_sym_1109 (aux_sym_4773 a ha).1 (aux_sym_4773 a ha).2
    have shift := fun {x : W.M.F} (hx : AuxNs3846 x) (k : aux_sym_5591 (n a) (n' a) x) =>
      of_nnreal_lem_262 (aux_sym_2786 a ha) (hn a ha) (hn' a ha) hx ((aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_sym_2786 a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨aux_sym_5591.box (aux_sym_2786 i hi) (comm i hi a ha).1 (aux_sym_4773 i hi).1,
      aux_sym_5591.box (aux_sym_2786 i hi) (comm i hi a ha).2 (aux_sym_4773 i hi).2⟩, ?_⟩
    rw [aux_sym_7494 (n a), aux_sym_7494 (n' a)]
    exact ⟨sum, (shift aux_sym_3123 (aux_sym_4773 a ha).1).1, (shift aux_sym_4151 (aux_sym_4773 a ha).2).2, fun z hz => both z (hz a ha) (aux_sym_10934 z hz)⟩

variable {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
omit [W.IsDense] in
theorem aux_sym_610 : AuxNs3846 (0 : W.M.F) := fun q _ => (aux_eq_zero_lem_1076 q).le
theorem aux_eq_lem_10659 (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hu : aux_sym_34 Z' u) :
    aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  simpa using (dist_eq_lem_155 h hN aux_sym_610 (by simpa using hN) hx (aux_lem_5172 Z).1.zero hy hu).2.1
theorem eq_of_nnreal_lem_205 (h : Indep Z Z') {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y')
    (a b : ℝ≥0) : aux_sym_6129 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * aux_sym_2804 x ^ 2 + aux_sym_6129 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (dist_eq_lem_155 h (hN.smul a) (hN.smul b) (aux_sym_2792 a b x ▸ hN.smul _) ((aux_lem_5172 Z).1.smul a _ hx)
    ((aux_lem_5172 Z).1.smul b _ hx) hy hy').2
  rwa [aux_sym_3973, aux_sym_2604, aux_sym_2792] at this
theorem aux_lem_14911 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : AuxNs3846 F) (hF : aux_sym_34 Z F) (h_step_53136 : aux_sym_34 Z' Ξ) (hx : aux_sym_34 Z' x)
    (hy : aux_sym_34 Z' y) (c : ℝ≥0) (hn : aux_sym_7087 Ξ x y) : aux_sym_7087 (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (aux_lem_5172 (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, aux_sym_34 Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [aux_sym_7451, ← mul_smul, ← (eq_of_nnreal_lem_205 h hN hF hz (cone.smul t _ h_step_53136) 1 (t * c)).2, one_smul]
  rw [aux_sym_7087, distNnrealIInfDef, ← hn, distNnrealIInfDef]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (dist_eq_lem_62 h (hN.smul _) ((aux_lem_5172 Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ h_step_53136))
    (cone.box _ hy _ (cone.smul t _ h_step_53136))).1

end aux_sym_4249.aux_sym_1256.aux_sym_4366
