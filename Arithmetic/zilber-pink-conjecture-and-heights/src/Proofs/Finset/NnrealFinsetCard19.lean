module

public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_4366
open aux_sym_10020 AuxNs355
section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem aux_lem_24856 (h : AuxNs938 𝒦) : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by simp [aux_sym_4518]
theorem aux_eq_lem_11186 (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem aux_sym_670 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  simp only [aux_sym_4518]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [aux_sym_7451, ih]
theorem aux_eq_lem_11881 (h : AuxNs938 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.aux_lem_58 (h.box _ hx _ hy) hz hw, h.aux_lem_58 hx hy hz, aux_sym_7494 y z, ← h.aux_lem_58 hx hz hy,
    h.aux_lem_58 (h.box _ hx _ hz) hy hw]
theorem aux_sym_8544 (h : AuxNs938 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) :
    (aux_sym_4518 s fun i => u i ⊞₂ v i) = aux_sym_4518 s u ⊞₂ aux_sym_4518 s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨aux_sym_692, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, aux_sym_4233⟩ := (Finset.forall_mem_insert _ _ _).1 aux_sym_6589
    rw [eq_of_finset_lem_289 h ha fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi), eq_of_finset_lem_289 h ha hu,
      eq_of_finset_lem_289 h ha aux_sym_6589, ih us aux_sym_4233, aux_eq_lem_11881 h aux_sym_692 va ((aux_lem_24856 h).aux_sym_4518 us) ((aux_lem_24856 h).aux_sym_4518 aux_sym_4233)]
theorem nnreal_card_eq_of_finset_lem (h : AuxNs938 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (aux_sym_4518 s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [eq_of_finset_lem_289 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← aux_sym_2792, one_smul]
theorem sum_eq_lem_800 (h : AuxNs938 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_6129 z (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨aux_sym_692, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [eq_of_finset_lem_289 h ha hu, h.add _ aux_sym_692 _ ((aux_lem_24856 h).aux_sym_4518 us) _ hz, ih us, Finset.sum_insert ha]
theorem eq_of_finset_lem_98 (h : AuxNs938 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : aux_sym_4518 (t.map f) u = aux_sym_4518 t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨aux_sym_692, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, eq_of_finset_lem_289 h (by simpa using ha), eq_of_finset_lem_289 h ha hu, ih us]
    simpa using ⟨aux_sym_692, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem finset_eq_lem_73 (h : AuxNs938 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    aux_sym_4518 (Finset.range (n + 1)) u = aux_sym_4518 (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [eq_of_finset_lem_289 h Finset.notMem_range_self hu', aux_sym_7494]
theorem finset_eq_lem_29 (h : AuxNs938 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    aux_sym_4518 (Finset.range (n + 1)) u = u 0 ⊞₂ aux_sym_4518 (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [eq_of_finset_lem_289 h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (eq_of_finset_lem_98 h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem finset_eq_lem_106 (h : AuxNs938 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    aux_sym_4518 (Finset.range n) u = aux_sym_4518 Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact eq_of_finset_lem_98 h _ fun i _ => hu i i.isLt
theorem finset_eq_lem_12 (h : AuxNs938 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : aux_sym_4518 (Finset.range n) u = aux_sym_4518 (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [finset_eq_lem_73 h hK, h0 m hjm (by omega), aux_sym_4274, ih fun i hi hi' => h0 i hi (by omega)]
theorem aux_sym_5697 {n n' : X} (h : n ⊞₂ n' = 0) : AuxNs5943 {z | aux_sym_5591 n n' z} :=
  ⟨aux_lem_28813 n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
omit [W.IsDense] in
theorem aux_sym_610 : AuxNs3846 (0 : W.M.F) := fun p _ => (aux_eq_zero_lem_1076 p).le
theorem eq_zero_of_finset_lem_39 {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (aux_sym_2786 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, aux_sym_5591 (n i) (n' i) (n l) ∧ aux_sym_5591 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, AuxNs3846 (n i) ∧ auxDef_10762 (n i)) (hn' : ∀ i ∈ s, AuxNs3846 (n' i) ∧ auxDef_10762 (n' i)) :
    aux_sym_4518 s n ⊞₂ aux_sym_4518 s n' = 0 ∧ AuxNs3846 (aux_sym_4518 s n) ∧ AuxNs3846 (aux_sym_4518 s n') ∧
      ∀ z, (∀ i ∈ s, aux_sym_5591 (n i) (n' i) z) → aux_sym_5591 (aux_sym_4518 s n) (aux_sym_4518 s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ AuxNs3846 x ∧ AuxNs3846 x' ∧ (∀ b ∈ s, aux_sym_5591 (n b) (n' b) x ∧ aux_sym_5591 (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, aux_sym_5591 (n i) (n' i) z) → aux_sym_5591 x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨aux_sym_4274 0, aux_sym_610, aux_sym_610, fun _ _ => ⟨aux_lem_28813 _ _, aux_lem_28813 _ _⟩,
      fun z _ => by simp [aux_sym_5591]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, aux_sym_3994⟩ := aux_lem_24100 (aux_sym_2786 a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : AuxNs3846 x) (k : aux_sym_5591 (n a) (n' a) x) =>
      of_nnreal_lem_262 (aux_sym_2786 a ha) (hn a ha) (hn' a ha) hx ((aux_sym_6440.aux_sym_9799.aux_iff_lem_232 (aux_sym_2786 a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, aux_sym_7494 (n a), aux_sym_7494 (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (aux_sym_2786 b hb) (comm b hb a ha).1,
        (hp b hb).2.box (aux_sym_2786 b hb) (comm b hb a ha).2⟩, fun z hz' => aux_sym_3994 z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
theorem aux_eq_lem_10659 (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y)
    (hu : aux_sym_34 Z' u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  have := (dist_eq_lem_155 h hN aux_sym_610 (by rwa [aux_sym_4274]) hx (aux_lem_5172 Z).1.zero hy hu).2.1
  rwa [aux_sym_3680, aux_eq_zero_lem_235, zero_add] at this
theorem eq_of_nnreal_lem_205 (h : Indep Z Z') {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y)
    (hy' : aux_sym_34 Z' y') (a b : ℝ≥0) : aux_sym_6129 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * aux_sym_2804 x ^ 2 + aux_sym_6129 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := dist_eq_lem_155 h (hN.smul a) (hN.smul b) (by rw [aux_sym_2792]; exact hN.smul _)
    ((aux_lem_5172 Z).1.smul a x hx) ((aux_lem_5172 Z).1.smul b x hx) hy hy'
  rw [aux_sym_3973, aux_sym_2604, aux_sym_2792] at this
  exact this.2
theorem aux_lem_14911 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : AuxNs3846 F) (hF : aux_sym_34 Z F) (h_step_53136 : aux_sym_34 Z' Ξ)
    (hx : aux_sym_34 Z' x) (hy : aux_sym_34 Z' y) (c : ℝ≥0) (hn : aux_sym_7087 Ξ x y) :
    aux_sym_7087 (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (aux_lem_5172 Z').1.smul t Ξ h_step_53136
  have key : ∀ (t : ℝ≥0) {w}, aux_sym_34 Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [aux_sym_7451, smul_smul, ← (eq_of_nnreal_lem_205 h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold aux_sym_7087 distNnrealIInfDef at hn ⊢
  simp only [key _ hx, key _ hy, (dist_eq_lem_62 h (hN.smul _) ((aux_lem_5172 Z).1.smul _ F hF)
    ((aux_lem_5172 Z').1.box _ hx _ (ht _)) ((aux_lem_5172 Z').1.box _ hy _ (ht _))).1]
  exact hn
end aux_sym_4249.aux_sym_1256.aux_sym_4366
