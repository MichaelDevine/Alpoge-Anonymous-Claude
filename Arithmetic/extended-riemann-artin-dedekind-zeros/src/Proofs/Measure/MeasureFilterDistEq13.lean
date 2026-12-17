module

public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs2796

open aux_sym_10020 AuxNs355

section Cone

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type}

private theorem of_list_lem_36 [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, aux_sym_3680]
      simp [Ne.symm hb]

theorem aux_eq_lem_11186 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    aux_sym_4518 s u = aux_sym_4518 s v := by
  unfold aux_sym_4518
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem aux_eq_lem_14272 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    aux_sym_4518 {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold aux_sym_4518
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, aux_sym_4274]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [aux_sym_7494]

theorem finset_eq_lem_94 (u : Fin 2 → X) : aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact aux_eq_lem_14272 (by decide) u

theorem eq_zero_of_finset_lem_6 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : aux_sym_4518 s u = 0 := by
  rw [aux_eq_lem_11186 (v := fun _ => 0) h, aux_sym_4518]
  induction s.toList <;> simp_all [aux_sym_4274]

theorem aux_eq_lem_3505 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : aux_sym_4518 s u = u a := by
  classical
  rw [aux_sym_4518, of_list_lem_36 s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem AuxNs938.aux_sym_6586 {𝒦 : Set X} (h : AuxNs938 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.aux_lem_58 ha hb (h.box c hc d hd), ← h.aux_lem_58 hb hc hd, aux_sym_7494 b c,
    h.aux_lem_58 hc hb hd, ← h.aux_lem_58 ha hc (h.box b hb d hd)]

theorem aux_sym_8544 {𝒦 : Set X} (h : AuxNs938 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) :
    aux_sym_4518 s u ⊞₂ aux_sym_4518 s v = aux_sym_4518 s fun i => u i ⊞₂ v i := by
  classical
  have hc : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4518, aux_sym_4274]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [eq_of_finset_lem_289 h ha hu, eq_of_finset_lem_289 h ha aux_sym_6589,
      eq_of_finset_lem_289 h ha fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi),
      AuxNs938.aux_sym_6586 h (hu a ha') (hc.aux_sym_4518 (hs hu)) (aux_sym_6589 a ha') (hc.aux_sym_4518 (hs aux_sym_6589)),
      ih (hs hu) (hs aux_sym_6589)]

theorem aux_eq_lem_5545 (ξ x : X) : aux_sym_6129 ξ (x ⊞₂ ξ) = aux_sym_6129 ξ x + aux_sym_2804 ξ ^ 2 := by
  rw [aux_sym_7494, aux_sym_6129, aux_eq_lem_15214, dist_eq_lem_127]
  ring

theorem aux_eq_zero_lem_984 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : aux_sym_6129 x n = 0 ∧ aux_sym_6129 x n' = 0)
    (hy : aux_sym_6129 y n = 0 ∧ aux_sym_6129 y n' = 0) : aux_sym_6129 (x ⊞₂ y) n = 0 ∧ aux_sym_6129 (x ⊞₂ y) n' = 0 := by
  have e1 := aux_lem_27896 n x y; have e2 := aux_lem_27896 n' x y; have aux_sym_7858 := aux_lem_27896 (x ⊞₂ y) n n'
  rw [h, aux_eq_zero_lem_235] at aux_sym_7858
  simp only [aux_sym_876 n, aux_sym_876 n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem aux_le_lem_1222 (u : ℕ → X) (N : ℕ) : (N + 1) * aux_sym_2804 (aux_sym_2528 u N) ≤ aux_sym_2804 (aux_sym_5842 u (N + 1)) := by
  have self := (sum_le_of_finset_lem_20 _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * aux_sym_6129 (u i) (aux_sym_2528 u N) = aux_sym_2804 (aux_sym_2528 u N) ^ 2 at self
  have up := (finset_sum_le_lem_19 (aux_sym_2528 u N) u (N + 1)).trans ((le_abs_self _).trans (aux_le_lem_2748 _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [aux_sym_876 (aux_sym_2528 u N), self] at up
  rcases (aux_sym_6881 (aux_sym_2528 u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact aux_sym_6881 _
  · nlinarith

theorem dist_le_lem_291 {ξ : X} {P N : ℕ → X} (aux_sym_2786 : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, aux_sym_6129 ξ (N i) = 0 ∧ aux_sym_6129 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → aux_sym_6129 (N i') (N i) = 0 ∧ aux_sym_6129 (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, aux_sym_2804 (N i) ^ 2 = C) (n : ℕ) :
    aux_sym_2804 (aux_sym_2528 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (n + 1) ∧
      dist (aux_sym_2528 (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, aux_sym_6129 x (N i) = 0 ∧ aux_sym_6129 x (P i) = 0 → aux_sym_10020.aux_sym_5591 (N i) (P i) x := fun hx => by
    rw [aux_sym_10020.aux_sym_5591, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → aux_sym_6129 (aux_sym_5842 w m) (N i) = 0 ∧ aux_sym_6129 (aux_sym_5842 w m) (P i) = 0) ∧
      aux_sym_6129 ξ (aux_sym_5842 w m) = m * aux_sym_2804 ξ ^ 2 ∧ aux_sym_2804 (aux_sym_5842 w m) ^ 2 = m ^ 2 * aux_sym_2804 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [aux_sym_5842]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := aux_eq_zero_lem_984 (aux_sym_2786 m) (o m le_rfl) (hξ m)
      have e : aux_sym_5842 w (m + 1) = aux_sym_5842 w m ⊞₂ ξ ⊞₂ N m := by
        rw [aux_sym_5842, hw, aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_sym_2786 m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact aux_eq_zero_lem_984 (aux_sym_2786 i) (aux_eq_zero_lem_984 (aux_sym_2786 i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_sym_2786 m) (par q) (par (hξ m)), aux_eq_lem_5545, (hξ m).1, aux_eq_lem_15214,
        aux_eq_lem_15214, q.1, hC, aux_sym_876 _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : aux_sym_2804 (aux_sym_2528 w n) ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (aux_sym_6881 _)) (aux_le_lem_1222 w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (dist_finset_le_lem_4 w n).1 ξ
  have aux_sym_805 : ∀ i, aux_sym_6129 (w i) ξ = aux_sym_2804 ξ ^ 2 := fun i => by
    show aux_sym_6129 (ξ ⊞₂ N i) ξ = _
    rw [aux_sym_876, aux_sym_7494, aux_eq_lem_5545, (hξ i).1, zero_add]
  simp only [aux_sym_805, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [dist_lem]; linarith⟩

theorem aux_eq_lem_10742 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : aux_sym_2528 u N = aux_sym_2528 v N := by
  have := (dist_finset_le_lem_4 u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K}

theorem aux_lem_2137 {a a' x : M.F} (h : aux_sym_6440.aux_sym_9799 a a') (hx : aux_sym_6440.AuxNs5301 a a' x) :
    aux_sym_10020.aux_sym_5591 a a' x :=
  h.aux_iff_lem_232.1 hx

theorem aux_lem_10851 {a a' : M.F} (h : aux_sym_6440.aux_sym_9799 a a') : aux_sym_6440.aux_sym_9799 a' a :=
  h.symm

theorem aux_lem_18574 {a a' : M.F} (h : aux_sym_6440.aux_sym_9799 a a') : AuxNs5943 {x | aux_sym_6440.AuxNs5301 a a' x} :=
  ⟨by simpa using h.aux_sym_5039 h.aux_sym_5519 0, fun c x hx => h.aux_sym_5039 hx c,
    fun x hx y hy => h.aux_lem_29127 hx hy⟩

theorem aux_lem_9468 (Ξ x : M.F) : aux_sym_7087 Ξ x x :=
  aux_sym_10229 (t := 0) rfl

theorem aux_lem_26128 {Ξ x y : M.F} (h : aux_sym_7087 Ξ x y) : aux_sym_7087 Ξ y x :=
  (aux_eq_lem_4090 Ξ y x).trans h

theorem aux_lem_17280 {Ξ x y z : M.F} (h : aux_sym_7087 Ξ x y) (h' : aux_sym_7087 Ξ y z) : aux_sym_7087 Ξ x z := by
  have := aux_le_lem_4739 Ξ x y z
  rw [show distNnrealIInfDef Ξ x y = 0 from h, show distNnrealIInfDef Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (aux_le_lem_8617 Ξ x z)

theorem aux_lem_9340 {Ξ x y : M.F} (h : aux_sym_7087 Ξ x y) (c : ℝ≥0) : aux_sym_7087 Ξ (c • x) (c • y) := by
  show distNnrealIInfDef Ξ (c • x) (c • y) = 0
  rw [eq_of_nnreal_lem_303, show distNnrealIInfDef Ξ x y = 0 from h, mul_zero]

theorem le_of_dist_nnreal_lem {Ξ x y : M.F} {h_step_14826 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_step_14826) (y' ⊞₂ t • h_step_14826)) :
    distNnrealIInfDef Ξ x y ≤ distNnrealIInfDef h_step_14826 x' y' := by
  unfold distNnrealIInfDef
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem iff_of_finset_lem_6 {I : Finset aux_sym_247} {y : W.M.F} : (aux_sym_788.aux_decl_51 I).aux_sym_7508 y ↔ AuxNs6681 I y := by
  simp [aux_sym_788.aux_sym_7508, aux_sym_788.aux_decl_51]

theorem iff_of_finset_lem_50 {I : Finset aux_sym_247} {y : W.M.F} : (aux_sym_788.aux_decl_51 I).aux_sym_10349 W y ↔ AuxNs1285 W I y := by
  simp [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51]

theorem eq_of_finset_lem_426 (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).aux_sym_191 W = finsetDef_215 W I := by
  simp [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51]

theorem of_finset_lem_311 (g : auxDef_4947) {I J : Finset aux_sym_247} (h : Disjoint I J) :
    (aux_sym_788.mk g (I ∪ J)).AuxStruct11 ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux_eq_lem_11363 {X : Type} [MulAction auxDef_4947 X] {B : aux_sym_788} {y : X} (hy : B.aux_sym_7508 y) {γ : auxDef_4947}
    (h₁ : ∀ ω, B.aux_sym_353 (γ.1 ω) ω) (h₂ : ∀ a b, B.aux_sym_5928 a b → B.aux_sym_5928 (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, aux_sym_5952⟩ := (B.g⁻¹ * γ * B.g).2
  have aux_sym_9758 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (aux_sym_5952.1 ω) ⟨n.1, fun aux_sym_5952 => n.2 (Finset.mem_sdiff.2 ⟨aux_sym_5952, hn⟩)⟩
    · obtain ⟨h_step_15334, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : aux_sym_1797 := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
      have e₂ := congrFun (aux_sym_5952.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, h_step_15334⟩
      exact e₁.trans e₂
  have := hy _ _ aux_sym_9758 Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]

theorem aux_lem_2025 {B : aux_sym_788} {y : W.M.F} (h : B.aux_sym_7508 y) : aux_sym_10020.aux_sym_5591 (B.top W) (B.aux_sym_191 W) y :=
  (aux_sym_788.aux_sym_2786 B).aux_iff_lem_232.1 (aux_sym_788.aux_lem_21342 h)

omit [W.IsDense] in
theorem aux_eq_zero_lem_9 (B : aux_sym_788) : B.aux_sym_191 W ⊞₂ B.top W = 0 :=
  (aux_sym_7494 _ _).trans (aux_sym_788.aux_sym_2786 B)

omit [W.IsDense] in
private theorem nnreal_lem_27 (x : W.M.F) : AuxNs5943 (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, aux_sym_10020.nnreal_eq_zero_lem_2 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (aux_sym_2792 a b x).symm⟩

theorem aux_eq_lem_7479 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x)
    (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hu : aux_sym_34 Z' u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  obtain ⟨B, hB, hB'⟩ := h.aux_lem_17258
  have := (dist_eq_lem_35 (nnreal_lem_27 x) (aux_sym_788.aux_lem_32861 B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [aux_sym_1725, aux_sym_9868 hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.aux_sym_90 hB') (hu.aux_sym_90 hB')).2.1
  simpa using this

theorem eq_of_finset_lem_269 {I J : Finset aux_sym_247} (hd : Disjoint J I) {Ξ h_step_45176 x y : W.M.F} (hN : AuxNs3846 h_step_45176)
    (h₂ : AuxNs6681 J h_step_45176) (h_step_53136 : AuxNs6681 I Ξ) (hx : AuxNs6681 I x) (hy : AuxNs6681 I y) :
    distNnrealIInfDef (Ξ ⊞₂ h_step_45176) x y = distNnrealIInfDef Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : AuxNs6681 I z) (hw : AuxNs6681 I w) =>
    dist_eq_lem_138 (B := aux_sym_788.aux_decl_51 J) (hN.smul t) (iff_of_finset_lem_6.2 ((of_finset_lem_31 J).1.smul t _ h₂))
      (iff_of_finset_lem_50.2 (hz.aux_sym_90 hd)) (iff_of_finset_lem_50.2 (hw.aux_sym_90 hd))
  have hI : ∀ (t : ℝ≥0) {z}, AuxNs6681 I z → AuxNs6681 I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (of_finset_lem_31 I).1.box _ hz _ ((of_finset_lem_31 I).1.smul t _ h_step_53136)
  have key : ∀ (t : ℝ≥0) z, AuxNs6681 I z → z ⊞₂ t • (Ξ ⊞₂ h_step_45176) = t • h_step_45176 ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [aux_sym_7451, aux_sym_7494 z, aux_sym_7494 (t • Ξ), ← (c t ((of_finset_lem_31 I).1.smul t _ h_step_53136) hz).2,
        aux_sym_7494 z]
  unfold distNnrealIInfDef
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end aux_sym_4249.aux_sym_1256.AuxNs2796
