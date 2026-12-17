module
public import Proofs.Topology.CoprimeFilterLog
public import Proofs.Measure.MeasurePrimeTendstoLe4

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

variable {X : aux_sym_2678} {D : zmodPrimeDef_10} {R : AuxNs6363} {τ : Fin 7 → ℝ≥0}

private theorem aux_eq_lem_3667 {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : aux_sym_788 n, β.aux_sym_73 = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem ne_zero_of_nnreal_lem {n : ℕ} {t : aux_sym_788 n → ℝ≥0} (β : aux_sym_788 n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem aux_lem_33341 (s : AuxStruct286) (h0 : aux_sym_7570 R τ 0) :
    (s.M (V := aux_sym_3628 auxDef_283) R.n).AuxNs366 fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11 := by
  simp only [AuxStruct286.M, aux_sym_7815.iff_of_list_lem_6, aux_sym_7815.aux_iff_lem_1905, List.mem_map]
  refine ⟨⟨h0, Or.inl (ne_zero_of_nnreal_lem none (by simp [AuxStruct286.aux_sym_10069]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (ne_zero_of_nnreal_lem β (by simp [AuxStruct286.aux_sym_10069]))⟩, h0, Or.inr (ne_zero_of_nnreal_lem β (by simp))⟩

private theorem aux_lem_16061 (s : AuxStruct286) (h0 : aux_sym_7570 R τ 0) :
    (s.AuxStruct4 (V := aux_sym_3628 auxDef_283) R.n).AuxNs366 fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11 := by
  refine ⟨aux_lem_33341 s h0, ?_⟩
  simp only [aux_sym_7815.aux_lem_4021, aux_sym_7815.aux_iff_lem_1905, List.mem_map]
  refine ⟨⟨h0, Or.inr (ne_zero_of_nnreal_lem none (by simp [AuxStruct286.aux_sym_23]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (ne_zero_of_nnreal_lem β (by simp [AuxStruct286.aux_sym_10069]))⟩

theorem AuxStruct286.aux_lem_29328 (s : AuxStruct286) (h0 : aux_sym_7570 R τ 0) (hn : 0 < R.n) {x : AuxNs4792 (aux_sym_3628 auxDef_283)} (hx : x.AuxNs149 ∧ x.aux_sym_7570 R τ) :
    (s.S R.n x).AuxNs366 fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11 := by
  obtain ⟨h_step_6258, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := h_step_6258.1
    obtain ⟨β, hβ⟩ := aux_eq_lem_3667 hn l
    refine ⟨⟨aux_lem_33341 s h0, hadm, Or.inl (ne_zero_of_nnreal_lem β ?_)⟩, aux_lem_16061 s h0⟩
    simp [AuxStruct286.aux_sym_3679, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := h_step_6258.2.1
    obtain ⟨β, hβ⟩ := aux_eq_lem_3667 hn l
    refine ⟨⟨aux_lem_33341 s h0, h0, Or.inr (ne_zero_of_nnreal_lem β ?_)⟩, aux_lem_16061 s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [AuxStruct286.aux_sym_23, hβ] using this

private theorem aux_eq_lem_4099 (s : AuxStruct286) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (AuxNs470.map f) = s.M n := by
  simp [AuxStruct286.M, aux_sym_7815.map, aux_sym_7815.eq_of_list_lem_111, aux_sym_7815.aux_eq_lem_3629, aux_sym_7815.aux_eq_lem_15492, List.map_map, Function.comp_def,
    AuxNs470.map, AuxStruct286.aux_sym_10069, hf]

private theorem aux_eq_lem_12091 (s : AuxStruct286) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.AuxStruct4 (V := V) n).map (AuxNs470.map f) = s.AuxStruct4 n := by
  rw [AuxStruct286.AuxStruct4, AuxStruct286.AuxStruct4, aux_sym_7815.map, aux_sym_7815.aux_eq_lem_3629, ← aux_sym_7815.map, aux_eq_lem_4099 s n f hf]
  simp [aux_sym_7815.eq_of_list_lem_60, aux_sym_7815.aux_eq_lem_15492, List.map_map, Function.comp_def, AuxNs470.map, AuxStruct286.aux_sym_10069,
    AuxStruct286.aux_sym_23, hf]

private theorem aux_eq_lem_1581 (s : AuxStruct286) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : AuxNs4792 V) : (s.S n a).map (AuxNs470.map f) = s.S n (a.map f) := by
  have hM := aux_eq_lem_4099 s n f hf
  have hO := aux_eq_lem_12091 s n f hf
  simp only [aux_sym_7815.map] at hM hO
  cases a <;>
    simp only [AuxStruct286.S, AuxNs4792.map, aux_sym_7815.map, aux_sym_7815.aux_eq_lem_12328, aux_sym_7815.aux_eq_lem_3629, aux_sym_7815.aux_eq_lem_15492, hM, hO] <;>
    simp [AuxNs470.map, AuxStruct286.aux_sym_3679, AuxStruct286.aux_sym_23, hf]

theorem AuxStruct286.aux_eq_lem_12850 (s : AuxStruct286) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : aux_sym_7815 (AuxNs4792 V)) : (x.aux_decl_5 (s.S n)).map (AuxNs470.map f) = (x.map (AuxNs4792.map f)).aux_decl_5 (s.S n) := by
  rw [aux_sym_7815.map, aux_sym_7815.map, aux_sym_7815.aux_eq_lem_7270, aux_sym_7815.aux_eq_lem_7270]
  congr 1
  funext a
  rw [aux_sym_7815.aux_eq_lem_15492, ← aux_sym_7815.map, aux_eq_lem_1581 s n f hf]

private theorem aux_lem_1295 (i m : ℕ) : aux_sym_81 i m 0 = 0 := by
  funext l
  simp [aux_sym_81]

private theorem aux_lem_31677 (W : aux_sym_4504 X R τ) (s : AuxStruct286) (hn : 0 < R.n) (h0 : aux_sym_7570 R τ 0) {q : auxDef_1038 (aux_sym_3628 auxDef_283)}
    (hq : (q.1.AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R τ) ∧ q.2.AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.filterComapDef, |AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) -
      AuxStruct315.rel (((q.1.map (AuxNs4792.map (aux_sym_81 p.1 _))).aux_decl_5 (s.S R.n)).eval (aux_sym_7011 (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (AuxNs4792.map (aux_sym_81 p.1 _))).aux_decl_5 (s.S R.n)).eval (aux_sym_7011 (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have aux_sym_3246 : ∀ x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283)), x.AuxNs366 (fun x => x.AuxNs149 ∧ x.aux_sym_7570 R τ) →
      (x.aux_decl_5 (s.S R.n)).AuxNs366 fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11 :=
    fun x hx => aux_sym_7815.AuxNs366.aux_decl_5 (fun _ ha => s.aux_lem_29328 h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (aux_sym_3246 _ hq.1) (aux_sym_3246 _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, AuxStruct286.aux_eq_lem_12850 s R.n _ (aux_lem_1295 p.1 _), AuxStruct286.aux_eq_lem_12850 s R.n _ (aux_lem_1295 p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem aux_sym_4504.approx (W : aux_sym_4504 X R τ) (hD : zmodPrimeListDef_2 X D) (hn : 0 < R.n) (h0 : aux_sym_7570 R τ 0) (𝒲 : List (auxDef_1038 (aux_sym_3628 auxDef_283)))
    (h_step_12458 : ∀ q ∈ 𝒲, (q.1.AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R τ) ∧ q.2.AuxNs366 fun x => x.AuxNs149 ∧ x.aux_sym_7570 R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : AuxStruct286, ∀ᶠ p in R.filterComapDef, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (AuxNs4792.map (aux_sym_81 p.1 _))) (q.2.map (AuxNs4792.map (aux_sym_81 p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(h_step_12458 q hq).1.mono fun _ h => h.1, (h_step_12458 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have h_step_42453 := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => aux_lem_31677 W s hn h0 (h_step_12458 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.aux_sym_7269.eventually_ge_atTop σ₀, W.small 1, h_step_42453] with p hex h_step_34892 h_step_41736 hp
  obtain ⟨aux_sym_6589, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (aux_sym_81 p.1 _) hex.1 hex.2 h_step_34892 (by simpa using h_step_41736)
  exact ⟨_, hv₀.trans_le aux_sym_6589, fun q hq' => key aux_sym_6589 (hp q hq') (hq q hq')⟩

end aux_sym_4249.AuxNs4096
