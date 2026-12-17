import Proofs.Topology.ZmodPrimeEventually2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286)

namespace EventuallyFilterNs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_lem_17258 {l : ι} (hl : 0 < dep l) : ∃ β : aux_sym_788 dep, aux_sym_788.aux_sym_73 β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem nnreal_ne_zero_lem (β : aux_sym_788 dep) : (Pi.single β 1 : aux_sym_788 dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem ne_zero_of_nnreal_lem_2 (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : aux_sym_788 dep => ω (aux_sym_788.aux_sym_73 β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := aux_lem_17258 (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem finset_ne_lem_7 [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (aux_sym_788 dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := aux_lem_17258 (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (aux_sym_788 dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem aux_lem_14784 {R : AuxNs6363} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : AuxNs331 R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → auxDef_283) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.aux_decl_53 (fun _ => (0 : ℝ)) = 0 := by
    simp only [AuxNs6363.aux_decl_53, AuxNs6363.aux_decl_25, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : AuxStruct286) {R : AuxNs6363} {τ : ι → ℝ≥0}

theorem aux_lem_33341 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : AuxNs331 R τ 0) :
    (AuxStruct286.M dep s (V := ι → auxDef_283)).AuxNs366 fun a => AuxNs331 R τ a.y ∧ a.AuxNs11 := by
  have aux_sym_8036 := finset_ne_lem_7 (dep := dep) hd
  unfold AuxStruct286.M
  split
  · rename_i h
    exact absurd h aux_sym_8036
  · rename_i β l h
    refine (aux_sym_7815.iff_of_list_lem_6 _ _ _).2 ⟨⟨⟨h0, Or.inl (nnreal_ne_zero_lem _)⟩, h0, Or.inr (nnreal_ne_zero_lem _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (nnreal_ne_zero_lem β')⟩, h0, Or.inr (nnreal_ne_zero_lem β')⟩

theorem aux_lem_16061 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : AuxNs331 R τ 0) :
    (AuxStruct286.AuxStruct4 dep s (V := ι → auxDef_283)).AuxNs366 fun a => AuxNs331 R τ a.y ∧ a.AuxNs11 := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨aux_lem_33341 s hd h0, (aux_sym_7815.aux_lem_4021 _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact ne_zero_of_nnreal_lem_2 (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (nnreal_ne_zero_lem β)⟩

theorem aux_lem_29328 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : AuxNs331 R τ 0) {V : Type} {Y : V → ι → auxDef_283}
    (hY : ∀ v, AuxNs331 R τ (Y v)) {k : ℕ} {a : AuxNs4792 ι V} (ha : a.AuxNs149 k) :
    (AuxStruct286.S dep s (auxDef_14061 Y a)).AuxNs366 fun a => AuxNs331 R τ a.y ∧ a.AuxNs11 := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨aux_lem_33341 s hd h0, hY z, Or.inl ?_⟩, aux_lem_16061 s hd h0⟩
    exact ne_zero_of_nnreal_lem_2 (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨aux_lem_33341 s hd h0, h0, Or.inr ?_⟩, aux_lem_16061 s hd h0⟩
    exact ne_zero_of_nnreal_lem_2 (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : AuxStruct286) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem aux_eq_lem_4099 : (AuxStruct286.M dep s (V := V)).map (AuxNs470.map f) = AuxStruct286.M dep s := by
  unfold AuxStruct286.M
  generalize (Finset.univ : Finset (aux_sym_788 dep)).toList = L
  cases L with
  | nil => simp only [aux_sym_7815.map, aux_sym_7815.aux_eq_lem_15492, AuxNs470.map, hf]
  | cons β l =>
    simp only [aux_sym_7815.map, aux_sym_7815.eq_of_list_lem_111, List.map_map, Function.comp_def, aux_sym_7815.aux_eq_lem_3629, aux_sym_7815.aux_eq_lem_15492, AuxNs470.map,
      AuxStruct286.aux_sym_1920, AuxStruct286.aux_sym_10069, hf]
    rfl

theorem aux_eq_lem_12091 : (AuxStruct286.AuxStruct4 dep s (V := V)).map (AuxNs470.map f) = AuxStruct286.AuxStruct4 dep s := by
  have hM := aux_eq_lem_4099 (dep := dep) s f hf
  simp only [aux_sym_7815.map] at hM
  simp only [AuxStruct286.AuxStruct4, aux_sym_7815.map, aux_sym_7815.aux_eq_lem_3629, hM]
  simp only [aux_sym_7815.eq_of_list_lem_60, List.map_map, Function.comp_def, aux_sym_7815.aux_eq_lem_15492, AuxNs470.map, AuxStruct286.aux_sym_10069, AuxStruct286.aux_sym_23, hf]

theorem aux_eq_lem_1581 (b : AuxNs4792 ι V) : (AuxStruct286.S dep s b).map (AuxNs470.map f) = AuxStruct286.S dep s (auxDef_14061 f b) := by
  have hM := aux_eq_lem_4099 (dep := dep) s f hf
  have hO := aux_eq_lem_12091 (dep := dep) s f hf
  simp only [aux_sym_7815.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [AuxStruct286.S, auxDef_14061, aux_sym_7815.map, aux_sym_7815.aux_eq_lem_12328, aux_sym_7815.aux_eq_lem_3629, hM, hO]
    rfl
  | c ω γ =>
    simp only [AuxStruct286.S, auxDef_14061, aux_sym_7815.map, aux_sym_7815.aux_eq_lem_12328, aux_sym_7815.aux_eq_lem_3629, hM, hO]
    simp only [aux_sym_7815.aux_eq_lem_15492, AuxNs470.map, AuxStruct286.aux_sym_23, hf]

end Map

theorem aux_lem_271 (s : AuxStruct286) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : aux_sym_7815 (AuxNs4792 ι U)) :
    (x.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 Y a)).map (AuxNs470.map f) =
      x.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 (fun v => f (Y v)) a) := by
  rw [aux_sym_7815.map, aux_sym_7815.aux_eq_lem_7270]
  refine congrArg (aux_sym_7815.aux_decl_5 · x) (funext fun a => ?_)
  have e : auxDef_14061 (fun v => f (Y v)) a = auxDef_14061 f (auxDef_14061 Y a) := by cases a <;> rfl
  rw [e, ← aux_eq_lem_1581 s f hf]
  rfl

theorem aux_lem_1295 (i m : ℕ) : auxDef_11271 i m (0 : ι → auxDef_283) = 0 := by
  funext l
  simp [auxDef_11271]

theorem eventually_eval_le_of_nnreal_lem {X : aux_sym_2678} {R : AuxNs6363} {τ : ι → ℝ≥0} (W : AuxNs4822 dep X R τ) (s : AuxStruct286) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : AuxNs331 R τ 0) {V : Type} {Y : V → ι → auxDef_283} (hY : ∀ v, AuxNs331 R τ (Y v)) {k : ℕ}
    {q : aux_sym_7815 (AuxNs4792 ι V) × aux_sym_7815 (AuxNs4792 ι V)} (hq : q.1.AuxNs366 (AuxNs4792.AuxNs149 k) ∧ q.2.AuxNs366 (AuxNs4792.AuxNs149 k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.filterComapDef, |AuxStruct315.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      AuxStruct315.rel (aux_sym_7206 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (aux_sym_7206 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have h_step_23599 := W.red (q.1.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 Y a)) (q.2.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 Y a))
    (hq.1.aux_decl_5 fun _ ha => aux_lem_29328 s hd h0 hY ha) (hq.2.aux_decl_5 fun _ ha => aux_lem_29328 s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 h_step_23599 δ hδ] with p hp
  rw [aux_lem_271 s _ (aux_lem_1295 _ _), aux_lem_271 s _ (aux_lem_1295 _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end EventuallyFilterNs

open EventuallyFilterNs in
theorem aux_lem_25800 (X : aux_sym_2678) : auxDef_1698 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η aux_sym_8036 h_step_32633 hτ hY h_step_12458 hη
  have hd : ∀ l, 0 < dep l := fun l => (h_step_32633 l).1
  have h0 : AuxNs331 R τ 0 := aux_lem_14784 hτ
  obtain ⟨s, v₀, σ₀, hv₀, h_step_38064⟩ := hD dep R.n k 𝒲 (η / 2) aux_sym_8036 h_step_32633 h_step_12458 (half_pos hη)
  refine ⟨s, ?_⟩
  have h_step_23599 := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    eventually_eval_le_of_nnreal_lem W s hd h0 hY (h_step_12458 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [h_step_23599, W.ex, W.aux_sym_7269.eventually_ge_atTop σ₀, W.small 1] with p hp hex h_step_34892 h_step_41736
  obtain ⟨hℓ, h_step_18966⟩ := h_step_38064 p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 h_step_34892
    (by simpa using h_step_41736)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (h_step_18966 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
