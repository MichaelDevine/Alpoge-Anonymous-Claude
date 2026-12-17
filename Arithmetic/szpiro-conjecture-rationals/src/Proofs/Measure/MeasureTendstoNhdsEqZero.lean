module

public import Proofs.Measure.MeasureIntegralMatrixEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1266
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type}

theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by simp [aux_sym_4518]
theorem aux_eq_lem_11186 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem aux_lem_28937 {𝒦 : Set X} (h : AuxNs938 𝒦) : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem aux_eq_lem_10110 {𝒦 : Set X} (h : AuxNs938 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.aux_lem_58 ha hb (h.box _ hc _ hd), h.aux_lem_58 ha hc (h.box _ hb _ hd), ← h.aux_lem_58 hb hc hd, ← h.aux_lem_58 hc hb hd,
    aux_sym_7494 b c]
theorem aux_sym_8544 {𝒦 : Set X} (h : AuxNs938 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) : aux_sym_4518 s u ⊞₂ aux_sym_4518 s v = aux_sym_4518 s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_8059]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => aux_sym_6589 i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 h ha hu, eq_of_finset_lem_289 h ha aux_sym_6589, eq_of_finset_lem_289 h ha fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi),
      ← ih hu' hv']
    exact aux_eq_lem_10110 h (hu a (Finset.mem_insert_self a s)) ((aux_lem_28937 h).aux_sym_4518 hu')
      (aux_sym_6589 a (Finset.mem_insert_self a s)) ((aux_lem_28937 h).aux_sym_4518 hv')
theorem aux_eq_lem_10742 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : aux_sym_2528 u N = aux_sym_2528 v N := by
  refine dist_le_zero.1 (((dist_finset_le_lem_4 u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem aux_eq_lem_10541 {x y : X} (h : aux_sym_2804 x ≤ aux_sym_2804 y) (h' : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y := by
  simpa using aux_eq_lem_16131 (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section aux_sym_6440
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
theorem aux_eq_lem_14272 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    aux_sym_4518 {a, b} u = u a ⊞₂ u b := by
  have flat := nnreal_eq_lem_69 (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [eq_of_finset_lem_289 flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [aux_sym_4518]
theorem finset_eq_lem_94 (u : Fin 2 → M.F) : aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 :=
  aux_eq_lem_14272 (a := 0) (b := 1) (by decide) u
theorem eq_of_nnreal_lem_460 (x y : M.F) (c : ℝ≥0) : aux_sym_6129 x (c • x ⊞₂ y) = c * aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  rw [(nnreal_eq_lem_69 x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, eq_of_nnreal_lem_359, aux_sym_2604]

theorem le_of_tendsto_nhds_lem_9 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (aux_sym_2528 x) atTop (𝓝 x₀))
    (hy : Tendsto (aux_sym_2528 y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ h_step_54160 h_step_45176, aux_sym_6440.aux_sym_9799 h_step_54160 h_step_45176 ∧ (∀ i ≤ N, aux_sym_6440.AuxNs5301 h_step_54160 h_step_45176 (y i) ∧ aux_sym_7087 h_step_54160 (x i) (y i)) ∧
      distNnrealIInfDef Ξ x₀ y₀ ≤ distNnrealIInfDef h_step_54160 x₀ y₀) : aux_sym_2804 x₀ ^ 2 + distNnrealIInfDef Ξ x₀ y₀ ^ 2 ≤ aux_sym_2804 y₀ ^ 2 := by
  have aux_sym_5888 : Continuous (aux_sym_2804 : M.F → ℝ) := by unfold aux_sym_2804; fun_prop
  have step : ∀ N, aux_sym_2804 (aux_sym_2528 x N) ^ 2 + (max (distNnrealIInfDef Ξ x₀ y₀ - dist x₀ (aux_sym_2528 x N) - dist (aux_sym_2528 y N) y₀) 0) ^ 2 ≤
      aux_sym_2804 (aux_sym_2528 y N) ^ 2 := fun N => by
    obtain ⟨h_step_54160, h_step_45176, aux_sym_2786, aux_sym_3679, le⟩ := h N
    have d3 := aux_le_lem_8444 aux_sym_2786 (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (aux_sym_3679 _ (min_le_right i N)).1) (fun i => (aux_sym_3679 _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, aux_sym_2528 (fun i => z (min i N)) N = aux_sym_2528 z N := fun z =>
      aux_eq_lem_10742 fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := aux_le_lem_4739 h_step_54160 x₀ (aux_sym_2528 x N) y₀
    have t₂ := aux_le_lem_4739 h_step_54160 (aux_sym_2528 x N) (aux_sym_2528 y N) y₀
    have l₁ := dist_le_lem_277 h_step_54160 x₀ (aux_sym_2528 x N)
    have l₂ := dist_le_lem_277 h_step_54160 (aux_sym_2528 y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact aux_le_lem_8617 _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((aux_sym_5888.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((aux_sym_5888.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (aux_le_lem_8617 _ _ _)] at lim
end aux_sym_6440

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem aux_lem_28708 {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') : ∃ g : auxDef_4947, aux_decl_574 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem aux_lem_17925 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (e : Γ ≃ Δ) : AuxNs2909 (e ∘ E) := h.comp (aux_lem_18682 e)
theorem aux_lem_29603 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : Indep E E' := (aux_sym_3104.1 h).2.2
theorem aux_sym_9113 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E := (aux_sym_3104.1 h).1
theorem aux_sym_10511 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E' := (aux_sym_3104.1 h).2.1
theorem aux_lem_5798 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 E' E) :=
  aux_lem_17925 h (Equiv.prodComm _ _)
theorem aux_lem_3356 [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 E fun ω => E ω + E' ω) := aux_lem_17925 h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem aux_lem_10428 [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using aux_lem_3356 (aux_lem_5798 h)
theorem aux_lem_14674 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → Γ} (h : AuxNs2909 fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  aux_lem_29603 (aux_lem_17925 h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : AuxStruct53 K}
theorem aux_eq_lem_10457 (g : auxDef_4947) (Ξ x y : W.M.F) : distNnrealIInfDef (g • Ξ) (g • x) (g • y) = distNnrealIInfDef Ξ x y := by
  simp only [distNnrealIInfDef, ← smul_comm g, ← aux_sym_5795, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem aux_eq_lem_5489 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) (hu : aux_sym_34 Z' u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  simpa using (dist_eq_lem_155 h hN (x' := 0) (fun p _ => (aux_eq_zero_lem_1076 p).le) (by simpa using hN) hx
    (aux_lem_5172 Z).1.zero hy hu).2.1
theorem aux_eq_lem_16358 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z' Z) {Ξ h_step_14826 x y : W.M.F} (hN : AuxNs3846 h_step_14826) (h_step_13106 : aux_sym_34 Z' h_step_14826)
    (h_step_53136 : aux_sym_34 Z Ξ) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : distNnrealIInfDef (Ξ ⊞₂ h_step_14826) x y = distNnrealIInfDef Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (aux_lem_5172 (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (aux_lem_5172 (X := W.M.F) Z').1.smul t _ h_step_13106
  have assoc : ∀ z, aux_sym_34 Z z → z ⊞₂ t • (Ξ ⊞₂ h_step_14826) = t • h_step_14826 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [aux_sym_7451, aux_sym_7494 z (t • Ξ), (dist_eq_lem_62 h hN' fix' (cone.smul t _ h_step_53136) hz).2, aux_sym_7494 z,
      aux_sym_7494 (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (dist_eq_lem_62 h hN' fix' (cone.box _ hx _ (cone.smul t _ h_step_53136)) (cone.box _ hy _ (cone.smul t _ h_step_53136))).1
end Model

end aux_sym_4249.aux_sym_1256.AuxNs1266
