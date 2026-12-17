module

public import Proofs.Measure.MeasureIntegralMatrixEq8

import Proofs.Topology.FilterContinuousDistEqZero2
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Finset.NnrealFinsetCard19

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_22646)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4366
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_4366 (aux_eq_lem_10659)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4366
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_2528 aux_eq_lem_11186 aux_sym_8059 distNnrealIInfDef dist_le_lem_277 aux_le_lem_8617)
export _root_.aux_sym_4249.aux_sym_1256 (aux_le_lem_4739 nnreal_eq_lem_69 aux_le_lem_8444)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

section Cone

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type}

theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := aux_sym_4249.aux_sym_1256.aux_sym_8059 u

theorem aux_eq_lem_11186 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v :=
  aux_sym_4249.aux_sym_1256.aux_eq_lem_11186 h

theorem aux_lem_28937 {𝒦 : Set X} (h : AuxNs938 𝒦) : AuxNs5943 𝒦 := h.aux_lem_24856

theorem aux_eq_lem_10110 {𝒦 : Set X} (h : AuxNs938 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.aux_eq_lem_10110 ha hb hc hd

theorem aux_sym_8544 {𝒦 : Set X} (h : AuxNs938 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) : aux_sym_4518 s u ⊞₂ aux_sym_4518 s v = aux_sym_4518 s fun i => u i ⊞₂ v i :=
  (h.aux_sym_8544 hu aux_sym_6589).symm

theorem aux_eq_lem_10742 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : aux_sym_2528 u N = aux_sym_2528 v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (aux_sym_2528 x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (aux_sym_2528 x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    AuxNs355.dist_sum_le_lem_30 _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (aux_sym_2528 v N); have := s v (aux_sym_2528 u N); rw [e, e] at *
  have := dist_comm (aux_sym_2528 u N) (aux_sym_2528 v N); have := @dist_nonneg _ _ (aux_sym_2528 u N) (aux_sym_2528 v N)
  exact dist_le_zero.1 (by nlinarith)

theorem aux_eq_lem_10541 {x y : X} (h : aux_sym_2804 x ≤ aux_sym_2804 y) (h' : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y :=
  AuxNs3948.aux_eq_lem_10541 (by nlinarith [pow_le_pow_left₀ (aux_sym_6881 x) h 2])

end Cone

section aux_sym_6440

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_14272 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    aux_sym_4518 {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold aux_sym_4518; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, aux_sym_4274]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact aux_sym_7494 _ _

theorem finset_eq_lem_94 (u : Fin 2 → M.F) : aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact aux_eq_lem_14272 (by decide) u

theorem eq_of_nnreal_lem_460 (x y : M.F) (c : ℝ≥0) : aux_sym_6129 x (c • x ⊞₂ y) = c * aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  rw [(nnreal_eq_lem_69 x y).add (c • x) ⟨c, 0, by simp [aux_sym_4274]⟩ y ⟨0, 1, by simp [aux_sym_7494, aux_sym_4274]⟩
    x ⟨1, 0, by simp [aux_sym_4274]⟩, eq_of_nnreal_lem_359, aux_sym_2604]

theorem le_of_tendsto_nhds_lem_9 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (aux_sym_2528 x) atTop (𝓝 x₀))
    (hy : Tendsto (aux_sym_2528 y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ h_step_54160 h_step_45176, aux_sym_6440.aux_sym_9799 h_step_54160 h_step_45176 ∧ (∀ i ≤ N, aux_sym_6440.AuxNs5301 h_step_54160 h_step_45176 (y i) ∧ aux_sym_7087 h_step_54160 (x i) (y i)) ∧
      distNnrealIInfDef Ξ x₀ y₀ ≤ distNnrealIInfDef h_step_54160 x₀ y₀) : aux_sym_2804 x₀ ^ 2 + distNnrealIInfDef Ξ x₀ y₀ ^ 2 ≤ aux_sym_2804 y₀ ^ 2 := by
  have key : ∀ N, aux_sym_2804 (aux_sym_2528 x N) ^ 2 +
      max (distNnrealIInfDef Ξ x₀ y₀ - dist x₀ (aux_sym_2528 x N) - dist (aux_sym_2528 y N) y₀) 0 ^ 2 ≤ aux_sym_2804 (aux_sym_2528 y N) ^ 2 :=
      fun N => by
    obtain ⟨h_step_54160, h_step_45176, ho, hk, hle⟩ := h N
    have b := aux_le_lem_8444 ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, aux_sym_2528 (fun i => z (min i N)) N = aux_sym_2528 z N := fun z =>
      aux_eq_lem_10742 fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (distNnrealIInfDef Ξ x₀ y₀ - dist x₀ (aux_sym_2528 x N) - dist (aux_sym_2528 y N) y₀) 0 ≤
        distNnrealIInfDef h_step_54160 (aux_sym_2528 x N) (aux_sym_2528 y N) := max_le (by
          linarith [aux_le_lem_4739 h_step_54160 x₀ (aux_sym_2528 x N) y₀, aux_le_lem_4739 h_step_54160 (aux_sym_2528 x N) (aux_sym_2528 y N) y₀,
            dist_le_lem_277 h_step_54160 x₀ (aux_sym_2528 x N), dist_le_lem_277 h_step_54160 (aux_sym_2528 y N) y₀]) (aux_le_lem_8617 _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (aux_le_lem_8617 Ξ x₀ y₀)] at this

end aux_sym_6440

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem aux_lem_28708 {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') : ∃ g : auxDef_4947, aux_decl_574 g E = E' :=
  conj' h.1 h'.1 (aux_sym_1069.aux_lem_22646 h h')

theorem aux_lem_17925 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (e : Γ ≃ Δ) : AuxNs2909 (e ∘ E) :=
  aux_sym_1069.aux_lem_17925 h e

theorem aux_lem_29603 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : Indep E E' :=
  (aux_sym_3104.1 h).2.2

theorem aux_sym_9113 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E := (aux_sym_3104.1 h).1

theorem aux_sym_10511 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E' :=
  (aux_sym_3104.1 h).2.1

theorem aux_lem_5798 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 E' E) :=
  aux_sym_1069.aux_lem_17925 h (Equiv.prodComm Γ Δ)

theorem aux_lem_3356 [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 E fun ω => E ω + E' ω) :=
  aux_sym_1069.aux_lem_17925 h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem aux_lem_10428 [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 E' fun ω => E ω + E' ω) :=
  aux_sym_1069.aux_lem_17925 h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem aux_lem_14674 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → Γ}
    (h : AuxNs2909 fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (aux_sym_3104.1 (aux_sym_1069.aux_lem_17925 h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : AuxStruct53 K}

theorem aux_eq_lem_10457 (g : auxDef_4947) (Ξ x y : W.M.F) : distNnrealIInfDef (g • Ξ) (g • x) (g • y) = distNnrealIInfDef Ξ x y := by
  simp only [distNnrealIInfDef, AuxStruct53.aux_eq_lem_22]
  congr 1; funext t
  rw [← W.eq_of_nnreal_lem_290, ← W.aux_eq_lem_10995, ← W.aux_eq_lem_10995, (W.aux_lem_11934 g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem aux_eq_lem_5489 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x)
    (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hu : aux_sym_34 Z' u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u :=
  aux_sym_4366.aux_eq_lem_10659 h hN hx hy hu

theorem aux_eq_lem_16358 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z' Z) {Ξ h_step_14826 x y : W.M.F} (hN : AuxNs3846 h_step_14826)
    (h_step_13106 : aux_sym_34 Z' h_step_14826) (h_step_53136 : aux_sym_34 Z Ξ) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) :
    distNnrealIInfDef (Ξ ⊞₂ h_step_14826) x y = distNnrealIInfDef Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (aux_lem_5172 (X := W.M.F) Z).1
  have ht : aux_sym_34 Z (t • Ξ) := c.smul t Ξ h_step_53136
  have ht' : aux_sym_34 Z' (t • h_step_14826) := (aux_lem_5172 (X := W.M.F) Z').1.smul t h_step_14826 h_step_13106
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, aux_sym_34 Z z → z ⊞₂ t • (Ξ ⊞₂ h_step_14826) = t • h_step_14826 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [aux_sym_7451, aux_sym_7494 z, aux_sym_7494 (t • Ξ) (t • h_step_14826), ← (dist_eq_lem_62 h hN' ht' ht hz).2,
      aux_sym_7494 (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (dist_eq_lem_62 h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
