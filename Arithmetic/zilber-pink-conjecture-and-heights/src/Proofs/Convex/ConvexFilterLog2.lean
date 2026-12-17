module

public import Proofs.Convex.ConvexFilterFinsetNeZero
import Proofs.Topology.FilterLogFinsetNeZero4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs129
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : AuxStruct302 B Z W V X} {y : V → AuxNs119}
  (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y) {D : AuxNs6751 B} {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include h0 hy hD

theorem convex_lem_6 (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) (N n : ℕ) :
    auxDef_13636 F.toAuxStruct18 ((T.aux_sym_9569 N).aux_sym_6806 (T.aux_sym_9569 n)) y D.node D.pos
      ((N + n) * AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_31 b)) fun b => aux_sym_8658 (D.aux_sym_31 b) := by
  have hB : convexCompactDef (aux_decl_649 y) fun b => convexHull ℝ (D.aux_sym_31 b) := fun b =>
    ⟨(aux_lem_14832 hD b).convexHull, (aux_lem_882 D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, aux_sym_6589⟩ := aux_lem_249 F h0 hy hB
  have hN := AuxNs1410.aux_sym_9249 h0 N
  have hn := AuxNs1410.aux_sym_9249 h0 n
  have := aux_sym_7570.aux_lem_14160 F hy hψ (aux_ne_zero_lem_132 hN hn) (aux_sym_2401 y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, aux_sym_6589, ← add_mul, convex_eq_lem_2 (aux_lem_882 D _).isBounded] at this
  exact this

theorem convex_sum_le_lem (hγ : 0 < γ₀) {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K)
    (h_step_41128 : ∀ b, D.aux_sym_31 b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h_step_17674 : κ * ∑ b, aux_sym_8658 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (K' b)) →
      AuxNs3026 F T y K + θ ≤ AuxNs3026 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs3026 F T y K - κ * δ + κ * ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤
      AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_3301 t b) := by
  obtain ⟨hK', hsub⟩ := convex_subset_lem hK (aux_lem_11056 D t) (aux_nonempty_lem_61 hD hγ t) fun b =>
    (convex_subset_lem_2 hD ht b).trans (convexHull_min (h_step_41128 b) (hK b).2.2.1)
  have hd : ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤
      ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (convexHull ℝ (D.aux_sym_3301 t b))) :=
    sum_le_sum fun b _ => by
      rw [convex_eq_lem_2 (aux_lem_11056 D t b).isBounded]
      linarith [aux_le_lem_2406 (h_step_41128 b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (convexHull ℝ (D.aux_sym_3301 t b)))
  · have h1 : ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (convexHull ℝ (D.aux_sym_3301 t b))) ≤ ∑ b, aux_sym_8658 (K b) :=
      sum_le_sum fun b _ => by linarith [aux_le_lem_9185 (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [aux_le_lem_3533 F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem convex_log_le_of_sum_lem [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_step_25404 : Flat.aux_sym_9435 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, aux_sym_8658 (D.aux_sym_31 b)) * Real.log (Fintype.card W) ≤
      F.val (aux_sym_2072 (T.sumDef_5 D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤
        AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_3301 t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_31 b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.aux_sym_9435 y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, aux_sym_8119, aux_sym_1515⟩ :=
    sum_ne_zero_of_convex_lem_2 F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have h_step_18200 := aux_sym_3116 F hD (T.aux_sym_9569 (q * r * m)) (T.aux_sym_9569 (r * m)) (AuxNs1410.aux_sym_9249 h0 _) y
    (aux_le_lem_7299 hD hR) t hact (convex_lem_6 F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (h_step_25404.trans (mul_le_mul_of_nonneg_left (hD.fld_521 i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := aux_sym_8119 i
      rw [hc]
      push_cast at *
      linarith
  have := aux_le_lem_1653 F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at h_step_18200
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem le_of_log_card_lem [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → AuxNs119),
      Function.Surjective node →
      s + (∑ b, aux_sym_8658 (aux_sym_278 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (aux_sym_2072 (T.sumDef_5 node) (Sum.elim y pos))) : s ≤ AuxNs3026 F T y fun _ => aux_decl_649 y := by
  obtain ⟨K, hK, aux_sym_5082, aux_sym_2099⟩ := sum_le_lem_373 F h0 hy
  rw [← aux_sym_5082]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := finset_subset_of_convex_compact_lem K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.aux_sym_9435 y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, h_step_8129⟩ := aux_sym_2099 (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, aux_sym_8658 (K b) := sum_nonneg fun b _ => aux_le_lem_9185 (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, aux_sym_8658 (K b)) / θ)
  have aux_sym_2439 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, h_step_32314⟩ := convex_finset_le_lem F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, h_step_49945⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.aux_sym_31 b ⊆ K b := fun b => (h_step_49945 b).2
  have hP := aux_le_lem_3533 F h0 hy (convex_subset_lem hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (convex_subset_lem hK (aux_lem_882 D) (aux_lem_14832 hD) hR).1 fun b => convexHull_mono (h_step_49945 b).1
  have := convex_log_le_of_sum_lem F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 aux_sym_2439)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ aux_sym_2439.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.aux_sym_1139) (convex_sum_le_lem F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_2439]; linarith [(div_lt_iff₀ hθ).1 hq]) h_step_8129)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans h_step_32314) (by positivity : (0 : ℝ) ≤ q + 1)]

end aux_sym_4249.AuxNs65.AuxNs129
