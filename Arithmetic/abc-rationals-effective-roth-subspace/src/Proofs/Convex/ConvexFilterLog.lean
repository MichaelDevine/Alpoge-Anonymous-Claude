module

public import Proofs.Convex.ConvexFilterFinsetNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs129
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : AuxStruct302 B Z W V X} {y : V → AuxNs119}
  (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y) {D : AuxNs6751 B} {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include h0 hy hD

theorem convex_lem_6 (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) (N n : ℕ) :
    auxDef_13636 F.toAuxStruct18 ((T.aux_sym_9569 N).aux_sym_6806 (T.aux_sym_9569 n)) y D.node D.pos
      ((N + n) * AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_31 b)) fun b => aux_sym_8658 (D.aux_sym_31 b) := by
  have hP : convexCompactDef (aux_decl_649 y) fun b => convexHull ℝ (D.aux_sym_31 b) := fun b =>
    ⟨(aux_lem_14832 hD b).convexHull, (aux_lem_882 D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, aux_sym_1515⟩ := aux_lem_249 F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.aux_sym_31 (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.aux_lem_14160 F hy (aux_ne_zero_lem_132 (aux_sym_9249 h0 N) (aux_sym_9249 h0 n)) (aux_sym_2401 y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (aux_sym_9249 h0 N) (aux_sym_9249 h0 n), ψ.pow, ψ.pow, aux_sym_1515, ← add_mul] at h
  simpa only [convex_eq_lem_2 (aux_lem_882 D _).isBounded] using! h

theorem convex_sum_le_lem (hγ : 0 < γ₀) {K : B → Set AuxNs119} (hK : convexCompactDef (aux_decl_649 y) K) (h_step_41128 : ∀ b, D.aux_sym_31 b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h_step_17674 : κ * ∑ b, aux_sym_8658 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set AuxNs119, convexCompactDef (aux_decl_649 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (K' b)) →
      AuxNs3026 F T y K + θ ≤ AuxNs3026 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs3026 F T y K - κ * δ + κ * ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤
      AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_3301 t b) := by
  obtain ⟨hX, aux_sym_568⟩ := convex_subset_lem hK (aux_lem_11056 D t) (aux_nonempty_lem_61 hD hγ t) fun b =>
    (convex_subset_lem_2 hD ht b).trans (convexHull_min (h_step_41128 b) (hK b).2.2.1)
  have h_step_45035 : ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤ ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (convexHull ℝ (D.aux_sym_3301 t b))) :=
    sum_le_sum fun b _ => by
      rw [convex_eq_lem_2 (aux_lem_11056 D t b).isBounded]
      linarith [aux_le_lem_2406 (h_step_41128 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (convexHull ℝ (D.aux_sym_3301 t b)))) with hle | hle
  · have aux_sym_3246 : ∑ b, (aux_sym_8658 (K b) - aux_sym_8658 (convexHull ℝ (D.aux_sym_3301 t b))) ≤ ∑ b, aux_sym_8658 (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (aux_le_lem_9185 (hX b).2.1.isBounded)
    linarith [hθ _ hX aux_sym_568 hle, mul_le_mul_of_nonneg_left (h_step_45035.trans aux_sym_3246) hκ, mul_nonneg hκ hδ]
  · linarith [aux_le_lem_3533 F h0 hy hX hK aux_sym_568, mul_le_mul_of_nonneg_left (h_step_45035.trans hle) hκ]

theorem convex_log_le_of_sum_lem [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_step_25404 : Flat.aux_sym_9435 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, aux_sym_8658 (D.aux_sym_31 b)) * Real.log (Fintype.card W) ≤
      F.val (aux_sym_2072 (T.sumDef_5 D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤ AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_3301 t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_31 b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.aux_sym_9435 y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, h_step_36525, aux_sym_1515⟩ := sum_ne_zero_of_convex_lem_2 F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have h_step_45970 : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have aux_sym_1930 : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have aux_sym_5417 : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_step_18200 := aux_sym_3116 F hD (T.aux_sym_9569 (q * r * m)) (T.aux_sym_9569 n) (aux_sym_9249 h0 n) y (aux_le_lem_7299 hD hR) t hact
    (convex_lem_6 F h0 hy hD hR _ n) fun i => le_trans (by
      rw [aux_sym_5417, h_step_45970]
      have h1 := mul_le_mul_of_nonneg_left h_step_25404 aux_sym_1930.le
      have h2 := mul_le_mul_of_nonneg_left (hD.fld_521 i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (h_step_36525 i)
  have h_step_17527 := (mul_le_mul_of_nonneg_left hs aux_sym_1930.le).trans (aux_le_lem_1653 F T D.node n _)
  have h_step_835 : Fintype.card D.C * (Flat.aux_sym_9435 y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [aux_sym_5417, aux_sym_5417, h_step_45970] at h_step_18200
  rw [h_step_45970] at aux_sym_1515
  refine le_of_mul_le_mul_left ?_ aux_sym_1930
  linarith

omit hD in
theorem le_of_log_card_lem [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → AuxNs119), Function.Surjective node →
      s + (∑ b, aux_sym_8658 (aux_sym_278 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (aux_sym_2072 (T.sumDef_5 node) (Sum.elim y pos))) : s ≤ AuxNs3026 F T y fun _ => aux_decl_649 y := by
  obtain ⟨K, hK, hE, hθ⟩ := sum_le_lem_373 F h0 hy
  have aux_sym_5944 := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ AuxNs3026 F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, h_step_32408⟩ := finset_subset_of_convex_compact_lem K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, h_step_34663⟩ : ∃ c > 0, c * γ₀ = Flat.aux_sym_9435 y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, h_step_54337, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, aux_sym_8658 (K b)) / θ))
  have aux_sym_2439 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have h_step_17674 : c / q * ∑ b, aux_sym_8658 (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' aux_sym_2439]
    exact (div_le_iff₀ h_step_54337).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, h_step_47923⟩ := convex_finset_le_lem F h0 hy hK hε'
  obtain ⟨D, hD, h_step_49945⟩ := h_step_32408 S fun b => (hS b).2
  have hΦ := (aux_le_lem_3533 F h0 hy
    (convex_subset_lem hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (convex_subset_lem hK (aux_lem_882 D) (aux_lem_14832 hD) fun b => (h_step_49945 b).2).1
    fun b => convexHull_mono (h_step_49945 b).1).trans h_step_47923
  have h_step_18200 := convex_log_le_of_sum_lem F h0 hy hD hγ (fun b => (h_step_49945 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 aux_sym_2439)
    (div_pos hc aux_sym_2439).le (by rw [div_mul_cancel₀ c aux_sym_2439.ne', h_step_34663]; linarith) (h D.A D.node D.pos hD.aux_sym_1139)
    (convex_sum_le_lem F h0 hy hD hγ hK (fun b => (h_step_49945 b).2) (div_pos hε hc).le (div_pos hc aux_sym_2439).le h_step_17674 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end aux_sym_4249.AuxNs65.AuxNs129
