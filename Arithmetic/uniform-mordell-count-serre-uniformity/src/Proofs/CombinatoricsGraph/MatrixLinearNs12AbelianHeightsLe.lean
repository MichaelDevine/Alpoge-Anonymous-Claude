module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix
open scoped MatrixGroups

namespace CombinatoricsGraphNs84

variable {p : ℕ} [Fact p.Prime]

private def IsAbelianHeightsLePred4 (m : ℕ) : ℕ := 2 ^ m

private theorem combinatorics_graph_lt_lem_804 (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < IsAbelianHeightsLePred4 m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem combinatorics_graph_le_lem_1448 (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < IsAbelianHeightsLePred4 m ∧ 10 ^ 4 ≤ IsAbelianHeightsLePred4 m ∧ (144 + 1) ^ 2 ^ 144 < IsAbelianHeightsLePred4 m := by
  have h_step_hyp_27294 : 14 ≤ m := le_trans (by norm_num) hm
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 2 ^ 14 ≤ IsAbelianHeightsLePred4 m := Nat.pow_le_pow_right (by norm_num) h_step_hyp_27294
  refine ⟨lt_of_lt_of_le (by norm_num) polynomial_rings_le_of_mvpoly_poly_lem_152, le_trans (by norm_num) polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
  exact combinatorics_graph_lt_lem_804 (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem combinatorics_graph_ne_lem_6 (hp : abelianHeightsDef_344 ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : abelianHeightsDef_344 = IsAbelianHeightsLePred4 (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := combinatorics_graph_le_lem_1448 (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem zmod_ne_zero_lem_42 (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have IsSumExistsPred28 := (Fact.out : p.Prime).two_le
  omega

theorem combinatorics_graph_eq_of_zmod_lem_106 (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem combinatorics_graph_eq_of_zmod_lem_124 (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem zmod_ne_zero_of_card_lem (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (IsConvexMeasureExistsPred82 : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have h_mem_hyp_2722 := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans IsConvexMeasureExistsPred82))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz h_step_hyp_35344 => hB.2 ⟨z, hz, h_step_hyp_35344⟩⟩

theorem zmod_eq_lem_438 (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def zmodZmodDef_156 (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def zmodZmodDef_266 (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def zmodZmodDef_82 (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def zmodZmodDef_274 (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem combinatorics_graph_eq_of_zmod_lem_2 (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (h_step_hyp_24928 : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      zmodZmodDef_274 x₀ (g, v) + (zmodZmodDef_156 B u (g, v) * s + zmodZmodDef_266 w (g, v) * t ^ 2
        + zmodZmodDef_82 x₀ w (g, v) * t) := by
  rw [combinatorics_graph_eq_of_zmod_lem_106, combinatorics_graph_eq_of_zmod_lem_124, h_step_hyp_24928, huw, hB]
  simp only [zmodZmodDef_274, zmodZmodDef_156, zmodZmodDef_266, zmodZmodDef_82]
  ring

theorem card_le_of_matrix_det_lem (h_eq_hyp_8652 : IsMatrixDetPrimeNeZeroPred) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (matrix_linear_mem_lem_1702 : J.trace = 0) (diff_det_eq_of_matrix_lem_6 : J.det ≠ 0) (matrix_eq_zero_lem_168 : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ matrixZmodMatrixDef_20 J) (h_ne_zero_hyp_1336 : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => zmodZmodDef_156 B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => zmodZmodDef_156 B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (h_eq_hyp_8652 p hp2 J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 matrix_eq_zero_lem_168 (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (zmod_ne_zero_lem_42 hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have h_step_hyp_48100 := h_ne_zero_hyp_1336 g hg.1
    rw [← hg.2]
    simp only [zmodZmodDef_156]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if zmodZmodDef_156 B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
        rw [← Finset.card_filter]
        exact hper v core_arithmetic_eq_lem_15176
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem combinatorics_graph_prop_of_matrix_det_lem (h_step_hyp_59708 : IsMatrixDetPrimeNeZeroPred2) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (matrix_linear_mem_lem_1702 : J.trace = 0) (diff_det_eq_of_matrix_lem_6 : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ matrixZmodMatrixDef_20 J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (h_step_hyp_7524 : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (h_mem_hyp_2074 : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, zmodZmodDef_156 B u i = zmodZmodDef_156 B u j →
      zmodZmodDef_266 w i = zmodZmodDef_266 w j → zmodZmodDef_82 x₀ w i = zmodZmodDef_82 x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [zmodZmodDef_156, zmodZmodDef_266, zmodZmodDef_82] at hf ha hb
  have h2 := zmod_ne_zero_lem_42 hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := h_step_hyp_7524 ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have h_eq_hyp_9068 : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases h_ne_zero_hyp_608 : l = 0
    · rw [h_ne_zero_hyp_608, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine h_mem_hyp_2074 v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have h_ne_zero_hyp_418 : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have h_step_hyp_29884 : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases h_step_hyp_59708 p hp2 J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 g (hs hi.1) g' (hs hj.1) v v' h_ne_zero_hyp_418 h_step_hyp_29884 (hsg g hi.1).1
      (hsg g' hj.1).1 hα h_eq_hyp_9068 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem combinatorics_graph_ne_zero_of_zmod_lem {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end CombinatoricsGraphNs84

open CombinatoricsGraphNs84 in
theorem combinatorics_graph_eq_lem_500 : CombinatoricsGraphNs84 := by
  intro h_eq_hyp_8652 h_step_hyp_48474 h_step_hyp_59708 h_step_hyp_21138 p _ K _ ψ J s V Z ν c hψ hp matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 matrix_eq_zero_lem_168 hs hsne hsg h_nonempty_hyp_18
    h_eq_hyp_5874 hν hV IsConvexMeasureExistsPred82 hc
  obtain ⟨hp2, h_le_hyp_6776, h_eq_hyp_7056⟩ := combinatorics_graph_ne_lem_6 hp
  obtain ⟨u, w, hu0, h_step_hyp_24928, huw, hww, h_step_hyp_7524, h_mem_hyp_2074⟩ := h_step_hyp_48474 p h_le_hyp_6776 V h_eq_hyp_5874
  obtain ⟨B, hB0, h_step_hyp_11636⟩ := zmod_ne_zero_of_card_lem h_le_hyp_6776 Z IsConvexMeasureExistsPred82 u
  obtain ⟨x₀, hx₀⟩ := zmod_eq_lem_438 u hu0 B
  by_contra hcon
  push Not at hcon
  have witt_subspace_eq_zero_lem_174 := h_step_hyp_21138 p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (zmodZmodDef_156 B u)
    (zmodZmodDef_266 w) (zmodZmodDef_82 x₀ w) (fun i => c i.1 i.2 * ψ (zmodZmodDef_274 x₀ i)) 144 hψ h_eq_hyp_7056
    (combinatorics_graph_prop_of_matrix_det_lem h_step_hyp_59708 hp2 J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 s hs hsg V ν hν hV x₀ u w B hww h_step_hyp_7524 h_mem_hyp_2074)
    (card_le_of_matrix_det_lem h_eq_hyp_8652 hp2 J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 matrix_eq_zero_lem_168 s hs (fun g hg => (hsg g hg).1) V h_eq_hyp_5874 B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro h_step_hyp_54742
        refine h_step_hyp_11636 _ h_step_hyp_54742 ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, h_step_hyp_24928, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [combinatorics_graph_eq_of_zmod_lem_2 g x₀ u w v B σ τ h_step_hyp_24928 huw hx₀, ψ.map_add_eq_mul (zmodZmodDef_274 x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_nonempty_hyp_18
  have h0 := witt_subspace_eq_zero_lem_174 (g, v) (Finset.mem_product.mpr ⟨hg, core_arithmetic_eq_lem_15176⟩)
  exact mul_ne_zero (hc g hg v core_arithmetic_eq_lem_15176) (combinatorics_graph_ne_zero_of_zmod_lem ψ _) h0

end Arithmetic2.Variants.MatrixLinearNs12
