module

public import Proofs.Euclidean.PrimeEuclideanEventually
import Proofs.Topology.FilterDistNorm3

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

def auxDef_6975 : Set Flat := {G | G.IsMonotoneForDyadicRestriction ∧ G.AuxNs5223}

theorem aux_lem_27442 (F : Flat) (hF : F ∈ auxDef_6975) (L : List (AuxNs835 AuxNs119)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) (π : AuxNs119 → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanDef_3 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : AuxNs835 AuxNs119) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.sumLogIndexCard ≤ N →
        (∀ G ∈ auxDef_6975, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 (Fin w))) (aux_sym_6806 (aux_sym_9569 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (aux_sym_2072 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : AuxNs835 AuxNs119 := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, aux_sym_7635, aux_sym_4725, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.dist_norm_ne_zero_lem F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, aux_sym_7635, aux_sym_4725, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN h_step_14239 aux_sym_6589 =>
    h5 x N v hx hx0 hy hN h_step_14239 fun G hG hG' h_step_46039 => aux_sym_6589 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact h_step_46039 i.succ

theorem norm_ne_zero_of_list_lem (F : Flat) (hF : F ∈ auxDef_6975) (L : List (AuxNs835 AuxNs119)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : AuxNs835 AuxNs119) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.sumLogIndexCard ≤ N →
      (∀ G ∈ auxDef_6975, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.AuxNs3145 x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_step_2350, hB, h⟩ :=
    aux_lem_27442 F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN h_step_14239 aux_sym_6589 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, h_step_12549, hwB, aux_sym_1515⟩ := h x N v hx hx0 hy hN h_step_14239 aux_sym_6589
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have h_step_20805 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_step_2350
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have h_step_15462 : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := h_step_14239
    nlinarith [mul_le_mul_of_nonneg_left h_step_15462
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY h_step_12549 (by simpa using hwB) ?_
    (((ha.move h_step_14239 (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.aux_sym_8423 _ _).trans_le
      (hπ _ (hy u))).push _).aux_sym_9569 (hx.push _) h_step_2350 hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_step_20805 hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left h_step_20805
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem HasMonotoneFlatCostWith.aux_nonempty_lem_60 (h : HasMonotoneFlatCost) : Nonempty MinimalFlatLiouvilleBundle := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, h_step_40784⟩ := F₀.aux_decl_441
  have hK : IsClosed auxDef_6975 := (aux_lem_2749 AuxNs5159.aux_decl_103).inter aux_lem_7025
  obtain ⟨F, hF, aux_sym_2099⟩ := aux_eq_lem_6680 hK ⟨G, h_step_40784 _ hF₀, hG⟩
  refine ⟨⟨auxDef_6975, hK, fun G hG => hG.2, F, hF, aux_sym_2099, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := norm_ne_zero_of_list_lem F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN h_step_14239 hS aux_sym_6589 ha => ?_⟩
  obtain ⟨A, hAN, hA, aux_sym_5944⟩ := AuxNs835.AuxNs1751.aux_lem_443 (T := x.T) (y := x.y) h_step_14239
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (aux_sym_2072 (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [AuxNs835.sumLogIndexCard] using hAN)
    (fun G hG hl => (aux_sym_6589 G hG hl).trans_eq (G.toAuxStruct18.congr aux_sym_5944 x.y))
    ((ha.of_prime_finset_lem_5 hx hS (half_pos hκ)).aux_decl_105 A)
  nlinarith

end aux_sym_4249
