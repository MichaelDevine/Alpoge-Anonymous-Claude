module

public import Proofs.Scheme.SchemeFilterFinsetLe2
import Proofs.Topology.EventuallyFilterExp4
import Proofs.Topology.EventuallyFilterExp7

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem AuxNs451.aux_lem_24432 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : AuxStruct18 V, F.val (aux_sym_2072 S id) ≤ F.val (aux_sym_2072 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      AuxNs451 (aux_sym_9569 n S) (aux_sym_6806 (finset_aux (A := Fin J) univ) (aux_sym_9569 n T)) := by
  exact AuxNs289.eventually_filter_le_lem_56 h0 h hη

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

theorem sum_le_lem_36 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧
      ∀ x : AuxNs835 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact AuxNs289.le_of_sum_lem_6 F σ hw1
  · exact AuxNs289.le_of_sum_lem_30 F σ hw hw1

theorem aux_decl_448 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (aux_sym_2072 T m) ≤ (1 - r) * F.val (aux_sym_2072 T y) + r * F.val (aux_sym_2072 T y') := by
  obtain ⟨G, aux_sym_4939, hG⟩ := F.sum_le_lem_36 (Z := V) (fun b => cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b => cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← aux_sym_4939]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := hG (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← aux_eq_lem_2930, ← aux_eq_lem_2930]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.aux_le_lem_7654 (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.aux_sym_5506, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.aux_decl_458 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.aux_sym_336 (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.log_card_le_lem_20 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (aux_sym_2072 T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, aux_eq_lem_12958, Sum.elim_comp_inr] at hb
  have e : F.val (aux_sym_2072 T m) = G.val (aux_sym_2072 T (Sum.inl ∘ m)) := by rw [← aux_sym_4939]; rfl
  linarith

end AuxStruct18

end aux_sym_4249
