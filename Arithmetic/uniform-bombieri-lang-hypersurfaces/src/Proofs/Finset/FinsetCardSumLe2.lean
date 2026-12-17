import Proofs.LinearMap.LinearMapRingHomFinsetEq

set_option autoImplicit false

namespace AuxNs604.aux_sym_956
open Finset

variable {r m : ℕ}

theorem aux_lem_12613 {f g : Fin r → ℝ} {k l : Fin r} (aux_sym_8910 : k ≠ l) (h : ∀ x, x ≠ k → x ≠ l → f x = g x)
    (hle : ∑ x, f x ≤ ∑ x, g x) : f k + f l ≤ g k + g l := by
  have := Fintype.sum_eq_add (f := fun x => g x - f x) k l aux_sym_8910 fun x hx => by rw [h x hx.1 hx.2, sub_self]
  rw [sum_sub_distrib] at this
  linarith

theorem aux_decl_98 {τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)} {D : Fin (m + 3) → Fin (m + 3) → ℝ}
    (aux_sym_2099 : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), auxDef_2765 τ₀ D ≤ auxDef_2765 τ D) {k l : Fin r} (aux_sym_8910 : k ≠ l) :
    D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inr l)) + D (τ₀ (.inl l)) (τ₀ (.inr k)) ∧
      D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inl l)) + D (τ₀ (.inr k)) (τ₀ (.inr l)) := by
  constructor
  · have := aux_lem_12613 aux_sym_8910 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (aux_sym_2099 ((Equiv.swap (.inr k) (.inr l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := aux_lem_12613 aux_sym_8910 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (aux_sym_2099 ((Equiv.swap (.inr k) (.inl l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne, aux_sym_8910, aux_sym_8910.symm] using this

theorem aux_le_lem_9347 (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (D : Fin (m + 3) → Fin (m + 3) → ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ)
    (symm : ∀ i j, D i j = D j i) (diag : ∀ i j k, D i i ≤ D j k) (top : ∀ i j, D i j ≤ Λ)
    (aux_sym_3399 : ∀ j, j ≠ 0 → D 0 j = Λ) (aux_sym_7520 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ)
    (aux_sym_2099 : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), auxDef_2765 τ₀ D ≤ auxDef_2765 τ D)
    (aux_sym_3679 : ∀ (k : Fin (m + 2)) j, j < k.succ → D k.succ (p k) ≤ D k.succ j)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    -(32 * r ^ 4 * κ) ≤ aux_sym_198 τ₀ τ p hi lo D := by
  classical
  have hcard : (Fintype.card (Fin (m + 3) × Fin (m + 3)) : ℝ) * (2 * κ * (4 * r ^ 2)) = 32 * r ^ 4 * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, ← aux_lem_335 τ]
    push_cast
    ring
  rw [← hcard]
  refine aux_sym_8131 _ D (by linarith) (by positivity) (aux_sym_8979 τ₀ τ p hi lo) top
    (fun t => aux_lem_621 (by omega) τ₀ τ p hi lo _ (fun _ _ => aux_le_lem_4307 _ _) fun _ _ => aux_le_lem_7151 _ _) ?_
  rintro t ht ⟨a, b, hab⟩ aux_sym_10411
  have trans : ∀ {i j k}, D i j ≤ t → D j k ≤ t → D i k ≤ t := fun {i j k} h1 h2 =>
    (aux_sym_10411 i k).resolve_right fun h => by linarith [aux_sym_7520 i j k, max_le h1 h2]
  let s : Setoid (Fin (m + 3)) := ⟨fun i j => D i j ≤ t, fun i => (diag i a b).trans hab, fun h => by rwa [symm], trans⟩
  let S : Quotient s → Finset (Fin (m + 3)) := fun β => univ.filter fun i => Quotient.mk s i = β
  have hS : ∀ β i, i ∈ S β ↔ Quotient.mk s i = β := fun β i => by simp [S]
  have aux_sym_7472 : ∀ {β i j}, i ∈ S β → j ∈ S β → D i j ≤ t := fun {β i j} hi hj =>
    Quotient.exact (s := s) (((hS β i).1 hi).trans ((hS β j).1 hj).symm)
  have aux_sym_446 : ∀ {β i j}, i ∈ S β → D i j ≤ t → j ∈ S β := fun {β i j} hi h =>
    (hS β j).2 ((Quotient.sound (s := s) h).symm.trans ((hS β i).1 hi))
  have hsum : (fun i j => aux_sym_294 t (D i j)) =
      ∑ β, fun i j => (if i ∈ S β then (1 : ℝ) else 0) * (if j ∈ S β then 1 else 0) := by
    funext i j
    simp only [Finset.sum_apply, hS, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, aux_sym_294]
    exact if_congr ⟨fun h => (Quotient.sound (s := s) h).symm, fun h => Quotient.exact (s := s) h.symm⟩ rfl rfl
  rw [hsum, map_sum]
  refine sum_nonpos fun β _ => le_of_finset_lem_100 hr τ₀ τ p hi lo (S β) (fun k l hk hl => ?_)
    (fun k hk j hj hlt => aux_sym_446 hk ((aux_sym_3679 k j hlt).trans (aux_sym_7472 hk hj))) (fun h0 j hj => ?_) hlo hhi
  · by_contra aux_sym_8910
    have key : ∀ u u' v v', u ∈ S β → u' ∉ S β → v ∈ S β → v' ∉ S β → D u v + D u' v' < D u u' + D v v' := by
      intro u u' v v' hu hu' aux_sym_6589 hv'
      have h1 := (aux_sym_10411 u u').resolve_left fun h => hu' (aux_sym_446 hu h)
      have h2 := (aux_sym_10411 v v').resolve_left fun h => hv' (aux_sym_446 aux_sym_6589 h)
      have h3 := aux_sym_7472 hu aux_sym_6589
      have h4 := aux_sym_7520 u' u v'
      have h5 := aux_sym_7520 u v v'
      rw [symm u' u] at h4
      rw [max_eq_right (by linarith)] at h5
      rcases le_total (D u u') (D u v') with h | h
      · rw [max_eq_right h] at h4; linarith
      · rw [max_eq_left h] at h4; linarith
    obtain ⟨e1, e2⟩ := aux_decl_98 aux_sym_2099 aux_sym_8910
    by_cases h1 : τ₀ (.inl k) ∈ S β <;> by_cases h2 : τ₀ (.inl l) ∈ S β
    · linarith [key _ (τ₀ (.inr k)) _ (τ₀ (.inr l)) h1 (by tauto) h2 (by tauto)]
    · linarith [key _ (τ₀ (.inr k)) (τ₀ (.inr l)) _ h1 (by tauto) (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
    · linarith [key (τ₀ (.inr k)) _ _ (τ₀ (.inr l)) (by tauto) h1 h2 (by tauto), symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr k)) (τ₀ (.inl k))]
    · linarith [key (τ₀ (.inr k)) _ (τ₀ (.inr l)) _ (by tauto) h1 (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl k)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
  · by_contra hj0
    linarith [aux_sym_7472 h0 hj, aux_sym_3399 j hj0]

end AuxNs604.aux_sym_956
