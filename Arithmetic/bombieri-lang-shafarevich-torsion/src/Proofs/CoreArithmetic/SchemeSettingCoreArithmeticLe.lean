import Proofs.CoreArithmetic.SchemeSettingSumMem1106

set_option autoImplicit false

namespace MatrixLinearNs184.SchemeSetting
open Finset

variable {r m : ℕ}

theorem core_arithmetic_le_of_sum_lem_18 {f g : Fin r → ℝ} {k l : Fin r} (artin_galois_exists_lem_838 : k ≠ l) (h : ∀ x, x ≠ k → x ≠ l → f x = g x)
    (hle : ∑ x, f x ≤ ∑ x, g x) : f k + f l ≤ g k + g l := by
  have := Fintype.sum_eq_add (f := fun x => g x - f x) k l artin_galois_exists_lem_838 fun x hx => by rw [h x hx.1 hx.2, sub_self]
  rw [sum_sub_distrib] at this
  linarith

theorem wittSubspaceDef_10 {τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)} {D : Fin (m + 3) → Fin (m + 3) → ℝ}
    (artin_galois_exists_of_submodule_matrix_lem : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), sumDef_146 τ₀ D ≤ sumDef_146 τ D) {k l : Fin r} (artin_galois_exists_lem_838 : k ≠ l) :
    D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inr l)) + D (τ₀ (.inl l)) (τ₀ (.inr k)) ∧
      D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inl l)) + D (τ₀ (.inr k)) (τ₀ (.inr l)) := by
  constructor
  · have := core_arithmetic_le_of_sum_lem_18 artin_galois_exists_lem_838 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (artin_galois_exists_of_submodule_matrix_lem ((Equiv.swap (.inr k) (.inr l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := core_arithmetic_le_of_sum_lem_18 artin_galois_exists_lem_838 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (artin_galois_exists_of_submodule_matrix_lem ((Equiv.swap (.inr k) (.inl l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne, artin_galois_exists_lem_838, artin_galois_exists_lem_838.symm] using this

theorem core_arithmetic_prop_lem_3408 (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (D : Fin (m + 3) → Fin (m + 3) → ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ)
    (symm : ∀ i j, D i j = D j i) (diag : ∀ i j k, D i i ≤ D j k) (top : ∀ i j, D i j ≤ Λ)
    (log_eventually_lem_8 : ∀ j, j ≠ 0 → D 0 j = Λ) (IrredStruct2 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), sumDef_146 τ₀ D ≤ sumDef_146 τ D)
    (sum_ne_zero_of_abs_lem : ∀ (k : Fin (m + 2)) j, j < k.succ → D k.succ (p k) ≤ D k.succ j)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    -(32 * r ^ 4 * κ) ≤ sum_eq_lem_32 τ₀ τ p hi lo D := by
  classical
  have hcard : (Fintype.card (Fin (m + 3) × Fin (m + 3)) : ℝ) * (2 * κ * (4 * r ^ 2)) = 32 * r ^ 4 * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, ← card_eq_lem_10 τ]
    push_cast
    ring
  rw [← hcard]
  refine card_le_lem_910 _ D (by linarith) (by positivity) (core_arithmetic_eq_zero_lem_866 τ₀ τ p hi lo) top
    (fun t => combinatorics_graph_le_lem_38 (by omega) τ₀ τ p hi lo _ (fun _ _ => core_arithmetic_le_lem_2836 _ _) fun _ _ => sum_exists_lem_228 _ _) ?_
  rintro t ht ⟨a, b, hab⟩ abelian_heights_eq_lem_3072
  have trans : ∀ {i j k}, D i j ≤ t → D j k ≤ t → D i k ≤ t := fun {i j k} h1 h2 =>
    (abelian_heights_eq_lem_3072 i k).resolve_right fun h => by linarith [IrredStruct2 i j k, max_le h1 h2]
  let s : Setoid (Fin (m + 3)) := ⟨fun i j => D i j ≤ t, fun i => (diag i a b).trans hab, fun h => by rwa [symm], trans⟩
  let S : Quotient s → Finset (Fin (m + 3)) := fun β => univ.filter fun i => Quotient.mk s i = β
  have hS : ∀ β i, i ∈ S β ↔ Quotient.mk s i = β := fun β i => by simp [S]
  have core_arithmetic_prop_lem_2620 : ∀ {β i j}, i ∈ S β → j ∈ S β → D i j ≤ t := fun {β i j} hi hj =>
    Quotient.exact (s := s) (((hS β i).1 hi).trans ((hS β j).1 hj).symm)
  have polynomial_rings_eq_lem_148 : ∀ {β i j}, i ∈ S β → D i j ≤ t → j ∈ S β := fun {β i j} hi h =>
    (hS β j).2 ((Quotient.sound (s := s) h).symm.trans ((hS β i).1 hi))
  have hsum : (fun i j => propIndicator t (D i j)) =
      ∑ β, fun i j => (if i ∈ S β then (1 : ℝ) else 0) * (if j ∈ S β then 1 else 0) := by
    funext i j
    simp only [Finset.sum_apply, hS, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, propIndicator]
    exact if_congr ⟨fun h => (Quotient.sound (s := s) h).symm, fun h => Quotient.exact (s := s) h.symm⟩ rfl rfl
  rw [hsum, map_sum]
  refine sum_nonpos fun β _ => core_arithmetic_mem_lem_882 hr τ₀ τ p hi lo (S β) (fun k l hk hl => ?_)
    (fun k hk j hj hlt => polynomial_rings_eq_lem_148 hk ((sum_ne_zero_of_abs_lem k j hlt).trans (core_arithmetic_prop_lem_2620 hk hj))) (fun h0 j hj => ?_) hlo hhi
  · by_contra artin_galois_exists_lem_838
    have key : ∀ u u' v v', u ∈ S β → u' ∉ S β → v ∈ S β → v' ∉ S β → D u v + D u' v' < D u u' + D v v' := by
      intro u u' v v' hu hu' core_arithmetic_eq_lem_15176 hv'
      have h1 := (abelian_heights_eq_lem_3072 u u').resolve_left fun h => hu' (polynomial_rings_eq_lem_148 hu h)
      have h2 := (abelian_heights_eq_lem_3072 v v').resolve_left fun h => hv' (polynomial_rings_eq_lem_148 core_arithmetic_eq_lem_15176 h)
      have h3 := core_arithmetic_prop_lem_2620 hu core_arithmetic_eq_lem_15176
      have h4 := IrredStruct2 u' u v'
      have h5 := IrredStruct2 u v v'
      rw [symm u' u] at h4
      rw [max_eq_right (by linarith)] at h5
      rcases le_total (D u u') (D u v') with h | h
      · rw [max_eq_right h] at h4; linarith
      · rw [max_eq_left h] at h4; linarith
    obtain ⟨e1, e2⟩ := wittSubspaceDef_10 artin_galois_exists_of_submodule_matrix_lem artin_galois_exists_lem_838
    by_cases h1 : τ₀ (.inl k) ∈ S β <;> by_cases h2 : τ₀ (.inl l) ∈ S β
    · linarith [key _ (τ₀ (.inr k)) _ (τ₀ (.inr l)) h1 (by tauto) h2 (by tauto)]
    · linarith [key _ (τ₀ (.inr k)) (τ₀ (.inr l)) _ h1 (by tauto) (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
    · linarith [key (τ₀ (.inr k)) _ _ (τ₀ (.inr l)) (by tauto) h1 h2 (by tauto), symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr k)) (τ₀ (.inl k))]
    · linarith [key (τ₀ (.inr k)) _ (τ₀ (.inr l)) _ (by tauto) h1 (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl k)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
  · by_contra hj0
    linarith [core_arithmetic_prop_lem_2620 h0 hj, log_eventually_lem_8 j hj0]

end MatrixLinearNs184.SchemeSetting
