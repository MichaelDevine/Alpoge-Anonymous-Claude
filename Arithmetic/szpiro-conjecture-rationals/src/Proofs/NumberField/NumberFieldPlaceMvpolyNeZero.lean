module
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103.AuxNs377
open aux_sym_4157 NumberField MvPolynomial

variable (P : Pair) {m k N : ℕ} {f : Fin N → P.K} (C : aux_sym_280 P m k f) {F : Type} [Field F] [NumberField F]
  (z : AuxStruct13 P.K F)

theorem i_sup_prod_ne_zero_of_place_lem_2 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (aux_sym_5952 : ∀ t a l, P.aux_sym_10671 (C.u t a l) ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A)
    (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {R : ℕ} (hR : C.den ∣ R)
    (w : FinitePlace F) :
    ∃ t a, (∀ l, P.aux_sym_10671 (C.u t a l) ≠ 0) ∧
      (∀ i, w (R : F) * w (z.val (f i)) ≤
        (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l)))) ∧
      (w (R : F) = 1 → ¬ numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w → ∀ l i, w (z.val (C.u t a l i)) = 1) := by
  obtain ⟨q, rfl⟩ := hR
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (aux_sym_63 z (hx b) (hxi b) (P.x_ne b)).2
  have h_step_23679 : 0 < w (z.val (P.x b)) := FinitePlace.pos_iff.2 hxb
  have h_step_33244 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) h_step_23679.le
  have aux_sym_11019 := aeval_sum_eq_lem_13 P z C hx hxi b
  have aux_sym_8036 : (Finset.univ.filter fun t => C.aux_sym_7565 t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at aux_sym_11019
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') aux_sym_11019.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) aux_sym_8036
  have aux_sym_8993 : C.aux_sym_7565 t = b := (Finset.mem_filter.1 ht).2
  have hden : w (C.den : F) ≤ w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) := by
    rw [← aux_sym_11019]
    refine sum_le_of_place_finset_lem_3 w _ _ (apply_nonneg _ _) fun t' ht' => ?_
    rw [map_mul, map_mul]
    calc _ ≤ 1 * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          mul_le_mul (aeval_le_of_place_mvpoly_lem w _ h_step_33244 _) (htmax t' ht') (apply_nonneg _ _) zero_le_one
      _ = _ := one_mul _
  have h_step_14358 : 0 < w (C.den : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 C.den_pos.ne')
  subst aux_sym_8993
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.aux_sym_7565 t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero] at hden
    linarith
  have aux_sym_4200 := aeval_sum_lem_15 P z C hx hxi hf aux_sym_5952 t
  obtain ⟨a, hga, ha⟩ := prod_ne_zero_lem_3 (⇑w) (map_zero w) (fun x hx => FinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.aux_sym_10671 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [aux_sym_4200 i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  have h_step_31068 : w ((C.den * q : ℕ) : F) ≤ w (C.den : F) := by
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (aux_sym_5597 w q)
  refine ⟨t, a, fun l h => hga l (by rw [h, aux_sym_290]), fun i => ?_, ?_⟩
  · have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.aux_sym_10671 (C.u t a' l))) ≤
        ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l))) := by
      refine sum_le_of_place_finset_lem_3 w _ _ (Finset.prod_nonneg fun l _ => apply_nonneg _ _) fun a' _ => ?_
      rw [map_mul, map_prod]
      calc _ ≤ 1 * ∏ l, w (z.val (P.aux_sym_10671 (C.u t a' l))) :=
            mul_le_mul_of_nonneg_right (aeval_le_of_place_mvpoly_lem w _ h_step_33244 _)
              (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
        _ ≤ _ := by rw [one_mul]; exact ha a'
    have h : aeval ξ (C.s t) * z.val (f i) =
        z.val (P.x (C.aux_sym_7565 t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.aux_sym_7565 t)) ^ k)) := by
      field_simp
    rw [aux_sym_4200 i] at h
    have hle : w (z.val (P.x (C.aux_sym_7565 t))) ≤ ⨆ b, w (z.val (P.x b)) :=
      le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.aux_sym_7565 t)
    have hsup : w (z.val (P.x (C.aux_sym_7565 t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
      pow_le_pow_left₀ (apply_nonneg w _) hle k
    calc w ((C.den * q : ℕ) : F) * w (z.val (f i)) ≤ w (aeval ξ (C.s t)) * w (z.val (f i)) :=
          mul_le_mul_of_nonneg_right (h_step_31068.trans hden) (apply_nonneg _ _)
      _ = w (z.val (P.x (C.aux_sym_7565 t))) ^ k *
            w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.aux_sym_10671 (C.u t a' l))) := by
          rw [← map_mul, h, map_mul, map_pow]
      _ ≤ _ := mul_le_mul hsup hsum (apply_nonneg _ _)
          (pow_nonneg ((apply_nonneg w _).trans hle) _)
  · intro hR1 hM l i
    have h_step_14859 : w (C.den : F) = 1 := le_antisymm (aux_sym_5597 w _) (hR1 ▸ h_step_31068)
    have hs1 : w (aeval ξ (C.s t)) = 1 := le_antisymm (aeval_le_of_place_mvpoly_lem w _ h_step_33244 _) (h_step_14859 ▸ hden)
    simp only [numberFieldPlaceAevalDef_2, not_forall, not_exists, not_lt] at hM
    obtain ⟨j, hj⟩ := hM
    have hg : 1 ≤ w (aeval ξ (P.g j)) := by
      have e : ξ = fun i => (z.val (P.x (C.aux_sym_7565 t)))⁻¹ * z.val (P.x i) :=
        funext fun i => div_eq_inv_mul _ _
      rw [e, aeval_lem_22 (P.homogeneous j), map_mul, map_pow, map_inv₀, inv_pow,
        ← div_eq_inv_mul, one_le_div (pow_pos h_step_23679 _)]
      exact hj (C.aux_sym_7565 t)
    obtain ⟨h_step_23455, n, p, p', e1, e2⟩ := aux_lem_24957 P z C hx hxi hu hui t a l i j
    have hp := aeval_le_of_place_mvpoly_lem w _ h_step_33244 p
    have hp' := aeval_le_of_place_mvpoly_lem w _ h_step_33244 p'
    rw [← e1, map_mul, map_mul, map_pow, hs1, one_mul] at hp
    rw [← e2, map_mul, map_mul, map_pow, hs1, one_mul, map_inv₀] at hp'
    have hU : 0 < w (z.val (C.u t a l i)) := FinitePlace.pos_iff.2 h_step_23455
    have hgn : 1 ≤ w (aeval ξ (P.g j)) ^ n := one_le_pow₀ hg
    have h1 : w (z.val (C.u t a l i)) ≤ 1 := le_trans (le_mul_of_one_le_left hU.le hgn) hp
    have h2 : (w (z.val (C.u t a l i)))⁻¹ ≤ 1 := le_trans (le_mul_of_one_le_left (inv_nonneg.2 hU.le) hgn) hp'
    exact le_antisymm h1 ((inv_le_one₀ hU).1 h2)

theorem i_sup_prod_ne_zero_of_place_lem (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (aux_sym_5952 : ∀ t a l, P.aux_sym_10671 (C.u t a l) ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {Lr aux_sym_9593 R : ℕ}
    (w : InfinitePlace F)
    (hLr : ∀ t (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.r t)) ≤ Lr)
    (hLc : ∀ t i a (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.c t i a)) ≤ aux_sym_9593)
    (hR : C.aux_sym_5798 * C.aux_sym_10853 * Lr * aux_sym_9593 ≤ R) :
    ∃ t a, (∀ l, P.aux_sym_10671 (C.u t a l) ≠ 0) ∧ ∀ i, w (z.val (f i)) ≤
      R * (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l))) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (aux_sym_63 z (hx b) (hxi b) (P.x_ne b)).2
  have h_step_23679 : 0 < w (z.val (P.x b)) := InfinitePlace.pos_iff.2 hxb
  have h_step_33244 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) h_step_23679.le
  have aux_sym_11019 := aeval_sum_eq_lem_13 P z C hx hxi b
  have aux_sym_8036 : (Finset.univ.filter fun t => C.aux_sym_7565 t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at aux_sym_11019
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') aux_sym_11019.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) aux_sym_8036
  have aux_sym_8993 : C.aux_sym_7565 t = b := (Finset.mem_filter.1 ht).2
  have hden : (C.den : ℝ) ≤ C.aux_sym_5798 * (Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) := by
    calc (C.den : ℝ) = w (C.den : F) := (eq_of_place_lem_76 w _).symm
      _ = w (∑ t' with C.aux_sym_7565 t' = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) := by
          rw [aux_sym_11019]
      _ ≤ ∑ t' with C.aux_sym_7565 t' = b, w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) :=
          w.1.sum_le _ _
      _ ≤ ∑ t' with C.aux_sym_7565 t' = b, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum fun t' ht' => by
            rw [map_mul, map_mul]
            exact mul_le_mul (hLr t' _ h_step_33244) (htmax t' ht') (apply_nonneg _ _) (Nat.cast_nonneg _)
      _ ≤ ∑ _t' : Fin C.aux_sym_5798, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_14859 : (1 : ℝ) ≤ C.den := Nat.one_le_cast.2 C.den_pos
  subst aux_sym_8993
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.aux_sym_7565 t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero, mul_zero] at hden
    linarith
  have aux_sym_4200 := aeval_sum_lem_15 P z C hx hxi hf aux_sym_5952 t
  obtain ⟨a, hga, ha⟩ := prod_ne_zero_lem_3 (⇑w) (map_zero w) (fun x hx => InfinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.aux_sym_10671 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [aux_sym_4200 i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  refine ⟨t, a, fun l h => hga l (by rw [h, aux_sym_290]), fun i => ?_⟩
  have h_step_50477 : 0 ≤ ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l))) := Finset.prod_nonneg fun l _ => apply_nonneg _ _
  have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.aux_sym_10671 (C.u t a' l))) ≤
      C.aux_sym_10853 * (aux_sym_9593 * ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l)))) := by
    calc _ ≤ ∑ a', w (aeval ξ (C.c t i a') * ∏ l, z.val (P.aux_sym_10671 (C.u t a' l))) := w.1.sum_le _ _
      _ ≤ ∑ _a' : Fin C.aux_sym_10853, aux_sym_9593 * ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l))) :=
          Finset.sum_le_sum fun a' _ => by
            rw [map_mul, map_prod]
            exact mul_le_mul (hLc t i a' _ h_step_33244) (ha a') (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
              (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : aeval ξ (C.s t) * z.val (f i) =
      z.val (P.x (C.aux_sym_7565 t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.aux_sym_7565 t)) ^ k)) := by
    field_simp
  rw [aux_sym_4200 i] at h
  have hE : w (aeval ξ (C.s t)) * w (z.val (f i)) = w (z.val (P.x (C.aux_sym_7565 t))) ^ k *
      w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.aux_sym_10671 (C.u t a' l))) := by
    rw [← map_mul, h, map_mul, map_pow]
  have hle : w (z.val (P.x (C.aux_sym_7565 t))) ≤ ⨆ b, w (z.val (P.x b)) :=
    le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.aux_sym_7565 t)
  have hsup : w (z.val (P.x (C.aux_sym_7565 t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
    pow_le_pow_left₀ (apply_nonneg w _) hle k
  have hxk := pow_nonneg (apply_nonneg w (z.val (P.x (C.aux_sym_7565 t)))) k
  have hy0 := apply_nonneg w (z.val (f i))
  have h_step_33797 : ((C.aux_sym_5798 * C.aux_sym_10853 * Lr * aux_sym_9593 : ℕ) : ℝ) ≤ R := Nat.cast_le.2 hR
  calc w (z.val (f i)) ≤ C.den * w (z.val (f i)) := le_mul_of_one_le_left hy0 h_step_14859
    _ ≤ C.aux_sym_5798 * (Lr * w (aeval ξ (C.s t))) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hden hy0
    _ = C.aux_sym_5798 * Lr * (w (aeval ξ (C.s t)) * w (z.val (f i))) := by ring
    _ = C.aux_sym_5798 * Lr * (w (z.val (P.x (C.aux_sym_7565 t))) ^ k *
          w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.aux_sym_10671 (C.u t a' l)))) := by rw [hE]
    _ ≤ C.aux_sym_5798 * Lr * (w (z.val (P.x (C.aux_sym_7565 t))) ^ k *
          (C.aux_sym_10853 * (aux_sym_9593 * ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hxk) (by positivity)
    _ = ((C.aux_sym_5798 * C.aux_sym_10853 * Lr * aux_sym_9593 : ℕ) : ℝ) * w (z.val (P.x (C.aux_sym_7565 t))) ^ k *
          ∏ l, w (z.val (P.aux_sym_10671 (C.u t a l))) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h_step_33797 hsup hxk (Nat.cast_nonneg _)) h_step_50477

end aux_sym_5167.V.AuxNs6103.AuxNs377
