import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.NumberField.NumberFieldMvpolyFinrank50
set_option autoImplicit false

open aux_sym_4033.aux_sym_6445 MvPolynomial in
theorem aux_sym_4033.aux_lem_11770 : aux_sym_4033.auxDef_9113 → aux_sym_4033.derivationMvpolyMatrixDef_4 → aux_sym_4033.numberFieldIdealFinsetDef_2 → aux_sym_4033.auxDef_317 := by
  intro el aux_sym_6682 aux_sym_3428 n d r d2
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, h₁⟩ := aux_sym_3790 fun l => aux_sym_2759 (Fin n) (e.φ l)
  obtain ⟨c₂, h₂⟩ := aux_sym_3790 fun p : Fin e.s × Fin n × Fin n => aux_sym_3268 (e.G p.1 p.2.1 p.2.2)
  obtain ⟨c, c0, l₁, l₂⟩ : ∃ c, 1 ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c := ⟨c₁ + c₂ + 1, by omega, by omega, by omega⟩
  refine ⟨(n + 1) * c ^ (r + 1) + ((finsetDef_141 n d).card * d + 1) * c * (r + 1), fun L _ _ F H hr H1 hom aux_sym_10448 sz => ?_⟩
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := den (by omega) hom fun α => (sz α).1
  obtain ⟨M, hM⟩ : ∃ M, M = H ^ ((finsetDef_141 n d).card * d + 1) := ⟨_, rfl⟩
  have aux_sym_1090 : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have aux_sym_7922 : M ≤ c * M ^ c := by simpa using mono aux_sym_1090 c0 c0
  have aux_sym_10729 := aux_sym_1090.trans aux_sym_7922
  have h_step_2207 : (c * M ^ c) ^ (r + 1) ≤ (n + 1) * (c * M ^ c) ^ (r + 1) := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have T := mono H1 (Nat.le_add_right ((n + 1) * c ^ (r + 1)) (((finsetDef_141 n d).card * d + 1) * c * (r + 1))) (Nat.le_add_left _ _)
  rw [pow_mul H, pow_mul H, ← hM, Nat.cast_mul, Nat.cast_succ n, Nat.cast_pow, mul_assoc, ← mul_pow] at T
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 aux_sym_3389.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg aux_sym_8407 d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have aux_sym_8008 : mvpolyDef_82 (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact aux_sym_10448 k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact aux_sym_6691 α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co aux_sym_8008 it hom' ⊢
  obtain ⟨l, aux_sym_6643⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' aux_sym_8008
  have aux_sym_6371 : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from eval₂_mem (fun _ _ => intCast_mem _ _) it
  have aux_sym_10539 := fun ι : L →+* ℂ => ((aux_sym_6682 n L F').2.2.2.2.2.1 ℂ ι).2.2.2.1
  have aux_sym_9191 : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← aux_sym_10539 ι]
    exact (h₁ l).le l₁ _ 0 M aux_sym_1090 (co ι) (by simp)
  obtain ⟨D, aux_sym_1531, ⟨z, aux_sym_2279, hz⟩, hD⟩ := aux_sym_2804 hr (aux_sym_6371 _) aux_sym_6643 aux_sym_10729 aux_sym_9191
  refine ⟨D, aux_sym_3389, aux_sym_1531, ?_, it, fun O x aux_sym_8180 ⟨i, hi⟩ => ?_, fun ι => ⟨fun α => (co ι α).trans (aux_sym_7922.trans ((le_self_pow₀ aux_sym_10729 r.succ_ne_zero).trans (h_step_2207.trans T))),
    aux_sym_5438 (fun j => (hom'.map ι).pderiv) (by omega) (by positivity) fun x i x1 aux_sym_6817 => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (h_step_2207.trans T))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (aux_sym_9191 ι) (by positivity)
  · have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h => (aux_sym_3428.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
    have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F' hom' l i)
    simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
    by_contra g
    have s := O.valuation.map_sum_lt (s := Finset.univ) (f := fun j => eval x (map (val F') (e.G l i j)) * eval x (pderiv j F'))
      ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 aux_sym_1531.ne' : (D : L) ≠ 0)) fun j _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (aux_sym_6371 _)) aux_sym_8180))).trans_lt
          (not_le.1 fun a => g ⟨j, a⟩)
    rw [← q, hz, map_mul] at s
    exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z aux_sym_2279)))
  · have q := congrArg (eval x) (e.cert ℂ (map ι F') (hom'.map ι) l i)
    simp only [map_mul, map_pow, eval_C, eval_X, aux_sym_6817, one_pow, mul_one, map_sum, aux_sym_10539] at q
    have s : ‖ι (val F' (e.φ l))‖ ≤ ∑ _j : Fin n, c * M ^ c * ‖fun j => eval x (pderiv j (map ι F'))‖ := by
      rw [q]
      refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul ((h₂ (l, i, j)).le l₂ _ x M aux_sym_1090 (co ι) x1) ?_ (norm_nonneg _) (by positivity))
      exact norm_le_pi_norm (fun j => eval x (pderiv j (map ι F'))) j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    refine le_trans ?_ (mul_le_mul_of_nonneg_right T (norm_nonneg _))
    refine (((Nat.one_le_cast (α := ℝ)).2 aux_sym_1531).trans (hD ι)).trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
    have t0 := mul_nonneg (pow_nonneg (zero_le_one.trans aux_sym_10729) (r + 1)) (norm_nonneg fun j => eval x (pderiv j (map ι F')))
    generalize (c : ℝ) * M ^ c = B at t0 ⊢
    rw [pow_succ] at t0 ⊢
    linarith
