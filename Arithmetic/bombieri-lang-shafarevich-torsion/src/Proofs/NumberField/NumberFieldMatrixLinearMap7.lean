import Proofs.NumberField.NumberFieldMatrixDet11
import Proofs.NumberField.NumberFieldMatrixFinrankExists
import Proofs.Computability.Computable24

namespace AuxNs4304

open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem aux_lem_10568 (h : auxDef_7746 M C) (level : ∀ g, auxDef_8533 g ∣ M g) (b : ℕ) :
    AuxNs3176 fun _ => b := matrix_complex_exists_lem_2 h level b

theorem computable_le_lem {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => list_sum_le_lem_4 fun g => f (n, g)⟩

theorem aux_lem_3599 (h : AuxNs2565.computableDef_110) : AuxNs3176 id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := computable_exists_lem h
  obtain ⟨S, hS, s⟩ := aux_decl_143
  have h_step_43159 : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := computable_le_lem (hM.comp .snd) h_step_43159
  have aux_sym_1771 := computable_lem_507
  have cp : Computable auxDef_5965 := by
    unfold auxDef_5965
    fun_prop
  obtain ⟨D, aux_sym_10316, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, auxDef_743 (auxDef_5965 n + m n) = D n :=
    ⟨_, Computable.comp (f := auxDef_743) (by unfold auxDef_743; fun_prop) (AuxNs1944.aux_sym_7783.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := computable_le_lem (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) h_step_43159
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (list_sum_le_lem_4 _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := computable_le_lem
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) h_step_43159
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      auxDef_5311 (D n) * (auxDef_12525 n n * (auxDef_12525 n n).factorial + auxDef_12525 n n + 1) := by
    obtain ⟨P, aux_sym_6792, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, auxDef_12525 n n = P n := by
      unfold auxDef_12525
      generalize auxDef_5311 = τ, auxDef_5965 = d at aux_sym_1771 cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize auxDef_5311 = τ at aux_sym_1771 ⊢
    exact ⟨fun n => τ (D n) * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c n * (1 + Y n) + D n)) + 1) ^ e n + 16 * n) + 3 ^ (c n * (1 + Y n) + D n),
    by fun_prop, fun n K _ A σ U t u hb (hA : _ ≤ n) hK good x => ?_⟩
  specialize hm n
  specialize hD n
  specialize hc n
  specialize he n
  specialize y n
  beta_reduce
  generalize m n = m, D n = D, c n = c, e n = e, Y n = Y at hm hD hc he y ⊢
  have g₁ : 8 * SchemeGaloisNs.dim A ≤ 32 * n := by omega
  have g₄ : 8 * SchemeGaloisNs.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := number_field_matrix_ne_zero_lem_6 n n K A σ U t u hb hA hK good x
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 factor.1
  refine ⟨Ω, j, factor, ?_, aux_sym_5201, ?_⟩
  · obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A)
    obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := own _ (auxDef_5965 n + m) M₀ h_step_21241
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg aux_sym_8326
    have le : n ≤ auxDef_12525 n n := le_add_right le_add_self
    exact (z.of_number_field_finrank_lem_5 M₀ h_step_21241 (le_add_left deg) (θ.aux_lem_1237 z (hc _ g₁ _ deg)
      (aux_sym_8326.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (number_field_matrix_iff_lem (b := auxDef_5965 n + m) M₀ h_step_21241 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (aux_sym_5201.aux_decl_196.of_number_field_finrank_lem_2
    (H := 3 ^ (c * (1 + Y) + D)) M₀ h_step_21241 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, aux_sym_5846⟩ => ?_)).mono le_self_add
  · rw [listSumDef_2, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [aux_sym_5846, ← complex_iff_of_matrix_lem_3, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg aux_sym_8326
  rw [← y] at aux_sym_8326
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    aux_le_lem_8027 (θ.aux_lem_1237 z (hc _ g₄ _ deg) aux_sym_8326)⟩

theorem of_computable_lem_65 (hβ : Computable β) (f : matrixComplexComputableDef) (q : numberFieldMatrixFinrankDef_11) (s : AuxNs3176 β) :
    computableDef_171 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computable_lem_25
  have hH : Computable fun x : ℕ × ℕ => Q (auxDef_6245 (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize auxDef_6245 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (auxDef_6245 (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨h_step_54887, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, aux_sym_5201, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor aux_sym_5201 (span.mono (by omega))
    ⟨h_step_54887, N, hN, ker, fun v aux_sym_6589 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v aux_sym_6589) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_finrank_le_of_matrix_lem_2 (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.aux_decl_215 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_sym_4565 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end AuxNs4304
