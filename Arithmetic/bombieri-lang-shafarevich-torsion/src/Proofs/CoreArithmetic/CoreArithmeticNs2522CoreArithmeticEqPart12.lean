import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankMatrix
import Proofs.AbelianHeights.CoreArithmeticNs2522Mono
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart16

namespace CoreArithmeticNs2522

open Matrix NumberField Module ArtinGaloisNs2628 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem core_arithmetic_eq_lem_8184 (h : IsWittSubspaceNeZeroPred26 M C) (level : ∀ g, polynomialRingsDef_776 g ∣ M g) (b : ℕ) :
    CoreArithmeticNs1858 fun _ => b := matrix_computable_exists_lem h level b

theorem computable_le_lem {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => sum_le_lem_488 fun g => f (n, g)⟩

theorem core_arithmetic_eq_lem_2684 (h : WittSubspaceNs424.IsComputableExistsPred134) : CoreArithmeticNs1858 id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := computable_exists_lem_2 h
  obtain ⟨S, hS, s⟩ := wittPrimeDef
  have h_computable_hyp_76 : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := computable_le_lem (hM.comp .snd) h_computable_hyp_76
  have matrix_linear_le_lem_368 := computable_eq_lem_782
  have cp : Computable coreArithmeticDef_1242 := by
    unfold coreArithmeticDef_1242
    fun_prop
  obtain ⟨D, cont_deriv_norm_eq_lem_4, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, IsFinrankNeZeroPred (coreArithmeticDef_1242 n + m n) = D n :=
    ⟨_, Computable.comp (f := IsFinrankNeZeroPred) (by unfold IsFinrankNeZeroPred; fun_prop) (ArtinGaloisNs790.LinearRecurrenceNatNs8.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := computable_le_lem (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) h_computable_hyp_76
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (sum_le_lem_488 _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := computable_le_lem
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) h_computable_hyp_76
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      towerConst (D n) * (IsDiscrFinrankMatrixExistsPred8 n n * (IsDiscrFinrankMatrixExistsPred8 n n).factorial + IsDiscrFinrankMatrixExistsPred8 n n + 1) := by
    obtain ⟨P, mvpoly_poly_eq_lem_1628, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, IsDiscrFinrankMatrixExistsPred8 n n = P n := by
      unfold IsDiscrFinrankMatrixExistsPred8
      generalize towerConst = τ, coreArithmeticDef_1242 = d at matrix_linear_le_lem_368 cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize towerConst = τ at matrix_linear_le_lem_368 ⊢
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
  have g₁ : 8 * SchemesCurvesGaloisNs4.dim A ≤ 32 * n := by omega
  have g₄ : 8 * SchemesCurvesGaloisNs4.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := abelian_heights_exists_of_discr_finrank_lem_2 n n K A σ U t u hb hA hK good x
  obtain ⟨j, convex_measure_exists_lem_240, pr⟩ := matrix_linear_exists_of_matrix_lem_58 factor.1
  refine ⟨Ω, j, factor, ?_, convex_measure_exists_lem_240, ?_⟩
  · obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A)
    obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := own _ (coreArithmeticDef_1242 n + m) M₀ h_dvd_hyp_98
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg matrix_linear_eq_lem_10600
    have le : n ≤ IsDiscrFinrankMatrixExistsPred8 n n := le_add_right le_add_self
    exact (z.witt_subspace_prop_of_log_height_finrank_lem M₀ h_dvd_hyp_98 (le_add_left deg) (θ.log_height_le_of_discr_finrank_lem z (hc _ g₁ _ deg)
      (matrix_linear_eq_lem_10600.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (discr_finrank_matrix_iff_lem (b := coreArithmeticDef_1242 n + m) M₀ h_dvd_hyp_98 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (convex_measure_exists_lem_240.power_2.core_arithmetic_prop_of_finrank_lem
    (H := 3 ^ (c * (1 + Y) + D)) M₀ h_dvd_hyp_98 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ => ?_)).mono le_self_add
  · rw [IsFinrankExistsPred2, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [polynomial_rings_ne_zero_of_matrix_abs_lem, ← matrix_linear_eq_of_matrix_lem_554, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg matrix_linear_eq_lem_10600
  rw [← y] at matrix_linear_eq_lem_10600
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    log_height_finrank_ne_zero_lem_10 (θ.log_height_le_of_discr_finrank_lem z (hc _ g₄ _ deg) matrix_linear_eq_lem_10600)⟩

theorem core_arithmetic_prop_of_computable_lem_44 (hβ : Computable β) (f : IsMatrixComputableExistsPred) (q : IsFinrankMatrixComputableExistsPred) (s : CoreArithmeticNs1858 β) :
    IsComputableExistsPred202 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computable_eq_lem_78
  have hH : Computable fun x : ℕ × ℕ => Q (computableDef_24 (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize computableDef_24 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (computableDef_24 (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨h_step_hyp_61992, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, convex_measure_exists_lem_240, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor convex_measure_exists_lem_240 (span.mono (by omega))
    ⟨h_step_hyp_61992, N, hN, ker, fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v core_arithmetic_eq_lem_15176) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.subsetEqualIndicator k₀ r)
    (by omega) k₀ le_add_self fun _ => B.mvpoly_poly_le_of_submodule_lem k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end CoreArithmeticNs2522
