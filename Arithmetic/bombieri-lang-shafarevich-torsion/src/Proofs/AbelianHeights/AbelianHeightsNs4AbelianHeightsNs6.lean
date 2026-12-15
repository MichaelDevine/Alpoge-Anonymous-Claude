import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightExists

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K WittSubspaceNs1178 WittSubspaceNs424 MvPolynomial NumberField Height Module

namespace AbelianHeightsNs54

structure AbelianHeightsNs6 (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → MatrixLinearNs1568 (Fin g) N → L
  absDef_314 : MatrixLinearNs1282 Ω
  core_arithmetic_prop_of_matrix_lem_110 : ∀ j, PolynomialRingsRepresentsNs i (y j) (core_arithmetic_nonempty_lem N Ω (j • a))
  polynomial_rings_eq_lem_3136 : WittSubspaceNs412 N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem AbelianHeightsNs6.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (o : AbelianHeightsNs6 g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < IsMvpolyPolyNeZeroPred g N m, eval (core_arithmetic_nonempty_lem N o.Ω (j • o.a)) Q = 0) (x) : eval (core_arithmetic_nonempty_lem N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.polynomial_rings_eq_lem_3136 Q n (hn.trans hm) hQ ((artin_galois_lt_lem_900 o.absDef_314 hN id hQ).polynomial_rings_eq_zero_lem_510 o.absDef_314 hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem AbelianHeightsNs6.abelian_heights_eq_zero_lem_126 (o : AbelianHeightsNs6 g N D L) : core_arithmetic_nonempty_lem N o.Ω ((0 : ℕ) • o.a) = matrixMatrixDef_44 N o.Ω :=
  _root_.funext fun b => by simp [witt_subspace_ne_zero_lem_248 o.absDef_314, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, PolynomialRingsNs1402.torus_fourier_ne_zero_lem, matrixMatrixDef_44]

theorem AbelianHeightsNs6.abelian_heights_eq_lem_682 (o : AbelianHeightsNs6 g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    WittSubspaceNs412 N m o.Ω fun j : Fin (IsMvpolyPolyNeZeroPred g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem abelian_heights_le_lem_88 [NumberField L] {y : ℕ → MatrixLinearNs1568 (Fin g) N → L} {η : ℝ} (h : IsLogHeightEventuallyPred y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem AbelianHeightsNs6.log_height_le_of_discr_finrank_lem [NumberField L] (o : AbelianHeightsNs6 g N D L) {η : ℝ} (h : IsLogHeightEventuallyPred o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := log_height_finrank_le_of_matrix_lem o.absDef_314 N₀ hN (o.core_arithmetic_prop_of_matrix_lem_110 n) (mul_smul 2 n o.a ▸ o.core_arithmetic_prop_of_matrix_lem_110 (2 * n))
    (zero_smul ℕ o.a ▸ o.core_arithmetic_prop_of_matrix_lem_110 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem AbelianHeightsNs6.log_height_le_of_finrank_lem_8 [NumberField L] (o : AbelianHeightsNs6 g N D L) {η : ℝ} (h : IsLogHeightEventuallyPred o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := abelian_heights_le_lem_88 h
  refine (o.log_height_le_of_discr_finrank_lem h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem AbelianHeightsNs6.log_height_exists_of_finrank_lem [NumberField L] (o : AbelianHeightsNs6 g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + abelianHeightsDef_184 (3 ^ (H + d)) ≤ D) :
    ∃ j < IsMvpolyPolyNeZeroPred g N (1 + abelianHeightsDef_184 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := witt_subspace_exists_lem_184 o.absDef_314 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hN N₀ hom.rename_isHomogeneous (m := 1 + abelianHeightsDef_184 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
  obtain ⟨l, hl, l₀, root⟩ := witt_subspace_exists_of_finrank_lem_2 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((matrix_le_lem_192 (o.y j) (f u) (f none)).trans
      (hB ▸ log_height_finrank_ne_zero_lem_10 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem AbelianHeightsNs6.log_height_le_of_finrank_lem [NumberField L] {c : ℕ} (o : AbelianHeightsNs6 g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + abelianHeightsDef_184 (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : IsLogHeightEventuallyPred o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ coreArithmeticDef_1804 g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.log_height_exists_of_finrank_lem g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.log_height_le_of_finrank_lem_8 k N₀ hN hd ⟨j, hj⟩
  have h_eq_hyp_66 := abelian_heights_le_lem_88 k
  unfold coreArithmeticDef_1804
  generalize IsMvpolyPolyNeZeroPred g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem AbelianHeightsNs6.log_height_le_of_finrank_lem_16 [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, IsMvpolyPolyFinrankNeZeroPred6 k (e k) (C k))
    (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N (coreArithmeticDef_538 g N)) (N₀ : N ≠ 0) (hN : Even N) (o : AbelianHeightsNs6 g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => wittSubspaceDef_880 (e k) g N (coreArithmeticDef_2872 g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : IsLogHeightEventuallyPred o.y η) : logHeight (o.y 0) ≤ coreArithmeticDef_1068 e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (wittSubspaceDef_612 g N (coreArithmeticDef_2872 g N d))) := (sum_le_lem_488 (C k) hn.le).trans
    (sum_le_lem_488 (fun k => ((List.range (bound (e k) (wittSubspaceDef_612 g N (coreArithmeticDef_2872 g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := sum_le_lem_488 (fun k => wittSubspaceDef_880 (e k) g N (coreArithmeticDef_2872 g N d)) hk
  have hr : coreArithmeticDef_2872 g N d = d * (IsLogHeightNeZeroPred g N + coreArithmeticDef_1352 d) + 1 := rfl
  unfold coreArithmeticDef_1068
  generalize (List.map (fun k => wittSubspaceDef_880 (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize coreArithmeticDef_2872 g N d = r at hS hW hr ⊢
  generalize coreArithmeticDef_538 g N = c at wittSubspaceDef_534 ⊢
  have h_eq_hyp_66 := abelian_heights_le_lem_88 k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.log_height_le_of_finrank_lem_8 k N₀ hN hd (m := IsMvpolyPolyNeZeroPred g N W)
  obtain ⟨F, _, _, f, x, hF, matrix_linear_eq_lem_10600, hx⟩ := LogHeightDiscrFinrankStruct18 hd (by positivity) low
  generalize coreArithmeticDef_1352 d = A at matrix_linear_eq_lem_10600 hr
  have rep (j) : PolynomialRingsRepresentsNs (o.i.comp f) (x j) (core_arithmetic_nonempty_lem N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, inf_place_fld_8, q⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero inf_place_fld_8 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.abelian_heights_eq_lem_682 hN N₀ (hW hF) hD).log_height_finrank_le_lem_72
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add matrix_linear_eq_lem_10600 (Nat.cast_le.2 (hS hF hn))) wittSubspaceDef_534 o.absDef_314 N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.abelian_heights_eq_zero_lem_126 ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (IsMvpolyPolyNeZeroPred g N W) = m at this ⊢
  generalize IsLogHeightNeZeroPred g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

end AbelianHeightsNs54

theorem abelian_heights_ne_zero_lem_124 : AbelianHeightsNs54 := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four h_step_hyp_61992 hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : AbelianHeightsNs54.AbelianHeightsNs6 g N (abelianHeightsDef_560 e C g N d) L := ⟨Ω, a, i, y, h_step_hyp_61992, hy, T⟩
  have zero := o.log_height_le_of_finrank_lem_16 (fun t _ => h t) (abelian_heights_ne_zero_lem_286 hN four) N₀ even
    (by unfold abelianHeightsDef_560; exact Nat.le_add_right _ _) hd k
  refine ⟨o.log_height_le_of_finrank_lem g₀ N₀ even (by unfold abelianHeightsDef_560; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.log_height_le_of_discr_finrank_lem k N₀ even j).trans ?_
  gcongr

end CoreArithmeticNs2522.AbelianHeightsNs4
