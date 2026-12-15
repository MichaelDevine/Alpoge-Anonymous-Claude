import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart3
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrankPart2
import Proofs.ArtinGalois.CoreArithmeticNs2522CardNormNe
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct552
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumIff92

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K WittSubspaceNs1178 WittSubspaceNs424 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem LogHeightFinrankStruct22 (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : ArtinGaloisNs2794 g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨IsMvpolyPolyNeZeroPred g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := witt_subspace_exists_lem_184 o.absDef_314 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
  obtain ⟨l, hl, l₀, root⟩ := witt_subspace_exists_of_finrank_lem_2 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((matrix_le_lem_192 (o.y j) (f u) (f none)).trans
      (hB ▸ log_height_finrank_ne_zero_lem_10 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem abelian_heights_exists_of_log_abs_lem (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : AbelianHeightsNs106 g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, CoreArithmeticNs166 g N d c P := by
  obtain ⟨m, hm⟩ := LogHeightFinrankStruct22 g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have h_eq_hyp_66 := k.tensor_liouville_le_lem_6
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.log_height_le_of_discr_finrank_lem N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : ArtinGaloisNs2794 g N L)

theorem ArtinGaloisNs2794.abelian_heights_eq_zero_lem_126 : core_arithmetic_nonempty_lem N o.Ω ((0 : ℕ) • o.a) = matrixMatrixDef_44 N o.Ω := _root_.funext fun b => by
  simp [witt_subspace_ne_zero_lem_248 o.absDef_314, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, PolynomialRingsNs1402.torus_fourier_ne_zero_lem, matrixMatrixDef_44]

theorem ArtinGaloisNs2794.polynomial_rings_eq_lem_3136 (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    WittSubspaceNs412 N k o.Ω fun j : Fin (IsMvpolyPolyNeZeroPred g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem ArtinGaloisNs2794.AbelianHeightsNs536.log_height_le_of_finrank_lem_8 [NumberField L] {η : ℝ} (h : o.AbelianHeightsNs536 η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.tensor_liouville_le_lem_6
  refine (h.log_height_le_of_discr_finrank_lem N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem abelian_heights_exists_lem_134 (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (sum_le_lem_488 (C k) hn.le).trans
    (sum_le_lem_488 (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem abelian_heights_exists_lem_186 (h : PolynomialRingsNs106) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, AbelianHeightsNs106 g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := abelian_heights_exists_lem_134 d (fun _ => bound e (wittSubspaceDef_612 g N (IsLogHeightNeZeroPred g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, IsMvpolyPolyNeZeroPred g N (wittSubspaceDef_880 e g N (IsLogHeightNeZeroPred g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨IsLogHeightNeZeroPred g N * m ^ 2 + (IsLogHeightNeZeroPred g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have h_eq_hyp_66 := k.tensor_liouville_le_lem_6
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.polynomial_rings_eq_lem_3136 hN N₀ le_rfl).log_height_finrank_le_lem_72 (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) wittSubspaceDef_534 o.absDef_314
    N₀ hN (fun j => o.core_arithmetic_prop_of_matrix_lem_110 j) (by positivity) (k.log_height_le_of_finrank_lem_8 N₀ hN hd) (o.abelian_heights_eq_zero_lem_126 ▸ o.core_arithmetic_prop_of_matrix_lem_110 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize IsLogHeightNeZeroPred g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem abelian_heights_exists_lem_16 (h : PolynomialRingsNs1034) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, AbelianHeightsNs106 g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := LogHeightDiscrFinrankStruct10 d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (IsLogHeightNeZeroPred g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := abelian_heights_exists_lem_134 d (fun k => bound (e k) (wittSubspaceDef_612 g N r)) C
  obtain ⟨W, hW⟩ := abelian_heights_exists_lem_134 d (fun _ => 1) fun k _ => wittSubspaceDef_880 (e k) g N r
  refine ⟨r * (IsMvpolyPolyNeZeroPred g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have h_eq_hyp_66 := k.tensor_liouville_le_lem_6
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.log_height_le_of_finrank_lem_8 N₀ hN hd (m := IsMvpolyPolyNeZeroPred g N W)
  obtain ⟨F, _, _, f, x, hF, matrix_linear_eq_lem_10600, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : PolynomialRingsRepresentsNs (o.i.comp f) (x j) (core_arithmetic_nonempty_lem N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, inf_place_fld_8, q⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero inf_place_fld_8 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.polynomial_rings_eq_lem_3136 hN N₀ (hW _ hF 0 one_pos)).log_height_finrank_le_lem_72
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add matrix_linear_eq_lem_10600 (Nat.cast_le.2 (hS _ hF n hn))) wittSubspaceDef_534 o.absDef_314 N₀ hN rep (by positivity)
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

theorem abelian_heights_eq_lem_806 : IsAbelianHeightsExistsPred96 := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := wittSubspaceDef_534
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (abelian_heights_exists_lem_16 h (hc g N hN four) N₀ even d).elim fun _ k =>
    abelian_heights_exists_of_log_abs_lem g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := abelian_heights_exists_lem_186 h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => abelian_heights_exists_of_log_abs_lem g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end CoreArithmeticNs2522
