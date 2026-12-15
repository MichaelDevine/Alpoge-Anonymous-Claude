import Proofs.ArtinGalois.CoreArithmeticNs2522DiscrLogLe
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableEq1130
import Proofs.CoreArithmetic.CoreArithmeticNs2522FinrankExists64
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsNe

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K WittSubspaceNs1178 WittSubspaceNs424 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem ArtinGaloisNs2794.log_height_exists_of_finrank_lem {L : Type} [Field L] [NumberField L] (o : ArtinGaloisNs2794 g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < IsMvpolyPolyNeZeroPred g N (1 + abelianHeightsDef_184 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := witt_subspace_exists_lem_184 o.absDef_314 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.artin_galois_eq_zero_of_mvpoly_poly_lem_94 hN N₀ hom.rename_isHomogeneous (k := 1 + abelianHeightsDef_184 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
  obtain ⟨l, hl, l₀, root⟩ := witt_subspace_exists_of_finrank_lem_2 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((matrix_le_lem_192 (o.y j) (f u) (f none)).trans
      (hB ▸ log_height_finrank_ne_zero_lem_10 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem AbelianHeightsNs106.log_height_le_of_finrank_lem (h : AbelianHeightsNs106 g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    CoreArithmeticNs166 g N d (coreArithmeticDef_1804 g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.log_height_exists_of_finrank_lem g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.log_height_le_of_finrank_lem_8 N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have h_eq_hyp_66 := k.tensor_liouville_le_lem_6
  unfold coreArithmeticDef_1804
  generalize IsMvpolyPolyNeZeroPred g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem abelian_heights_prop_lem_88 {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, IsMvpolyPolyFinrankNeZeroPred6 k (e k) (C k))
    (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N (coreArithmeticDef_538 g N)) (N₀ : N ≠ 0) (hN : Even N) : AbelianHeightsNs106 g N d (coreArithmeticDef_1068 e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (wittSubspaceDef_612 g N (coreArithmeticDef_2872 g N d))) := (sum_le_lem_488 (C k) hn.le).trans
    (sum_le_lem_488 (fun k => ((List.range (bound (e k) (wittSubspaceDef_612 g N (coreArithmeticDef_2872 g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := sum_le_lem_488 (fun k => wittSubspaceDef_880 (e k) g N (coreArithmeticDef_2872 g N d)) hk
  have hr : coreArithmeticDef_2872 g N d = d * (IsLogHeightNeZeroPred g N + coreArithmeticDef_1352 d) + 1 := rfl
  unfold coreArithmeticDef_1068
  generalize (List.map (fun k => wittSubspaceDef_880 (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize coreArithmeticDef_2872 g N d = r at hS hW hr ⊢
  generalize coreArithmeticDef_538 g N = c at wittSubspaceDef_534 ⊢
  have h_eq_hyp_66 := k.tensor_liouville_le_lem_6
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.log_height_le_of_finrank_lem_8 N₀ hN hd (m := IsMvpolyPolyNeZeroPred g N W)
  obtain ⟨F, _, _, f, x, hF, matrix_linear_eq_lem_10600, hx⟩ := LogHeightDiscrFinrankStruct18 hd (by positivity) low
  generalize coreArithmeticDef_1352 d = A at matrix_linear_eq_lem_10600 hr
  have rep (j) : PolynomialRingsRepresentsNs (o.i.comp f) (x j) (core_arithmetic_nonempty_lem N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, inf_place_fld_8, q⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero inf_place_fld_8 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.polynomial_rings_eq_lem_3136 hN N₀ (hW hF)).log_height_finrank_le_lem_72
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

theorem abelian_heights_ne_zero_lem_204 : IsComputableNeZeroPred := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, IsMvpolyPolyFinrankNeZeroPred6 k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (abelian_heights_prop_lem_88 h (abelian_heights_ne_zero_lem_286 hN four) N₀ even).log_height_le_of_finrank_lem g₀ N₀ even
    exact ⟨main d, fun h_dvd_hyp_98 h => (main _ (.trans (by decide) h_dvd_hyp_98) h).core_arithmetic_prop_lem_162 N₀ h_dvd_hyp_98 rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨computable_eq_lem_444 .fst hN he hC hd, computable_eq_lem_806 .fst hN he hC hd⟩

end CoreArithmeticNs2522
