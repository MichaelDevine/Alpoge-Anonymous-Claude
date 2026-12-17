import Proofs.General.AuxLemmas251

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112)
open aux_sym_4157 (ht)

namespace AuxNs4103
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_2100 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)]

omit [NumberField F] in
theorem aux_le_lem_9731 (K : Type) [Field K] [NumberField K] : 0 ≤ numberFieldFinrankLogDef_102 K := by
  unfold numberFieldFinrankLogDef_102
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem le_of_number_field_lem_18 (K : Type) [Field K] [NumberField K] : 0 ≤ aux_sym_7889 K := by
  unfold aux_sym_7889
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), aux_le_lem_9731 K]

theorem aux_sym_1705 (aux_sym_8186 : auxDef_8382) {g : ℕ} (hg : 0 < g) : 0 < aux_sym_217 0 2 g :=
  hg.trans_le (((aux_sym_8186 0).2.2 (aux_sym_6031 0) (aux_sym_8186 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem aux_le_lem_5144 (d : aux_sym_3910 F s r) : 1 ≤ d.aux_sym_226 :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem aux_lt_lem_313 (d : aux_sym_3910 F s r) (aux_sym_5952 : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.logDef_37 := by
  unfold aux_sym_3910.logDef_37 aux_sym_3910.aux_sym_226
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem aux_le_lem_3189 {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem aux_le_lem_5645 {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem le_of_place_exp_lem_8 {φ : Type} (d : aux_sym_3910 F s r) (ch : AuxStruct183 s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.logDef_37) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : AuxNs38 (Fin s ⊕ Fin r)} (aux_sym_6640 : κ.kind ≠ 1) (h_step_38824 : κ.real = true) (aux_sym_4775 : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.aux_sym_3876 ch κ aux_sym_4775 l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [aux_sym_3910.aux_sym_3876, matrixDef_245]
  simp only [aux_sym_6640, aux_sym_3910.aux_sym_9852, h_step_38824, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have aux_sym_9897 : (0 : ℝ) < d.aux_sym_226 := by exact_mod_cast aux_le_lem_5144 d
  by_cases hk : (k : ℕ) < aux_sym_4775 ∧ (k : ℕ) < s
  · refine aux_le_lem_3189 (A := max (d.L ⟨k, hk.2⟩) 0) ?_ aux_sym_9897 ?_
    · simp only [aux_sym_3910.aux_sym_288, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [aux_sym_3910.size, hk, and_self, ↓reduceDIte]
      exact aux_le_lem_5645 hℓ
  · refine aux_le_lem_3189 (A := 0) ?_ aux_sym_9897 ?_
    · simp only [aux_sym_3910.aux_sym_288, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [aux_sym_3910.size, hk, ↓reduceDIte, zero_add]
      exact aux_le_lem_5645 hℓ

omit [NumberField F] in
theorem le_of_matrix_lem_38 (h_step_47252 : matrixDef_112) (h_step_35789 : AuxNs277) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((aux_decl_115 M (matrixDef_161 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((aux_decl_115 M (matrixDef_161 w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold aux_decl_115
  split_ifs with h
  · set τ := matrixDef_161 w M
    obtain ⟨Y, B, h_step_49671⟩ := h_step_35789 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => AuxNs169 M τ p.1 p.2) ⟨(Y, B), h_step_49671⟩
    have hτ : ∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := h_step_47252 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end AuxNs4103
open AuxNs4103

theorem aux_lem_6280 : AuxNs4103 := by
  intro aux_sym_8186 h_step_47252 h_step_35789 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, h_step_24382, -, hKW, -, -, h_step_53399, -, -, aux_sym_5952, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨h_step_26446, h_step_38824, h_step_45076, huw, aux_sym_4200⟩ := hinf w
  have h_step_22970 := (hu true).1
  obtain ⟨h_step_19888, horder⟩ := hC.2.1 (d.aux_sym_6518 w) h_step_26446
    fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.aux_sym_6518 w) j)
  replace h_step_19888 : ch.shape (d.placeDef_23 ch w) = d.aux_sym_6518 w := h_step_19888
  replace horder : ch.order (d.placeDef_23 ch w) =
      fun j : Fin (s + 1) => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.aux_sym_6518 w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans h_step_53399)
  have h_step_21305 : (1 : ℝ) ≤ aux_sym_217 0 2 g := by exact_mod_cast aux_sym_1705 aux_sym_8186 hg
  have h_step_15765 : 0 < d.J := by
    have h1 := aux_le_lem_2100 c
    have h2 := le_of_number_field_lem_18 F
    nlinarith
  have hℓ := aux_lt_lem_313 d h_step_15765 (by omega) (by omega)
  have aux_sym_6640 : (d.aux_sym_6518 w).kind ≠ 1 := by rw [h_step_45076]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixDef_282 ch (d.placeDef_23 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixDef_282 ch (d.placeDef_23 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [aux_sym_3910.matrixDef_282, h_step_19888, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact le_of_matrix_lem_38 h_step_47252 h_step_35789
      (le_of_place_exp_lem_8 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) aux_sym_6640 h_step_38824 j₀)
  have h_step_17731 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824] using huw
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824] using (aux_sym_4200 l).1
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, h_step_45076, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (aux_sym_4200 l).2 using 2
    simp only [pow_one, zpow_add₀ h_step_22970, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_17731.1 _ _ | simp
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_17731.1 _ _ | simp
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, aux_sym_3910.aux_sym_9852, h_step_19888, h_step_38824,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast aux_le_lem_5144 d)
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using h_step_17731.2 q.1 q.2

end aux_sym_5167.AuxNs1036
