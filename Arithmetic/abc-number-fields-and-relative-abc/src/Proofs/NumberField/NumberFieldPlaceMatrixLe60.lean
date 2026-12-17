import Proofs.NumberField.NumberFieldPlaceMvpoly144
import Proofs.NumberField.NumberFieldPlaceMatrixMono4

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

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.AuxNs108 aux_sym_5167.AuxNs108.AuxNs3317 AuxNs5225
open aux_sym_5167.One (lead matrixDef_112)

namespace AuxNs1958
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem le_of_place_lem_119 {w : FinitePlace F} {κ : AuxNs38 (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_step_3829 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (matrixDef_245 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrix_eq_lem_28 (Int.cast_ne_zero.2 (h_step_3829 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixDef_245, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixDef_89,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact aux_le_lem_6103 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [matrixDef_245, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem le_of_matrix_lem_38 (h_step_47252 : matrixDef_112) (h_step_35789 : AuxNs277) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((aux_decl_115 M (matrixDef_161 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((aux_decl_115 M (matrixDef_161 w M)).2 i k) ≤ 1 := by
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
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end AuxNs1958
open AuxNs1958

theorem aux_lem_8288 : AuxNs1958 := by
  intro h_step_47252 h_step_35789 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨h_step_26446, h_step_38824, -, huw, aux_sym_4200, aux_sym_3753⟩ := hfin w
  have h_step_22970 := (hu false).1
  obtain ⟨h_step_19888, horder⟩ := hC.2.1 (d.κ₁ w) h_step_26446
    fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.κ₁ w) j)
  replace h_step_19888 : ch.shape (d.placeDef_4 ch w) = d.κ₁ w := h_step_19888
  replace horder : ch.order (d.placeDef_4 ch w) =
      fun j : Fin (s + 1) => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (matrixDef_245 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    le_of_place_lem_119 h_step_22970 huw h_step_26446.2.2 fun h => (aux_sym_3753 h).2
  have hM : ∀ (aux_sym_4775 : ℕ) l aux_sym_2730, w (d.aux_sym_3876 ch (d.κ₁ w) aux_sym_4775 l aux_sym_2730) ≤ 1 := by
    intro aux_sym_4775 l aux_sym_2730
    simp only [aux_sym_3910.aux_sym_3876, h_step_38824, aux_sym_3910.aux_sym_9852, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (aux_sym_2730 : ℕ) < aux_sym_4775 ∧ (aux_sym_2730 : ℕ) < s
    · simpa [Matrix.mul_apply, aux_sym_3910.aux_sym_288, hk] using (hMin.2.2.1 l ⟨aux_sym_2730, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, aux_sym_3910.aux_sym_288, hk] using hΦ l (ch.π aux_sym_4775 aux_sym_2730)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [aux_sym_3910.matrixDef_282, h_step_19888, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact le_of_matrix_lem_38 h_step_47252 h_step_35789 (fun x y => w.add_le x y) (hM j₀)
  have h_step_17731 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824] using huw
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824] using (aux_sym_4200 l).1
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (aux_sym_4200 l).2 using 2
    by_cases aux_sym_969 : (d.κ₁ w).kind = 2 <;>
      simp only [aux_sym_969, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_step_22970, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_17731.1 _ _ | simp
  · simp only [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, h_step_19888, h_step_38824, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_17731.1 _ _ | simp
  · simp [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77, aux_sym_3910.aux_sym_9852, h_step_19888, h_step_38824]
  · simpa [aux_sym_3711.aux_sym_201, aux_sym_3910.aux_sym_8509, aux_sym_3910.aux_sym_77] using h_step_17731.2 q.1 q.2

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

namespace AuxNs3639
variable {F : Type} [Field F]

theorem ne_zero_of_matrix_lem_2 (hD : AuxNs277) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (aux_decl_115 M τ).2 i i ≠ 0 := by
  unfold aux_decl_115
  split_ifs with h
  · obtain ⟨Y, B, h_step_49671⟩ := hD F ι n M τ h
    have hF : AuxNs169 M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => AuxNs169 M τ p.1 p.2)
      ⟨(Y, B), h_step_49671⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_lem_43 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (aux_sym_6589 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos aux_sym_6589).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem aux_lem_29532 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_of_number_field_place_lem [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem aux_le_lem_1066 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem aux_eq_lem_6413 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end AuxNs3639

open AuxNs3639 in
theorem aux_lem_6008 : AuxNs3639 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, h_step_43670, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, h_step_52772⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_step_31185.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixDef_282 ch f j).2 i i ≠ 0 := fun f i =>
    ne_zero_of_matrix_lem_2 hD _ _ i
  have h_step_29513 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_282 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have aux_sym_3318 : (0 : ℕ) < d.aux_sym_226 := Nat.ceil_pos.2 (Real.exp_pos _)
  have aux_sym_6589 : ∀ a, d.aux_sym_9852 a ≠ 0 := by
    intro a
    cases a
    · simp [aux_sym_3910.aux_sym_9852]
    · simp [aux_sym_3910.aux_sym_9852, aux_sym_3318.ne']
  have aux_sym_5417 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.aux_sym_77 ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_282 ch f j).2 i i)) -
        ((ch.shape f).aux_sym_308 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.aux_decl_196 j * Real.log (w (d.aux_sym_9852 (ch.shape f).real))) := by
    intro w f
    have h1 := log_lem_43 w hX (h_step_29513 f) (hu (ch.shape f).real).1 (aux_sym_6589 (ch.shape f).real) d.D
      (d.T - 2 * d.aux_sym_3781 j - 1) ((ch.shape f).aux_sym_308 d.D d.W) (d.aux_decl_196 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_282 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_282 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_step_5310 : ∀ v, ch.shape (d.placeDef_23 ch v) = d.aux_sym_6518 v := fun v =>
    (hC.2.1 (d.aux_sym_6518 v) (hinf v).1 _).1
  have h_step_7453 : ∀ w, ch.shape (d.placeDef_4 ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_step_52564 : ∀ v : InfinitePlace F,
      Real.log (v ((d.aux_sym_77 ch e).β (some j) (d.placeDef_23 ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixDef_282 ch (d.placeDef_23 ch v) j).2 i i)) -
          ((d.aux_sym_6518 v).aux_sym_308 d.D d.W * Real.log (v (d.u true)) + d.aux_decl_196 j * -d.logDef_37) := by
    intro v
    have h1 := aux_sym_5417 v.1 (d.placeDef_23 ch v)
    have h2 : v.1 (d.aux_sym_9852 true) = ((d.aux_sym_226 : ℕ) : ℝ)⁻¹ := by
      simp only [aux_sym_3910.aux_sym_9852, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.aux_sym_226)
    rw [h_step_5310 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_step_37242 : ∀ w : FinitePlace F,
      Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) -
          (d.κ₁ w).aux_sym_308 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := aux_sym_5417 w.1 (d.placeDef_4 ch w)
    have h2 : w.1 (d.aux_sym_9852 false) = 1 := by simp [aux_sym_3910.aux_sym_9852]
    rw [h_step_7453 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_step_35875 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixDef_282 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_step_35875.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have h_step_1003 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_step_35875.mem_toFinset.2 hw)))
  have h_step_44532 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixDef_282 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_step_49668 : ∀ w ∉ S, (((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [AuxNs38.aux_sym_308, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_of_number_field_place_lem (h_step_44532 _ i) hw
  have h_step_27898 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))) =
      ∑ w ∈ T, Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_step_41654 => hw ?_
    beta_reduce
    rw [h_step_37242 w, log_eq_zero_of_number_field_place_lem h_step_1003 h_step_41654, hGf w h_step_41654,
      h_step_49668 w fun h => h_step_41654 (hST h)]
    ring
  have h_step_48219 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_step_41654 => hw (hGf w h_step_41654)
  have aux_sym_10280 := aux_lem_29532 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.aux_sym_77 ch e).β (some j) (d.placeDef_23 ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixDef_282 ch (d.placeDef_23 ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.aux_sym_6518 v).aux_sym_308 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) (d.aux_decl_196 j * d.logDef_37)
    (fun v _ => by rw [h_step_52564 v]; ring)
  have E2 := aux_lem_29532 T
    (fun w : FinitePlace F => Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_step_37242 w]; ring)
  have aux_sym_3736 : ∑ w ∈ T, ((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ h_step_53232 => by rw [h_step_49668 w h_step_53232, zero_mul]).symm
  have aux_sym_2639 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_step_1003, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have aux_sym_6929 : d.aux_sym_5421 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixDef_282 ch (d.placeDef_23 ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i))) := by
    rw [aux_sym_3910.aux_sym_5421, h_step_48219]
  have aux_sym_3065 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_12408 : 0 ≤ aux_decl_52 d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : aux_decl_52 d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : aux_decl_52 d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.aux_sym_6518 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_step_43670 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have h_step_9445 := aux_le_lem_1066 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_step_33369 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (aux_decl_52 d S / finrank ℚ F)
    (d.aux_sym_5421 ch j / finrank ℚ F) h_step_12408 hR1 (by linarith [h_step_9445])
  have h_step_17374 := mul_le_mul_of_nonneg_left h_step_33369 hd.le
  rw [aux_eq_lem_6413 hd.ne'] at h_step_17374
  have aux_sym_5308 := congrArg (fun z : ℝ => (d.D : ℝ) * z) aux_sym_2639
  have aux_sym_9796 := congrArg (fun z : ℝ => ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) * z) aux_sym_6929
  simp only [mul_add, mul_zero, mul_neg] at aux_sym_5308 aux_sym_9796
  rw [numberFieldPlaceLogDef_2, h_step_27898, aux_sym_10280, E2, aux_sym_3736, aux_sym_3065]
  unfold aux_decl_52 at h_step_17374
  linarith

end aux_sym_5167.AuxNs1036

end
