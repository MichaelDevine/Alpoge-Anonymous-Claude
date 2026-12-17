module
public import Proofs.WittVector.WittGaloisNumberField
public import Proofs.MvPolynomial.MvpolyMatrixDet155
public import Proofs.WittVector.WittMvpolyPrime2
public import Proofs.WittVector.WittMvpolyMatrixLe5

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.AuxNs2322 aux_sym_5167.aux_sym_10678.AuxNs2143 aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs4538

def auxDef_12691 (g : ℕ) : ℕ := 2 * g * g + 1
def auxDef_8042 (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * auxDef_12691 g) + 1)
def auxDef_6524 (aux_sym_549 : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := aux_sym_549 (g * g) ((auxDef_8042 g + auxDef_12691 g) * g)
def aux_decl_993 (g : ℕ) : ℕ := auxDef_8081 g g (auxDef_12691 g) (auxDef_8042 g) + auxDef_11105 g g (auxDef_12691 g) (auxDef_8042 g)
def auxDef_79 (κ g : ℕ) : ℕ := auxDef_6629 g g (auxDef_12691 g) (auxDef_8042 g) + auxDef_10033 g g (auxDef_12691 g) (auxDef_8042 g) +
  auxDef_7361 g g (auxDef_12691 g) (auxDef_8042 g) + g * aux_decl_993 g + κ
def auxDef_6521 (κ g m : ℕ) : ℕ :=
  auxDef_884 g κ (aux_decl_993 g) (auxDef_79 κ g) (m + 1) (auxDef_3846 ((κ + 1) ^ g)) (auxDef_8042 g) +
    auxDef_26 ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def auxDef_13984 (aux_sym_549 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * auxDef_6521 (auxDef_6524 aux_sym_549 g) g m ^ 2

theorem aux_sym_1680 {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : AuxNs296 k Q' J F) : AuxNs296 k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (AuxNs2274.aux_le_lem_8631 _)).trans (h.2 a)⟩

theorem aux_lem_18836 (hRE : AuxNs649) (h_step_49945 : wittMvpolyLinearMapDef) (aux_sym_9614 : wittMvpolyLinearMapDef_3) (hSC : wittMvpolyLinearMapDef_5)
    (h_step_11403 : wittMvpolySubmoduleDef_15) (h_step_43722 : AuxNs69) (hT : AuxNs210) (hSM : matrixDetSumDef_8) (h3 : submodulePrimeDef_3) (h_step_22260 : mvpolyPrimeCoeffDef_6)
    (aux_sym_9862 : auxDef_8443) (aux_sym_5794 : auxDef_13690) {aux_sym_549 : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → mvpolyPrimeSumDef_6 S N (aux_sym_549 S' N')) : AuxNs917 (auxDef_6524 aux_sym_549) (auxDef_13984 aux_sym_549) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have aux_sym_6568 : n ≤ g := by omega
  have aux_sym_9338 : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have h_step_4425 : auxDef_1877 (Fintype.card σ) n ≤ auxDef_12691 g := by
    have : n - 1 ≤ g := by omega
    unfold auxDef_1877 auxDef_12691
    gcongr
  generalize hθ : auxDef_1877 (Fintype.card σ) n = θ at h_step_4425
  have aux_sym_4870 : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ auxDef_8042 g := by
    unfold auxDef_8042
    gcongr
  have hA := exists_of_witt_mvpoly_lem hRE h_step_49945 aux_sym_9614 hSC h_step_11403 h_step_43722 hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (auxDef_6524 aux_sym_549 g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [auxDef_13984]
  generalize auxDef_6524 aux_sym_549 g = κ at hA ⊢
  have := aux_lem_13959 σ κ
  let : Fintype (auxDef_4999 σ κ) := Fintype.ofFinite _
  have aux_sym_3979 : Fintype.card (auxDef_4999 σ κ) ≤ (κ + 1) ^ g := (card_le_lem_148 σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have h_step_21149 := Nat.mul_le_mul aux_sym_3979 aux_sym_3979
  have cM' := aux_sym_3979.trans (Nat.le_mul_self _)
  have h_step_40811 := Nat.mul_le_mul aux_sym_9338 (by omega : Fintype.card α ≤ g)
  obtain ⟨aux_sym_8232, aux_sym_7198⟩ : ∃ aux_sym_8232, aux_sym_8232 = auxDef_6521 κ g m := ⟨_, rfl⟩
  rw [← aux_sym_7198]
  rw [auxDef_6521] at aux_sym_7198
  have sq : 2 * aux_sym_8232 ≤ 4 * aux_sym_8232 ^ 2 := by nlinarith
  have hC := hB (AuxNs4472 α β σ κ) (aux_sym_3505 β σ κ) (Option φ) n 3 (4 * aux_sym_8232 ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := aux_lem_21115 hT h3 h_step_22260 aux_sym_9862 aux_sym_5794 α β σ φ n k _ κ _ _ (m + 1) _ _ aux_sym_8232 _ _ hn hk m.succ_pos hA
    (of_card_lem_80 hSM σ κ (m + 1) k _ m.succ_pos aux_sym_3979) (aux_lem_24861 (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at aux_sym_4870
      have eg : auxDef_8081 n k θ a + auxDef_11105 n k θ a ≤ aux_decl_993 g := by
        unfold aux_decl_993 auxDef_8081 auxDef_11105
        gcongr
      generalize auxDef_8081 n k θ a + auxDef_11105 n k θ a = E at eg
      have dg : auxDef_6629 n k θ a + auxDef_10033 n k θ a + auxDef_7361 n k θ a + k * E + κ ≤ auxDef_79 κ g := by
        unfold auxDef_79 auxDef_6629 auxDef_10033 auxDef_7361
        gcongr
      refine le_trans ?_ (show auxDef_884 g κ (aux_decl_993 g) (auxDef_79 κ g) (m + 1) (auxDef_3846 ((κ + 1) ^ g)) (auxDef_8042 g) ≤ aux_sym_8232
        by omega)
      unfold auxDef_884
      gcongr)
  generalize B (4 * aux_sym_8232 ^ 2) = T at hM ⊢
  have aux_sym_7269 : T * 5 ≤ T * (4 * aux_sym_8232 ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * aux_sym_8232 ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262
  obtain ⟨H, H0, aux_sym_4628, aux_sym_4240, aux_sym_9913⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (aux_sym_1680 hQ h5) (fun l => aux_sym_1680 hQ (aux_sym_10106 l)) h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262
  exact ⟨H, H0, aux_sym_4628, aux_sym_1680 m.le_succ aux_sym_4240, aux_sym_9913⟩

def aux_sym_8732 (g : ℕ) : ℕ := auxDef_7235 g g (WittMvpolyNs3.bound g g g) g g g g
def auxDef_2424 (g : ℕ) : ℕ := aux_sym_8732 g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem aux_lem_30041 (hT : AuxNs210) (h_step_292 : cardOptionDef_2) (h_step_40869 : mvpolyCoeffOptionDef_2) (h_step_12022 : mvpolyDef_301) (hCD : primeCardDef_2) (h_step_1210 : AuxNs5072)
    (hPR : logSumDef_14) (h_step_12375 : auxDef_13690) : auxDef_2156 auxDef_2424 := by
  classical
  intro aux_sym_10288 aux_sym_7575 hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have aux_sym_6568 : n ≤ g := by omega
  have aux_sym_9338 : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have aux_sym_10146 : Fintype.card ζ ≤ g := by omega
  have aux_sym_10046 : Fintype.card φ ≤ g := by omega
  have pos : 0 < aux_sym_8732 g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have aux_sym_838 : aux_sym_8732 g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + aux_sym_8732 g ≤
      aux_sym_8732 g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := h_step_292 h_step_40869 h_step_12022 hCD h_step_1210 hPR h_step_12375 σ ν ζ φ n k _ (aux_sym_8732 g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => WittMvpolyNs3.card_option_eq_of_mvpoly_lem hT h_step_40869 hn hk D b bi Q₀ R)
    (hM (aux_sym_311 σ ν φ) (aux_sym_2032 ζ φ) (Option σ) φ n (aux_sym_8732 g) (auxDef_2424 g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, auxDef_2424]
      omega))
    (by
      unfold aux_sym_8732 auxDef_7235 WittMvpolyNs3.bound
      gcongr)
  simp only [auxDef_7485, Function.comp]
  generalize aux_sym_7575 (auxDef_2424 g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = auxDef_2424 g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [auxDef_2424] at hS
  have aux_sym_7269 : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (aux_sym_1680 hQ h3)
    (fun f w => aux_sym_1680 hQ (h4 f w)) h5 aux_sym_10106 h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (h_step_21241 w)

end aux_sym_5167.aux_sym_10678.AuxNs239
