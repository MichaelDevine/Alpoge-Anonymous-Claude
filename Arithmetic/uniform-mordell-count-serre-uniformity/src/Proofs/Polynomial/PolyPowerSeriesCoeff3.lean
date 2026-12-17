module
public import Proofs.Polynomial.PolyPowerSeriesCoeff2

@[expose] public section

namespace AuxNs3019

open PowerSeries

private def auxDef_8636 (N : ℕ) (e : ℤ) : ℤ :=
  if e ≤ 0 then 100 * e else if e ≤ (N : ℤ) - 2 then 100 * e - 50 else 100 * e - 100

private lemma aux_le_lem_590 (N : ℕ) {a b : ℤ} (h : a ≤ b) :
    auxDef_8636 N a ≤ auxDef_8636 N b := by
  unfold auxDef_8636; split_ifs <;> omega

private lemma aux_le_lem_2659 (N : ℕ) (a b : ℤ) :
    auxDef_8636 N a + auxDef_8636 N b ≤ auxDef_8636 N (a + b) := by
  unfold auxDef_8636; split_ifs <;> omega

private def AuxNs689 (H N M : ℕ) (d c : ℤ) (A : (Polynomial ℚ)⟦X⟧) : Prop :=
  ∀ n ≤ M, polyDef_191 H (auxDef_8636 N ((n : ℤ) - d) + c) (coeff n A)

private noncomputable def aux_decl_557 (k : ℤ) : (Polynomial ℚ)⟦X⟧ :=
  C (Polynomial.C (k : ℚ))

section IntermediateFieldAlgHomStruct2

variable {H N M : ℕ} (hW : polyPowerSeriesCoeffDef_2) (hH : 2 ≤ H)
include hW hH

private lemma AuxNs689.mono {d d' c c' : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (h : AuxNs689 H N M d c A) (hd : d' ≤ d) (hc : c ≤ c') :
    AuxNs689 H N M d' c' A := by
  obtain ⟨hmono, -⟩ := hW H hH
  intro n hn
  refine hmono _ _ _ ?_ (h n hn)
  have := aux_le_lem_590 N (show (n : ℤ) - d ≤ n - d' by omega)
  omega

private lemma AuxNs689.mul (hM : M + 1 ≤ H) {d d' c c' : ℤ}
    {A B : (Polynomial ℚ)⟦X⟧} (hA : AuxNs689 H N M d c A)
    (hB : AuxNs689 H N M d' c' B) :
    AuxNs689 H N M (d + d') (c + c' + 1) (A * B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_46198, -⟩ := hW H hH
  intro k hk
  have := h_step_46198 A B (fun i => auxDef_8636 N ((i : ℤ) - d) + c)
    (fun j => auxDef_8636 N ((j : ℤ) - d') + c')
    (fun k => auxDef_8636 N ((k : ℤ) - (d + d')) + (c + c')) M hM hA hB
    (fun i j _ => by
      have e : (((i + j : ℕ) : ℤ) - (d + d')) = ((i : ℤ) - d) + ((j : ℤ) - d') := by
        push_cast; ring
      simp only [e]
      have := aux_le_lem_2659 N ((i : ℤ) - d) ((j : ℤ) - d')
      omega) k hk
  simpa only [add_assoc] using this

private lemma AuxNs689.add {dA h_step_10505 aux_sym_10311 aux_sym_519 : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : AuxNs689 H N M dA aux_sym_10311 A) (hB : AuxNs689 H N M h_step_10505 aux_sym_519 B)
    (h_step_8017 : d ≤ dA) (h_step_33835 : d ≤ h_step_10505) (h_step_54585 : aux_sym_10311 ≤ c) (h_step_30259 : aux_sym_519 ≤ c) :
    AuxNs689 H N M d (c + 1) (A + B) := by
  have hA' := hA.mono hW hH h_step_8017 h_step_54585
  have hB' := hB.mono hW hH h_step_33835 h_step_30259
  obtain ⟨-, -, -, -, -, aux_sym_1264, -⟩ := hW H hH
  intro n hn
  rw [map_add, ← add_assoc]
  exact aux_sym_1264 _ _ _ (hA' n hn) (hB' n hn)

private lemma AuxNs689.aux_sym_60 {dA h_step_10505 aux_sym_10311 aux_sym_519 : ℤ} (d c : ℤ) {A B : (Polynomial ℚ)⟦X⟧}
    (hA : AuxNs689 H N M dA aux_sym_10311 A) (hB : AuxNs689 H N M h_step_10505 aux_sym_519 B)
    (h_step_8017 : d ≤ dA) (h_step_33835 : d ≤ h_step_10505) (h_step_54585 : aux_sym_10311 ≤ c) (h_step_30259 : aux_sym_519 ≤ c) :
    AuxNs689 H N M d (c + 1) (A - B) := by
  have hA' := hA.mono hW hH h_step_8017 h_step_54585
  have hB' := hB.mono hW hH h_step_33835 h_step_30259
  obtain ⟨-, -, -, -, -, aux_sym_1264, hneg, -⟩ := hW H hH
  intro n hn
  rw [map_sub, sub_eq_add_neg, ← add_assoc]
  exact aux_sym_1264 _ _ _ (hA' n hn) (hneg _ _ (hB' n hn))

private lemma AuxNs689.aux_decl_557 {k : ℤ} (hk : k.natAbs ≤ H) :
    AuxNs689 H N M 0 1 (aux_decl_557 k) := by
  obtain ⟨-, aux_sym_6647, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [AuxNs3019.aux_decl_557, coeff_C]
  split_ifs with h
  · subst h
    simpa [auxDef_8636] using hconst k hk
  · exact aux_sym_6647 _

private lemma AuxNs689.X : AuxNs689 H N M 1 1 (X : (Polynomial ℚ)⟦X⟧) := by
  obtain ⟨-, aux_sym_6647, -, hconst, -⟩ := hW H hH
  intro n hn
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa [auxDef_8636] using hconst 1 (by omega)
  · exact aux_sym_6647 _

private lemma AuxNs689.aux_lem_224 {d c : ℤ} {A : (Polynomial ℚ)⟦X⟧}
    (hA : AuxNs689 H N M d c A) (aux_sym_6589 : ∀ n, N ≤ n → coeff n A = 0) (hNM : N ≤ M)
    (h_step_3066 : N ≤ H) :
    AuxNs689 H N M (d - 1) (c + 1) (derivative A) := by
  obtain ⟨-, aux_sym_6647, -, -, -, -, -, h_step_41487, -⟩ := hW H hH
  intro n hn
  rw [coeff_derivative]
  by_cases h : N ≤ n + 1
  · rw [aux_sym_6589 _ h, zero_mul]
    exact aux_sym_6647 _
  · have hb := h_step_41487 _ ((n + 1 : ℕ) : ℤ) _ (by rw [Int.natAbs_natCast]; omega)
      (hA (n + 1) (by omega))
    have e : (((n + 1 : ℕ) : ℤ) - d) = ((n : ℤ) - (d - 1)) := by push_cast; ring
    rw [e] at hb
    rw [← add_assoc]
    convert hb using 1
    rw [mul_comm]
    congr 1
    simp

end IntermediateFieldAlgHomStruct2

private lemma coeff_eq_zero_of_poly_power_series_lem_2 {N : ℕ} {A : (Polynomial ℚ)⟦X⟧}
    (aux_sym_6589 : ∀ n, N ≤ n → coeff n A = 0) : ∀ n, N ≤ n → coeff n (derivative A) = 0 := by
  intro n hn
  rw [coeff_derivative, aux_sym_6589 (n + 1) (by omega), zero_mul]

private lemma poly_of_power_series_lem_3 (j₀ a b g : ℤ)
    (hj : (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
      (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296)) (ψ : (Polynomial ℚ)⟦X⟧) :
    powerSeriesDef_21 (j₀ : Polynomial ℚ) ψ =
      (aux_decl_557 2 * (derivative ψ * derivative (derivative (derivative ψ))) -
          aux_decl_557 3 * (derivative (derivative ψ) * derivative (derivative ψ))) *
          ((X * (aux_decl_557 a + X)) * (X * (aux_decl_557 a + X))) *
          ((ψ * (aux_decl_557 a + ψ)) * (ψ * (aux_decl_557 a + ψ))) +
        derivative ψ * derivative ψ * (derivative ψ * derivative ψ) *
          (aux_decl_557 1728 * aux_decl_557 g + aux_decl_557 b * ψ + ψ * ψ) *
          ((X * (aux_decl_557 a + X)) * (X * (aux_decl_557 a + X))) -
        derivative ψ * derivative ψ *
          (aux_decl_557 1728 * aux_decl_557 g + aux_decl_557 b * X + X * X) *
          ((ψ * (aux_decl_557 a + ψ)) * (ψ * (aux_decl_557 a + ψ))) := by
  rcases hj with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [powerSeriesDef_21, aux_decl_557] <;> push_cast <;>
    simp only [map_ofNat, map_neg, map_zero, zero_add] <;> ring

theorem aux_lem_11401 : auxDef_9788 := by
  intro hW H N j₀ φ hj hN hH h_step_3066 h0 h1 hk
  have h_step_43708 : 2 ≤ H := by omega
  obtain ⟨hmono, aux_sym_6647, h_step_42629, -⟩ := hW H h_step_43708
  set ψ : (Polynomial ℚ)⟦X⟧ := (trunc N φ : (Polynomial ℚ)⟦X⟧) with h_step_40154
  have aux_sym_6589 : ∀ n, N ≤ n → coeff n ψ = 0 := by
    intro n hn
    rw [h_step_40154, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · omega
    · rfl
  have hψ : AuxNs689 H N (N + 1) 1 0 ψ := by
    intro n hn
    rw [h_step_40154, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hnN
    · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        exact aux_sym_6647 _
      · rw [h1]
        simpa [auxDef_8636] using h_step_42629
      · have := hk n h2 hnN
        convert this using 2
        unfold auxDef_8636
        split_ifs <;> omega
    · exact aux_sym_6647 _
  have hM : N + 1 + 1 ≤ H := by omega
  have hNM : N ≤ N + 1 := by omega
  have h_step_50599 : N ≤ H := by omega
  have h_step_26893 := hψ.aux_lem_224 hW h_step_43708 aux_sym_6589 hNM h_step_50599
  have hv1 := coeff_eq_zero_of_poly_power_series_lem_2 aux_sym_6589
  have h_step_38452 := h_step_26893.aux_lem_224 hW h_step_43708 hv1 hNM h_step_50599
  have h_step_37123 := h_step_38452.aux_lem_224 hW h_step_43708 (coeff_eq_zero_of_poly_power_series_lem_2 hv1) hNM h_step_50599
  obtain ⟨a, b, g, h_step_9005⟩ : ∃ a b g : ℤ,
      (j₀ = 0 ∧ a = -1728 ∧ b = -1968 ∧ g = 1536) ∨
        (j₀ = 1728 ∧ a = 1728 ∧ b = 1488 ∧ g = 1296) := by
    rcases hj with rfl | rfl
    · exact ⟨_, _, _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have ha : a.natAbs ≤ H := by
    rcases h_step_9005 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num <;> omega
  have hb : b.natAbs ≤ H := by
    rcases h_step_9005 with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num <;> omega
  have hg : g.natAbs ≤ H := by
    rcases h_step_9005 with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> norm_num <;> omega
  have hXs : AuxNs689 H N (N + 1) 1 1 X := AuxNs689.X hW h_step_43708
  have hA : AuxNs689 H N (N + 1) 0 1 (aux_decl_557 a) := AuxNs689.aux_decl_557 hW h_step_43708 ha
  have hB : AuxNs689 H N (N + 1) 0 1 (aux_decl_557 b) := AuxNs689.aux_decl_557 hW h_step_43708 hb
  have hG : AuxNs689 H N (N + 1) 0 1 (aux_decl_557 g) := AuxNs689.aux_decl_557 hW h_step_43708 hg
  have h1728 : AuxNs689 H N (N + 1) 0 1 (aux_decl_557 1728) :=
    AuxNs689.aux_decl_557 hW h_step_43708 (by norm_num; omega)
  have h2 : AuxNs689 H N (N + 1) 0 1 (aux_decl_557 2) :=
    AuxNs689.aux_decl_557 hW h_step_43708 (by norm_num; omega)
  have h3 : AuxNs689 H N (N + 1) 0 1 (aux_decl_557 3) :=
    AuxNs689.aux_decl_557 hW h_step_43708 (by norm_num; omega)
  have hD := AuxNs689.aux_sym_60 hW h_step_43708 (-2) 7
    (h2.mul hW h_step_43708 hM (h_step_26893.mul hW h_step_43708 hM h_step_37123))
    (h3.mul hW h_step_43708 hM (h_step_38452.mul hW h_step_43708 hM h_step_38452)) (by omega) (by omega) (by omega) (by omega)
  have h_step_43411 := hXs.mul hW h_step_43708 hM
    (AuxNs689.add hW h_step_43708 0 1 hA hXs (by omega) (by omega) (by omega) (by omega))
  have h_step_43370 := hψ.mul hW h_step_43708 hM
    (AuxNs689.add hW h_step_43708 0 1 hA hψ (by omega) (by omega) (by omega) (by omega))
  have h_step_46398 := h_step_43411.mul hW h_step_43708 hM h_step_43411
  have h_step_41939 := h_step_43370.mul hW h_step_43708 hM h_step_43370
  have aux_sym_9572 := (hD.mul hW h_step_43708 hM h_step_46398).mul hW h_step_43708 hM h_step_41939
  have h_step_32086 := h1728.mul hW h_step_43708 hM hG
  have h_step_34435 := AuxNs689.add hW h_step_43708 0 4
    (AuxNs689.add hW h_step_43708 0 3 h_step_32086 (hB.mul hW h_step_43708 hM hψ)
      (by omega) (by omega) (by omega) (by omega))
    (hψ.mul hW h_step_43708 hM hψ) (by omega) (by omega) (by omega) (by omega)
  have hQx := AuxNs689.add hW h_step_43708 0 4
    (AuxNs689.add hW h_step_43708 0 3 h_step_32086 (hB.mul hW h_step_43708 hM hXs)
      (by omega) (by omega) (by omega) (by omega))
    (hXs.mul hW h_step_43708 hM hXs) (by omega) (by omega) (by omega) (by omega)
  have h_step_11541 := h_step_26893.mul hW h_step_43708 hM h_step_26893
  have aux_sym_10464 := ((h_step_11541.mul hW h_step_43708 hM h_step_11541).mul hW h_step_43708 hM h_step_34435).mul hW h_step_43708 hM h_step_46398
  have aux_sym_9278 := (h_step_11541.mul hW h_step_43708 hM hQx).mul hW h_step_43708 hM h_step_41939
  have aux_sym_3246 := AuxNs689.aux_sym_60 hW h_step_43708 2 27
    (AuxNs689.add hW h_step_43708 2 26 aux_sym_9572 aux_sym_10464 (by omega) (by omega) (by omega) (by omega))
    aux_sym_9278 (by omega) (by omega) (by omega) (by omega)
  rw [poly_of_power_series_lem_3 j₀ a b g h_step_9005 ψ]
  refine hmono _ _ _ ?_ (aux_sym_3246 (N + 1) le_rfl)
  unfold auxDef_8636
  split_ifs <;> omega

end AuxNs3019
