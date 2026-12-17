module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Topology.FilterDistLogEq
public import Proofs.Matrix.MatrixDetFilterLe
public import Proofs.Metric.DistNnrealLe8
public import Proofs.General.NnrealEq14
public import Proofs.General.LogSqrt
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodDistLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_lem_4 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      AuxNs243 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (aux_sym_491 / (2 / 5 * h) + 2)
              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (aux_sym_1607 S.st.y + 1) ^ 2) +
                sc.T ^ c)
              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        AuxNs5581 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (aux_sym_491 / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        aux_sym_1607 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) ≤ C * Real.sqrt r * (aux_sym_1607 S.st.y + 1) ∧
        AuxNs462 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, h_step_30410⟩ := MatrixDetNs15.log_nnreal_le_lem_34
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 hr1 hrm hmn h_step_29959 hq hlq h_step_32113 h_step_23884
    hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 hδ hU S
  have h_step_36334 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_step_38262 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have aux_sym_9303 : 1 ≤ Real.log q := by
    have aux_sym_9572 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.aux_sym_5686]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.aux_sym_5686]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_step_12390 : 0 ≤ aux_sym_1607 S.st.y := by
    unfold aux_sym_1607; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_step_31800 := AuxNs5984.aux_le_lem_6835 (by linarith) h_step_6475 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := AuxNs5643.aux_sym_5639 C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o aux_sym_491
    (aux_sym_1607 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.aux_sym_5686 h_step_49494.ge h_step_49494.pow_le h_step_55044.fld_2143 h_step_55044.fld_1990 h_step_49494.hT
    (by exact_mod_cast hr1) hrM h_step_49494.names aux_sym_9303 hlq h_step_32113 h_step_23884 hD0 hD1 hR1 h_step_6475 h_step_6791 h_step_12390 h_step_31800 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨aux_sym_8602, h_step_4953, h_step_5649, hTS, h_step_44833, hδ1, hδ2, hwit⟩, ⟨h_step_25227, h_step_37703⟩, ⟨h_step_36354, hσ1, h_step_52940, h_step_13608, heR, h_step_21329⟩,
      ⟨h_step_44170, h_step_14626, h_step_37858, h_step_18596, hc1, aux_sym_514, hc3⟩, ⟨hs1, aux_sym_4074, h_step_49251⟩, ⟨hfR, h_step_9062, hfo⟩, ⟨aux_sym_875, h_step_19773, h_step_5960, h_step_2717⟩⟩ := N
  have h_step_4520 : AuxStruct74 ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_step_4953, h_step_5649, hTS, h_step_44833, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := FilterDistNs3.log_lem_54 h_step_4520 hr1 (y := S.st.y) (by linarith) hD0 h_step_6475 h_step_25227 h_step_37703 S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_step_1453
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have h_step_47210 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_step_13608
  have h_step_1308 : ∀ v : Option ℤ, AuxNs243 (aux_sym_10207.aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := aux_sym_10207.aux_sym_86.log_lem_4 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') h_step_4520 v 0 (by rw [NNReal.coe_zero, add_zero]; exact h_step_36354) hσ1 h_step_52940 h_step_47210
      (by rw [NNReal.coe_zero, add_zero]; exact heR) h_step_21329 hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((aux_sym_10207.Filter.aux_sym_4323 (aux_sym_10207.Filter.aux_sym_1160 i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, aux_sym_10207.Filter.aux_sym_1160, aux_sym_10207.Filter.aux_sym_4323] <;> ring
  obtain ⟨h_step_3383, h_step_23994⟩ := h_step_30410 w h_step_4520 ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact h_step_44170) aux_sym_491
    (fun v => aux_sym_10207.aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * aux_sym_1607 S.st.y) h_step_14626 h_step_37858 (by positivity) (fun _ => h_step_18596)
    (fun i => h_step_1308 _)
    (fun i => (aux_sym_10207.aux_sym_86.le_of_zmod_nnreal_lem_15 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (FilterDistNs3.sqrt_le_lem_16 r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact aux_sym_514) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at h_step_3383
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have aux_sym_4595 := aux_lem_31831 h_step_4520 (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) aux_sym_4074 h_step_49251 h_step_3383
  rw [hcs] at aux_sym_4595
  have hfin := aux_lem_32701 aux_sym_4595 hfR h_step_9062 hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show aux_sym_1607 (AuxStruct302.smul (10 * r : ℝ≥0)⁻¹ (aux_sym_10207.Filter.nnrealDef_221 ϖ aux_sym_491 _)) ≤ _
    rw [NnrealNs4.eq_of_nnreal_lem_146, hcs]
    refine le_trans ?_ aux_sym_875
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_step_19773
    have hw : ∀ i : Fin 3, AuxNs462 (AuxStruct302.smul (aux_sym_10207.Filter.aux_sym_4323 (aux_sym_10207.Filter.aux_sym_1160 i))
        (aux_sym_10207.aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') (aux_sym_10207.Filter.aux_sym_1160 i) 0 (nnrealDef_57 r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine aux_lem_4921 (of_nnreal_lem_76 _ (aux_sym_10207.aux_sym_86.of_zmod_log_lem_3 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (aux_sym_10207.Filter.aux_sym_1160 i) 0 _ hS')) ?_ (by simp)
      have h_step_19795 : ((aux_sym_10207.Filter.aux_sym_4323 (aux_sym_10207.Filter.aux_sym_1160 i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [aux_sym_10207.Filter.aux_sym_1160, aux_sym_10207.Filter.aux_sym_4323] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h_step_21241 := mul_le_mul_of_nonneg_right h_step_19795 (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have aux_sym_2202 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have h_step_47700 : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := of_nnreal_lem_76 (10 * r : ℝ≥0)⁻¹
      (of_nnreal_lem_76 3 (of_nnreal_lem_179 aux_sym_10207.Filter.aux_sym_11033 aux_sym_2202 (by norm_num) h_step_47700 aux_sym_491 hw))
    refine aux_lem_4921 hm ?_ ?_
    · rw [hcs]; push_cast; linarith [h_step_5960]
    · rw [hcs, hϖ]; push_cast; linarith [h_step_2717]

end aux_sym_10207.AuxNs259
