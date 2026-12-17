module
public import Proofs.Measure.MeasureZmodDist22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3752

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4137

variable {w : aux_sym_9833.AuxNs1686}

theorem nnreal_card_ne_zero_lem_2 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, AuxNs207.auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : aux_sym_1797 → Box Q, AuxNs2909 X →
      aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y X) ≤
        √(∑ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
              zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y
              (fun o i => X o (auxDef_1851 e π i))) ^ 2 +
          ∑ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_step_26770 J k ν hν hk h_step_33949
    h_step_11153 σ' hσ1 h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ (sc.T ^ c)⁻¹ := h_step_51115.1.1
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_41279 : (0 : ℝ) < σ' := by linarith
  have h_step_19439 : (0 : ℝ≥0) < σ' := by exact_mod_cast h_step_41279
  have aux_sym_6142 : 0 < k := by omega
  have h_step_46564 : Fintype.card (Pl ⊕ h_step_43816) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_step_19766 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_37023 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_step_19766
  set M := max 1 (Fintype.card (Pl ⊕ h_step_43816)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h_step_11737 : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast h_step_46564)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have h_step_10213 : Fintype.card (Pl ⊕ h_step_43816) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have h_step_31787 : R' ≤ R := Nat.div_le_self R M
  have h_step_11994 : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ h_step_41279]
    have h_step_298 : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left h_step_11737 (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have aux_sym_7803 : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have aux_sym_4670 : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left aux_sym_4670 h_step_41279.le
    nlinarith
  set aux_sym_4195 : ∀ α, AuxStruct302 w (ZMod (Q α)) := fun α => (J α).toAuxStruct96.toAuxStruct302 with h_step_49881
  set X' : aux_sym_1797 → ∀ x, zmodDef_19 e Q x := fun o => aux_sym_2044 e Q (X o) with h_step_35387
  have hX' : AuxNs2909 X' := aux_lem_9781 e hX
  have hUx : ∀ x, AuxNs2909 (fun o => X' o x) := fun x => (aux_iff_lem_1763.mp hX').1 x
  set z : Fin k → ∀ x, AuxStruct302 w (zmodDef_19 e Q x) := fun v => zmodDef_33 e aux_sym_4195 (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have h_step_2299 : ∀ v x, AuxNs207.AuxNs5581 (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact of_nnreal_lem_83 (fun i => J (auxDef_1851 e π i)) (ν v) h_step_11994
    · exact of_nnreal_lem_222 (J (e (.inr j))) (by linarith [h_step_11994, h_step_41943, hT])
  have hA : (AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e aux_sym_4195 (ν v)).Y X =
      (AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => AuxStruct302.aux_decl_151 (z v)).Y X' := of_zmod_nnreal_lem_22 e aux_sym_4195 hν (s, 1) σ' R X hX
  have hB := AuxNs207.card_of_nnreal_lem_3 hν hs aux_sym_6142 h_step_19439 h_step_10213 z h_step_2299 X' hX'
  let F' : ∀ x, AuxStruct302 w (zmodDef_19 e Q x) := fun x => match x with
    | .inl π => AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => aux_sym_4195 (e (.inr j))
  have h_step_25825 : ∀ x, dist ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) h_step_41279.le
    have h_step_6475 : 0 ≤ o := by positivity
    rcases x with π | j
    · have := AuxNs207.of_nnreal_lem_19 hν hs aux_sym_6142 h_step_19439 h_step_31787 (fun v => z v (.inl π))
        (fun v => h_step_2299 v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := AuxNs207.of_nnreal_lem_450 hν hs aux_sym_6142 h_step_19439 (y := aux_sym_4195 (e (.inr j))) (h_step_2299 ⟨0, aux_sym_6142⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((AuxStruct302.aux_decl_151 fun x => AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y X') ((AuxStruct302.aux_decl_151 F').Y X') ≤
      Fintype.card (Pl ⊕ h_step_43816) * (4 * o + 22 / σ') := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ h_step_43816)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => h_step_25825 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_13280 : aux_sym_2804 ((AuxStruct302.aux_decl_151 F').Y X') ^ 2 = ∑ x, aux_sym_2804 ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (AuxStruct302.aux_decl_151 F').Y X' = aux_sym_5526 (Finset.univ : Finset (Pl ⊕ h_step_43816)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      list_sum_eq_lem_11 hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, aux_sym_2804 ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
              zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y
              (fun o i => X o (auxDef_1851 e π i))) ^ 2 +
          ∑ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have h_step_44749 : aux_sym_2804 ((AuxStruct302.aux_decl_151 F').Y X') = √(∑ π, aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
                 zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y
                 (fun o i => X o (auxDef_1851 e π i))) ^ 2 +
          ∑ i, aux_sym_2804 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← h_step_13280]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have h_step_35581 : aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e aux_sym_4195 (ν v)).Y X) ≤
      aux_sym_2804 ((AuxStruct302.aux_decl_151 F').Y X') + dist ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => AuxStruct302.aux_decl_151 (z v)).Y X')
        ((AuxStruct302.aux_decl_151 fun x => AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((AuxStruct302.aux_decl_151 fun x => AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y X') ((AuxStruct302.aux_decl_151 F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => AuxStruct302.aux_decl_151 (z v)).Y X')
      ((AuxStruct302.aux_decl_151 fun x => AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((AuxStruct302.aux_decl_151 fun x => AuxNs207.aux_sym_5632 hν (s, 1) σ' R' fun v => z v x).Y X') ((AuxStruct302.aux_decl_151 F').Y X') 0]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := aux_le_lem_4111 sc.T hT hc
  have h_step_15435 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_step_46564
  have h_step_161 : (0 : ℝ) ≤ Fintype.card (Pl ⊕ h_step_43816) := by positivity
  have h_step_1806 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_step_43816)) + Fintype.card (Pl ⊕ h_step_43816) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (h_step_15435.trans h_step_37023) h_step_14050 he0.le aux_sym_4786.le
    have e2 : 44 * (Fintype.card (Pl ⊕ h_step_43816) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) h_step_41279.le
    have aux_sym_7858 : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_step_43816)) + Fintype.card (Pl ⊕ h_step_43816) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ h_step_43816) * sc.e) + 44 * Fintype.card (Pl ⊕ h_step_43816) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [aux_sym_7858]
    linarith
  calc aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e aux_sym_4195 (ν v)).Y X)
      ≤ aux_sym_2804 ((AuxStruct302.aux_decl_151 F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ h_step_43816)) +
          Fintype.card (Pl ⊕ h_step_43816) * (4 * o + 22 / σ') := by linarith [h_step_35581, hAB, hBC]
    _ ≤ _ := by rw [h_step_44749]; linarith [h_step_1806]

end aux_sym_10207.AuxNs3752

