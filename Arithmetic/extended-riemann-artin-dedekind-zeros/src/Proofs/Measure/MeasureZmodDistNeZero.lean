module
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureZmodDist58
public import Proofs.Measure.MeasureZmodDistLe42
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Metric.DistNnrealFinset13
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4137

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs3428

theorem log_nnreal_ne_zero_lem (hS : expNnrealDef_4) (c₁ : ℕ) :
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
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_6129 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
               (fun o => zmodDef_292 (B' o) (Z o))) (aux_sym_9505 w.A.toAuxStruct53 B') ≤
        ∑ π, aux_sym_6129 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
              zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y
              (fun o => zmodDef_292 (fun i => B' o (auxDef_1851 e π i)) (fun i => Z o (auxDef_1851 e π i))))
            (aux_sym_9505 w.A.toAuxStruct53 fun o i => B' o (auxDef_1851 e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_step_26770 J k ν hν aux_sym_9068 h_step_33949
    h_step_11153 σ' hσ' h_step_31535 h_step_16452 hΛ R hR1 h_step_2433 s aux_sym_2202 hs B' Z h_step_10233
  have h_step_18627 : cf ≤ c := le_trans (le_max_left _ _) hc
  have h_step_30112 : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, AuxStruct302 w (ZMod (Q α)) := fun α => (J α).toAuxStruct96.toAuxStruct302 with hJ'
  set X : aux_sym_1797 → Box Q := fun o => zmodDef_292 (B' o) (Z o) with h_step_47152
  have hX : AuxNs2909 X := AuxNs207.aux_lem_24513 aux_lem_29417 (aux_sym_352 B' Z) h_step_10233
  set aux_sym_2741 := fun o => split e Q (X o) with h_step_22127
  have hXs : AuxNs2909 aux_sym_2741 := aux_lem_9246 e Q hX
  obtain ⟨h_step_18771, h_step_32052⟩ := (aux_iff_lem_1763 (E := fun x o => aux_sym_2741 o x)).mp hXs

  set t : ℝ≥0 := σ' with h_step_40009
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have h_step_12348 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_step_43816 := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ h_step_43816) = Fintype.card Pl + Fintype.card h_step_43816 := Fintype.card_sum
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have h_step_49552 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_3186 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ Fintype.card σ := by
    rw [hn, h_step_12348]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have h_step_29166 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ sc.T := le_trans h_step_3186 (le_trans h_step_26114 h_step_49552)
  set R' := R / Fintype.card (Pl ⊕ h_step_43816) with h_step_37750
  have h_step_10213 : Fintype.card (Pl ⊕ h_step_43816) * R' ≤ R := Nat.mul_div_le R _
  have h_step_31787 : R' ≤ R := Nat.div_le_self R _
  have aux_sym_7472 : ∀ v x, AuxNs207.AuxNs5581 (aux_decl_453 e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ h_step_43816) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact of_nnreal_lem_14 e J (ν v) x ht (aux_le_lem_1719 hT sc.aux_sym_10381 aux_sym_799 hn1 h_step_29166 hR1)
  have aux_sym_6142 : 0 < k := by omega
  have hpi := AuxNs207.card_of_nnreal_lem_3 hν aux_sym_2202 aux_sym_6142 ht h_step_10213 (fun v => aux_decl_453 e J' (ν v)) aux_sym_7472 aux_sym_2741 hXs
  set cc : Pl ⊕ h_step_43816 → w.A.M.F := fun x =>
    (AuxNs207.aux_sym_5632 hν (s, 1) t R' fun v => aux_decl_453 e J' (ν v) x).Y fun o => aux_sym_2741 o x with hcc
  set aux_sym_4684 : Pl ⊕ h_step_43816 → w.A.M.F := Sum.elim
      (fun π => (AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => aux_decl_453 e J' (ν v) (Sum.inl π)).Y fun o => aux_sym_2741 o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => aux_sym_2741 o (Sum.inr i)) with h_step_12493
  have hcd : ∀ x, dist (cc x) (aux_sym_4684 x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact AuxNs207.of_nnreal_lem_19 hν aux_sym_2202 aux_sym_6142 ht h_step_31787 (fun v => aux_decl_453 e J' (ν v) (Sum.inl π))
        (fun v => aux_sym_7472 v _) _ (h_step_18771 (Sum.inl π))
    · exact AuxNs207.of_nnreal_lem_450 hν aux_sym_2202 aux_sym_6142 ht (J' (e (Sum.inr i))) (aux_sym_7472 ⟨0, aux_sym_6142⟩ (Sum.inr i)) _
        (h_step_18771 (Sum.inr i))
  have h_step_1920 : ∀ x, aux_sym_34 (fun o => aux_sym_2741 o x) (cc x) ∧ (cc x).aux_sym_181 = 0 := fun x =>
    ⟨(AuxNs207.aux_sym_5632 hν (s, 1) t R' fun v => aux_decl_453 e J' (ν v) x).fix _ (h_step_18771 x),
      (AuxNs207.aux_sym_5632 hν (s, 1) t R' fun v => aux_decl_453 e J' (ν v) x).mean _ (h_step_18771 x)⟩
  have h_step_20960 : ∀ x, aux_sym_34 (fun o => aux_sym_2741 o x) (aux_sym_4684 x) ∧ (aux_sym_4684 x).aux_sym_181 = 0 := by
    rintro (π | i)
    · exact ⟨(AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => aux_decl_453 e J' (ν v) (Sum.inl π)).fix _ (h_step_18771 _),
        (AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => aux_decl_453 e J' (ν v) (Sum.inl π)).mean _ (h_step_18771 _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (h_step_18771 (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (h_step_18771 (Sum.inr i))⟩
  have aux_sym_903 := dist_le_lem_145 h_step_32052 h_step_1920 h_step_20960
  have h_step_25479 := finset_sum_lem e B' Z h_step_10233 aux_sym_4684 h_step_20960
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
    have h2 : sc.T ^ c ≤ g.β := h_step_5876.2.2.2.1
    nlinarith
  have h_step_16303 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ h_step_18627) hG
  have h_step_47806 : ∀ i : h_step_43816, aux_sym_6129 (aux_sym_4684 (Sum.inr i)) (aux_sym_9505 w.A.toAuxStruct53 fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : AuxNs234 f := aux_lem_30302 f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact AuxNs207.aux_lem_24513 hf _ h_step_10233
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 h_step_18627) (by positivity)) (hC.aux_sym_3267 _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)) (hC.fld_374 _)
    have aux_sym_5417 : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.log_fld_21 (e (Sum.inr i))]
    have key := hcf w sc g (aux_sym_9833.AuxNs1240.mono h_step_18627 h_step_5876) h_step_16303 q₀ hC.prime hC.aux_sym_8688 l L hC.aux_sym_6851 hC.aux_sym_8665
      (st (e (Sum.inr i))) m hC.depth (hC.aux_sym_3831 _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' aux_sym_5417 (J (e (Sum.inr i))) _ _ h_step_16059
    have h_step_45126 : aux_sym_76 (fun o => B' o (e (Sum.inr i))) (aux_sym_1850 fun o => Z o (e (Sum.inr i))) = fun o => aux_sym_2741 o (Sum.inr i) := by
      funext o
      simp [aux_sym_76, aux_sym_1850, aux_sym_2741, X, split, zmodDef_292]
    rw [h_step_45126] at key
    exact key

  have hB' : AuxNs2909 B' := (aux_sym_3104.mp h_step_10233).1
  have h_step_27243 := log_sum_eq_lem_25 (w := w) B' hB'
  have hLHS := of_zmod_nnreal_lem_28 e hν (s, 1) t R J' X hX
  have hdist : dist ((AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxStruct302.aux_decl_151 (aux_decl_453 e J' (ν v))).Y aux_sym_2741) (aux_sym_4518 Finset.univ aux_sym_4684) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ h_step_43816) + ∑ x, dist (cc x) (aux_sym_4684 x) :=
    le_trans (dist_triangle _ (aux_sym_4518 Finset.univ cc) _) (add_le_add hpi aux_sym_903)
  have hsum : ∑ x, dist (cc x) (aux_sym_4684 x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card h_step_43816 * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (aux_sym_4684 x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : h_step_43816 => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_45011 : ∑ i : h_step_43816, aux_sym_6129 (aux_sym_4684 (Sum.inr i)) (aux_sym_9505 w.A.toAuxStruct53 fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card h_step_43816 * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : h_step_43816, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => h_step_47806 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := aux_le_lem_3977 (aux_sym_9505 w.A.toAuxStruct53 B')
    ((AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxStruct302.aux_decl_151 (aux_decl_453 e J' (ν v))).Y aux_sym_2741) (aux_sym_4518 Finset.univ aux_sym_4684)
  rw [h_step_27243] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have h_step_35626 : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have h_step_52891 : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [h_step_5876.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.aux_sym_1729]
  have h_step_1806 := aux_sym_6813 (p := Fintype.card Pl) (i := Fintype.card h_step_43816) hT aux_sym_799 he0 h_step_52891 h_step_30112 h_step_12348 h_step_26114
    (Real.sqrt_nonneg _) h_step_35626
  have h_step_55569 := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have h_step_43574 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) = Fintype.card Pl + Fintype.card h_step_43816 := by
    rw [hn]; push_cast; ring
  rw [h_step_43574] at hdist
  have h_step_34682 : aux_sym_6129 (aux_sym_4518 Finset.univ aux_sym_4684) (aux_sym_9505 w.A.toAuxStruct53 B') =
      ∑ π, aux_sym_6129 ((AuxNs207.aux_sym_5632 hν (s, 1) t R fun v =>
                   zmodDef_145 auxDef_8470 (fun i => (J (auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) (ν v)).Y
                   (fun o => zmodDef_292 (fun i => B' o (auxDef_1851 e π i)) (fun i => Z o (auxDef_1851 e π i))))
            (aux_sym_9505 w.A.toAuxStruct53 fun o i => B' o (auxDef_1851 e π i)) +
        ∑ i : h_step_43816, aux_sym_6129 (aux_sym_4684 (Sum.inr i)) (aux_sym_9505 w.A.toAuxStruct53 fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [h_step_25479, Fintype.sum_sum_type]
    rfl
  rw [hLHS, aux_sym_876]
  rw [aux_sym_876] at h_step_34682
  have h_step_10968 : 0 ≤ dist ((AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxStruct302.aux_decl_151 (aux_decl_453 e J' (ν v))).Y aux_sym_2741) (aux_sym_4518 Finset.univ aux_sym_4684) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxStruct302.aux_decl_151 (aux_decl_453 e J' (ν v))).Y aux_sym_2741)
      (aux_sym_4518 Finset.univ aux_sym_4684) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card h_step_43816) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card h_step_43816 * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_55569
  have hab := le_abs_self (aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B')
    ((AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxStruct302.aux_decl_151 (aux_decl_453 e J' (ν v))).Y aux_sym_2741) -
      aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 B') (aux_sym_4518 Finset.univ aux_sym_4684))
  linarith

end aux_sym_10207.AuxNs124.AuxNs4137
