module
public import Proofs.Measure.MeasureZmodPrime143
public import Proofs.Measure.MeasureZmodDistLe58
public import Proofs.Measure.MeasureZmodDistLt
public import Proofs.Measure.MeasureZmodPrimeLe69
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs62

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530
open aux_sym_10207.AuxNs124.MeasureZmodNs105

open Classical in
theorem aux_lem_2689 {ω : AuxNs26} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.AuxNs6603 ε R := by
  unfold AuxNs26.AuxNs6603
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem zmod_prime_eq_zero_lem (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.AuxNs6603 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, AuxNs3134 ev ∧
            dist (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')))
              ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ
                (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC aux_sym_8064 aux_sym_5952 aux_sym_3898 Θ hΘ B' Z hU v aux_sym_6589
  apply aux_lem_2689 (inv_nonneg.2 (pow_nonneg (by linarith [sc.aux_sym_5686]) _))
  intro P h_step_32314 h_step_7542 _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := h_step_5876.2.2.2.1
  have h_step_45884 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ aux_sym_4786.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
    nlinarith
  have h_step_52940 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_1622 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (aux_injective_lem_230 e)
  have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have h_step_10233 : AuxNs2909 (aux_sym_352 (fun o => zmodDef_292 (B' o) (Z o)) Z) := hU.comp (aux_lem_18682 Φ)
  have aux_sym_1113 : AuxNs2909 (aux_sym_352 (zmodDef_281 e v fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e v Z)) := by
    have h2 := h_step_10233.comp (aux_lem_18682 ((e.aux_sym_4519 (q := Q) v).prodCongr (e.aux_sym_4519 (q := N) v)))
    exact h2.comp (zmod_lem_17 e (Q := Q) (N := N))
  have h_step_36932 : AuxNs2909 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')) := by
    have h1 := hU.comp (aux_lem_18682 (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (aux_lem_18682 ((e.aux_sym_4519 (q := N) v).prodCongr (e.aux_sym_4519 (q := Q) v)))
    exact h2.comp (zmod_lem_17 e (Q := N) (N := Q))
  have h_step_45916 : 0 < g.β := lt_of_lt_of_le (pow_pos aux_sym_4786 c) hβ
  have h_step_34225 : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos h_step_45916 aux_sym_4786) c
  have h_step_34356 : (Fintype.card Pl : ℝ) ≤ sc.T := h_step_1622.trans h_step_52940
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_46863 : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) h_step_45884
  have hLHS : w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')) =
      aux_sym_9505 (w.A.res P) (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')) := by
    rw [← (aux_sym_9780 (W := w.A.toAuxStruct53) h_step_36932.aux_lem_150).1, aux_eq_lem_6944 (A := w.A) P h_step_36932.1]
  have h_step_13665 : auxDef_2464 e N (|v| * aux_sym_8064) 1 := by
    intro π
    have h1 := aux_sym_3898 π
    rcases aux_sym_6589 with rfl | rfl
    · simp
    · simpa using h1
  have h_step_51409 : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_27082 : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have h_step_21241 : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left h_step_21241 (Nat.cast_nonneg _)) (hC.fld_374 α)
  have d1 := aux_sym_10207.AuxNs124.MeasureZmodNs33.dist_log_le_lem_39 (w.A.res P) e v aux_sym_5952 h_step_51409 h_step_13665 h_step_27082 B' Z hU
  have h_step_10938 : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ h_step_23829 : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have h_step_17208 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.fld_981 (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
          rw [div_le_iff₀ h_step_17208, inv_mul_eq_div, le_div_iff₀ h_step_34225]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_34949 : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨h_step_43653, hfB⟩ := aux_le_lem_1023 hT hc (by positivity) h_step_34949
  have h_step_17208 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have aux_sym_6804 : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (h_step_17208 _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (aux_sym_6804 _).ne'),
      Real.log_prod (fun π _ => (h_step_17208 _).ne'), Real.log_prod (fun π _ => (aux_sym_6804 _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have h_step_3798 : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.fld_374 (e.up π)
        nlinarith [aux_sym_6804 (e.up π)]
      have := Real.log_le_log (aux_sym_6804 _) h_step_3798
      have := hC.log_fld_21 (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, aux_sym_9292, h_step_37551, d2⟩ := aux_sym_10207.AuxNs124.MeasureZmodNs21.zmod_dist_le_of_log_lem_17 (w.A.res P) ((P : ℕ) ^ sc.n)
    (zmodDef_281 e v fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e v Z) aux_sym_1113 h_step_10938 h_step_43653 hcard
  have h_step_26816 : auxDef_2464 e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.fld_2502 π
    have hH := hC.aux_sym_6723
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg h_step_34225.le (h_step_17208 _).le
    rcases aux_sym_6589 with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have aux_sym_6184 : AuxNs2909 (fun o => zmodDef_292 (B' o) (Z o)) := h_step_10233.aux_decl_90
  have hpr := zmod_card_le_lem_18 e (fun o => zmodDef_292 (B' o) (Z o)) aux_sym_6184 v h_step_34225 h_step_26816 E hE
  have h_step_30055 : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := h_step_5876.1.1
    have he0 := sc.aux_sym_1729
    have h_step_14050 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      have := sc.aux_sym_2272
      have : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
      linarith
    have h_step_38468 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_step_14050 (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have hτ := sc.fld_2523
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact h_step_46863
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.aux_sym_3445
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul h_step_34356 hsum hpos aux_sym_4786.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨h_step_47515, hfC⟩ := aux_le_lem_1023 hT hc (by have := sc.aux_sym_3445; positivity) h_step_30055
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have h_step_34792 : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have aux_sym_5417 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 h_step_43370
    have hnl := sc.log_fld_46
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have h_step_38524 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left aux_sym_5417 aux_sym_1930) hnl
    have h_step_26212 : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have h_step_48190 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg aux_sym_1930 h_step_26212
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul h_step_34356 h_step_38524 h_step_48190 aux_sym_4786.le
      _ = sc.T ^ 2 := by ring
  have h_step_44520 : Loc (fun o π => (((zmodDef_281 e v (fun o => zmodDef_292 (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.aux_sym_4519 v (zmodDef_292 p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have h_step_43881 : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun aux_sym_9184 π => aux_sym_9184 (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * aux_sym_9184 (e.lo π))
  have d3 := aux_sym_9833.dist_le_of_log_card_lem_3 (w.A.res P) h_step_44520 h_step_43881 hpr h_step_47515 h_step_34792
  have aux_sym_4750 : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases aux_sym_6589 with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨aux_sym_9505 (w.core P).W' aux_sym_9292, aux_sym_34.aux_lem_32935 (aux_sym_9660 h_step_37551) h_step_37551, ?_⟩
  rw [hLHS, zmod_finset_of_prime_lem_3 w P h_step_7542 sc.n e E hE.1 (v : ZMod (P : ℕ)) aux_sym_9292 h_step_37551, aux_sym_4750]
  refine le_trans (dist_triangle _ (aux_sym_9505 (w.A.res P)
    (aux_sym_352 (zmodDef_281 e v fun o => zmodDef_292 (B' o) (Z o)) (zmodDef_281 e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (dist_le_lem_6 (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log aux_sym_8064 / aux_sym_8064)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) := by
    refine aux_le_lem_1416 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact le_of_log_lem_15 hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.fld_374 α) (hΘ α)
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (h_step_52940.trans h_step_23329)).trans_eq (Real.sqrt_sq aux_sym_4786.le)
  exact aux_le_lem_9194 hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end aux_sym_10207.AuxNs124.MeasureZmodNs62
