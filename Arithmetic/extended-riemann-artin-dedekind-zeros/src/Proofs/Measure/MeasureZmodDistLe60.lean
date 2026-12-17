module
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodPrimeLe43
public import Proofs.Measure.MeasureMatrixDetLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs207

theorem aux_le_lem_3780 {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (aux_sym_9572 : 1 ≤ T)
    (h_step_14650 : R₁ ≤ G ^ 7) (h_step_41229 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (h_step_39134 : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, h_step_26718⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← h_step_26718] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have h_step_18703 : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) aux_sym_9572
  have h_step_40752 : (100 : ℝ) ≤ Y := by rw [h_step_26718]; linarith
  have h_step_33655 : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, h_step_40996⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have h_step_46551 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_42603 : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ aux_sym_4939
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have aux_sym_7333 : 0 ≤ M := by rw [h_step_40996]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [h_step_41229]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [h_step_40996]; ring
    rw [e1]; linarith
  have h_step_40547 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have h_step_6786 : T ≤ T ^ 7 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [h_step_26718]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have aux_sym_4786 : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have h_step_40367 : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have h_step_11240 : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) h_step_40752 _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [h_step_40367, h_step_40996]; push_cast at hb ⊢; linarith
    linarith
  have h_step_54353 : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [h_step_41229]; positivity
    have hs0 : 0 ≤ s := by linarith
    have aux_sym_4786 : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have h_step_10118 : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ h_step_33655 hc
    _ ≤ L := hΛ

open Classical in
theorem zmod_dist_lem (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : aux_sym_1797 → Box Q, AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 8) (fun P =>
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P)) → (∀ v, (((s - ν v : ℤ)) : aux_sym_7243 P) ≠ 0) →
          ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
              σ' • (w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.auxDef_6224 P ((aux_sym_5632 hν (s, 1) σ' R fun v =>
                zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • aux_sym_10283 (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z
                (((s : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨aux_sym_10311, hA⟩ := MeasureZmodNs15.aux_le_lem_4032 (c₁ + 2)
  refine ⟨max aux_sym_10311 (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν aux_sym_9068 h_step_33949 H hH h_step_11153 h_step_39491 hQ σ' hσ' hΛ R hR1 h_step_2433 s hs h_step_53213 he B hB
  have h_step_54585 : aux_sym_10311 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_49417 : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have h_step_19766 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with h_step_46936
  have aux_sym_10464 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_step_45521 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ aux_sym_9572
  have h_step_6475 : 0 ≤ o := by positivity
  have h_step_2813 : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_step_45521
  have h_step_4950 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_10464
  have h_step_6791 : o ≤ 1 := by linarith
  have h_step_10650 : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [h_step_46936, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c h_step_54585 e J (u := ν v) hH (h_step_11153 v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with h_step_30695
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with h_step_45047
  have h_step_3053 : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [h_step_30695]; ring]; field_simp
  have aux_sym_4670 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have aux_sym_6163 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have h_step_45356 : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have h_step_50058 : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [h_step_30695]; nlinarith
  have h_step_43757 : 1 ≤ R₁ := by linarith
  have h_step_46862 : 0 ≤ D₁ := by positivity
  have h_step_47396 : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ aux_sym_4939 (by norm_num)
    linarith
  have h_step_14650 : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self h_step_47396 hs1
    rw [h_step_30695]; linarith
  have h_step_42454 : (k : ℝ) ≤ sc.T := h_step_33949.trans h_step_19766
  have h_step_47539 : Real.log H ≤ sc.T := h_step_39491.trans h_step_19766
  have h_step_23753 : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have h_step_31530 : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have h_step_39134 : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, aux_sym_4352⟩ := aux_sym_10207.aux_sym_5838.AuxNs4733.dist_nnreal_le_of_log_lem (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) h_step_42454 hν hH h_step_11153 h_step_47539 hs ⟨by simpa using h_step_53213, by simpa using hH⟩ hσ' h_step_43757 h_step_46862 h_step_6475 h_step_6791
    h_step_23753 h_step_31530 (aux_le_lem_3780 hs1 (hT.trans h_step_41943) aux_sym_9572 h_step_14650 h_step_45047 h_step_39134 (by omega) hΛ) (fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ h_step_50058 (by rw [h_step_45047]))
  have hM := sc.ω.mem_of_finset_lem_74 Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω aux_sym_4352 hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_step_43452 : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have h_step_53592 : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj h_step_6090 z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : aux_sym_7243 P) ≠ ((ν v : ℤ) : aux_sym_7243 P) := by
      intro v h
      apply h_step_6090 v
      push_cast
      rw [h, sub_self]
    have h_step_7688 := hP1 hinj ((s : ℤ) : aux_sym_7243 P) hsn (by simp) _ z hz
    have aux_sym_6589 : ∀ v, dist (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B))
          (w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))).aux_sym_181| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h_step_7283 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => aux_sym_6589 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_step_7283
    have h_step_49937 := div_le_div_of_nonneg_right h_step_7283 aux_sym_6142.le
    rw [mul_div_cancel_left₀ _ aux_sym_6142.ne'] at h_step_49937
    have hlip : dist (w.A.auxDef_6224 P ((aux_sym_5632 hν (s, 1) σ' R fun v =>
        zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B)) (w.A.auxDef_6224 P r) ≤ o + 10 / σ' := by
      have := (aux_sym_279.aux_lem_20003 P).dist_le_mul ((aux_sym_5632 hν (s, 1) σ' R fun v =>
        zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.auxDef_6224 P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact h_step_7688.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end aux_sym_10207.AuxNs124
