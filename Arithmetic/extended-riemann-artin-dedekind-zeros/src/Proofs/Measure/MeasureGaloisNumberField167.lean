module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureGaloisNumberField79
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureGaloisNumberFieldLe43
public import Proofs.Measure.MeasureGaloisNumberFieldLe150
public import Proofs.Measure.MeasureZmodNnrealEq
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Prime.PrimeLogNnrealEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxNs6885.exit {w : AuxNs1686 L} {sc : AuxStruct286} {S G : ℝ} (hreg : w.AuxNs6363 sc.ω S G) (hc : w.aux_sym_9065 ≤ sc.T)
    (hST : S ≤ sc.T) (h_step_6125 : sc.e ≤ S⁻¹ ^ 14) (h_step_32063 : sc.τ ≤ aux_sym_358 S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.AuxNs2627 sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3532 sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_step_20149 : c₀ ≤ 1) (h_step_25790 : (c₀ : ℝ)⁻¹ ≤ S)
    (h_step_23319 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : AuxNs2219 sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), aux_sym_9833.Cone.aux_sym_6029 (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : AuxNs6885 w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α), AuxNs2909 (fun o α => X α o) →
      w.aux_sym_49 (w.algHomNnrealFinsetDef J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have h_step_50900 : S ^ 50 ≤ G := hreg.1.2.1
  have h_step_29810 : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.AuxStruct101 sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_step_28365 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_41095 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_step_4953
  have h_step_35746 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have h_step_16350 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_31128 : 0 < sc.τ := sc.aux_sym_3445
  have h_step_4159 : aux_sym_358 S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ h_step_35746 (by linarith)
  have hτ1 : sc.τ ≤ 1 := h_step_32063.trans h_step_4159
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  obtain ⟨y, f, hy, aux_sym_706, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', h_step_14100, h_step_388⟩ := AuxNs1707.alg_hom_zmod_le_of_nnreal_lem_4 hreg hc hST h_step_6125 h_step_32063 J h_step_23319 X hX
  set aux_sym_5898 : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with h_step_43592
  have h_step_16119 : G ^ 2 ≤ aux_sym_5898 := le_max_right _ _
  have h_step_40367 : (100 : ℝ) ≤ aux_sym_5898 := by linarith
  have h_step_15278 : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.aux_sym_5686, sc.aux_sym_10381]) (by norm_num)
    nlinarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have h_step_1228 : w.aux_sym_9065 ≤ aux_sym_5898 := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.aux_sym_10381]
  have h_step_2739 : 1 / aux_sym_5898 ≤ S⁻¹ ^ 6 := by
    have aux_sym_10106 : S ^ 6 ≤ aux_sym_5898 := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) aux_sym_10106
  have h_step_36597 : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one h_step_35746 (by linarith) (by norm_num)
  have aux_sym_6035 : 0 ≤ S⁻¹ ^ 6 := by positivity
  have h_step_9160 : S ^ 3 / c₀ ≤ aux_sym_5898 := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_step_25790 (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_19676 : B / c₀ ≤ aux_sym_5898 := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB h_step_25790 (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 h_step_16350.le
      linarith
  have h_step_33415 : sc.G ^ 2 * S ^ 20 ≤ aux_sym_5898 := le_max_left _ _
  have hΛ : aux_sym_5898 ^ 10 ≤ sc.ω.Λ := by
    have h_step_5508 : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) h_step_29810
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left h_step_6125 (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have h_step_25591 : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.fld_1990
      have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [h_step_43592, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := dist_log_le_lem_26 w sc.ω hIn h_step_40367 h_step_1228 h_step_2739 (by linarith) h_step_9160 h_step_33415 h_step_19676 h_step_33415 hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := AuxNs26.le_of_sum_lem_38 sc.ω aux_sym_706 (K := 3 * e + c₀ / 8) hK hfm
  have h_step_44514 : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, h_step_29513⟩, hxP⟩ :=
    AuxNs26.AuxNs6603.exists sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hMf hMb) h_step_388) (by linarith)
  have hSp : P ∈ w.aux_sym_5458 := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_step_43370
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have h_step_12533 : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) h_step_31128
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 h_step_12533)
  have h_step_17494 : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one h_step_12533.le).le
    have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
    have h_step_256 : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ h_step_31128]; linarith
    have h_step_42554 : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have h_step_11541 : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ h_step_31128]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul h_step_43576 hceil (by positivity) (pow_nonneg h_step_33655 _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left h_step_42554 (pow_nonneg h_step_33655 _)
        _ ≤ q α := h_step_11541
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, h_step_54773⟩ := w.alg_hom_zmod_exists_lem_4 hSp sc.n Q hPQ h_step_17494 X hX
  have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have h_step_51406 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le h_step_12533 hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ h_step_31128] at hc; linarith
    nlinarith
  have h_step_24262 : w.algHomZmodDef_5 P sc.n sc.τ E (fun α => w.algHomDef_175 1 (X α)) :=
    ⟨h_step_54773.1, fun α τ' => (h_step_54773.2 α τ').trans h_step_1806⟩
  have h_step_15213 : w.AuxNs1163 P sc.n (aux_sym_358 S) E (auxDef_9001 w X) := ⟨by convert h_step_54773.1, fun i => (h_step_24262.2 i.1 i.2).trans h_step_32063⟩
  have h1 : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert h_step_15213)
  have aux_sym_4595 : w.aux_sym_345.aux_decl_413 P sc.n (fun i => c₀ • s P i) E = c₀ • w.aux_sym_345.aux_decl_413 P sc.n (s P) E :=
    aux_sym_9833.AuxNs1686.eq_of_nnreal_lem_142 w.aux_sym_345 P h7 (hs.1 P hP).1 c₀ (by convert h_step_54773.1)
  have h5 : dist (w.aux_sym_27 P (c₀⁻¹ • y)) (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.aux_sym_345.aux_decl_413 P sc.n (s P) E = c₀⁻¹ • (c₀ • w.aux_sym_345.aux_decl_413 P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.aux_sym_27 P (c₀⁻¹ • y)) (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.aux_sym_925, e1, ← aux_sym_4595]
      exact aux_sym_10020.dist_eq_of_nnreal_lem _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) (w.aux_sym_345.aux_decl_413 P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.dist_sum_eq_of_zmod_lem h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).aux_sym_3831) (by convert h_step_54773.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.aux_sym_345.aux_decl_413 P sc.n (fun i => a i.1 i.2) E) (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E h_step_24262)
  have h4 : dist (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X)) (w.aux_sym_27 P x') ≤ S⁻¹ :=
    (w.dist_le_lem_245 P _ _).trans (by rw [dist_comm]; exact h_step_14100)
  have h_step_5302 : @dist ((w.A.res P).M.F) _ (w.aux_sym_27 P (c₀⁻¹ • y)) (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.aux_sym_345.aux_decl_413 P sc.n (s P) E)
      (w.aux_sym_345.aux_decl_413 P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have h_step_54981 : @dist ((w.A.res P).M.F) _ (w.aux_sym_345.aux_decl_413 P sc.n (fun i => a i.1 i.2) E) (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.aux_sym_27 P (c₀⁻¹ • y)) (w.aux_sym_345.aux_decl_413 P sc.n (s P) E)
    (w.aux_sym_345.aux_decl_413 P sc.n (fun i => a i.1 i.2) E) (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X))
  have aux_sym_4050 := dist_triangle (w.aux_sym_27 P (c₀⁻¹ • y)) (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X)) (w.aux_sym_27 P x')
  have h_step_23599 : dist (w.aux_sym_27 P (c₀⁻¹ • y)) (w.aux_sym_27 P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have aux_sym_393 := dist_triangle (c₀⁻¹ • y) x' (w.algHomNnrealFinsetDef J X)
  linarith [h_step_29513.2]

end aux_sym_10207.AuxNs214
