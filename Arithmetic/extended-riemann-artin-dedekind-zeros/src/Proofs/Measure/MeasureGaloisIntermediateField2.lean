module

public import Proofs.Measure.MeasureGaloisIntermediateField3
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.Measure.MeasureGaloisIntermediateFieldEq2
public import Proofs.Measure.MeasureIntegrableIntegralEq62
public import Proofs.General.ExpNnrealLe2
public import Proofs.Metric.DistExpNnreal2
public import Proofs.Topology.EventuallyFilterLogDefs
public import Proofs.General.ExpNnrealLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_3966 (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def aux_decl_411 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (intermediateFieldAlgHomDef_12 w₀ ϖ) 4) + 1

theorem AuxNs3179.aux_lem_15070 {c c' : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxStruct10 c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : AuxStruct10 c' B x sc h := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hs.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h_step_13241 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
  have h_step_33416 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_step_13241
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.aux_sym_5686, hs.n_eq, hs.aux_sym_2272.trans hinv, hs.fld_2017, hs.fld_1323,
    h_step_13241.trans hs.fld_2143, h_step_33416.trans hs.aux_sym_4805, h_step_33416.trans hs.fld_1990, hs.fld_1650, fun P hP => ?_, hs.aux_sym_3345,
    hs.log_fld_51, h_step_33416.trans hs.fld_2759, (pow_le_pow_right₀ aux_sym_4939 hc).trans hs.fld_1383⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem AuxNs3179.aux_eq_lem_9206 {c aux_sym_5078 : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxStruct10 c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (aux_sym_5078 + 2) ≤ c) : ∃ sc' : AuxStruct286, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (aux_sym_5078 + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      AuxStruct10 aux_sym_5078 B x sc' h := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h0 : 0 < (sc.T ^ (aux_sym_5078 + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (aux_sym_5078 + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (aux_sym_5078 + 1))⁻¹ :=
    hs.aux_sym_2272.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (aux_sym_5078 + 1))⁻¹ / sc.T) ^ 4 :=
    sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (div_le_div_of_nonneg_right hee aux_sym_4786.le) 4)
  have h3 : (sc.G / (sc.T ^ (aux_sym_5078 + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (aux_sym_5078 + 1)) ^ 20 ≤ (sc.G * sc.G ^ (aux_sym_5078 + 1)) ^ 20 := by
          gcongr; exact sc.aux_sym_10381
      _ = sc.G ^ (20 * (aux_sym_5078 + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ aux_sym_4939 hc
      _ ≤ sc.ω.Λ := hs.fld_1383
  refine ⟨sc.aux_decl_525 _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (AuxNs3179.aux_lem_15070 hs hx (by omega)).aux_decl_525 _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (Nat.le_succ _))

theorem AuxNs3179.aux_le_lem_9579 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) : 0 ≤ intermediateFieldAlgHomDef_12 w₀ ϖ := by
  unfold intermediateFieldAlgHomDef_12
  split_ifs with hϖ
  · exact (Classical.choose_spec (nnreal_card_le_lem_3 w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem alg_hom_zmod_le_of_intermediate_field_lem (w₀ : AuxNs1686 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (aux_sym_10268 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (h_step_10314 : β₀ ≤ 1 / 100) :
    ∀ A a aQ h_step_24672 : ℝ, 0 ≤ A → ∃ c₀ : ℝ, h_step_24672 ≤ c₀ ∧ 0 < c₀ ∧ ∀ aux_sym_5078 : ℕ, ∃ c : ℕ, aux_sym_5078 ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, auxDef_10122 β₀ η n (f t)) →
    ∀ w : AuxNs1686 L, w.toAuxStruct6 = w₀.toAuxStruct6 → ∀ (sc : AuxStruct286) (h : ℝ), GaloisNumberFieldLogStruct w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : AuxStruct286) (_ : NeZero (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m)),
      AuxNs1374 w sc h n N M f β₀ η q (aux_sym_3966 A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ aux_sym_358 (x ^ c₀) ∧
      AuxStruct10 aux_sym_5078 B x sc' h ∧
      x ^ 2 ≤ Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m) ∧ Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m) ≤ Real.log q + aux_decl_411 w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.aux_sym_345.AuxNs3805 sc' (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m)
        (aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)),
        AuxNs2909 (fun o i => E i o) →
          aux_sym_2804 (algHomZmodNnrealDef w P sc.n (fun β i => aux_sym_2818 N n M • aux_sym_3673 (n := n) f h η (aux_sym_74 n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ h_step_24672 hA
  have h_step_8071 : 0 ≤ intermediateFieldAlgHomDef_12 w₀ ϖ := AuxNs3179.aux_le_lem_9579 w₀ ϖ
  obtain ⟨c₀, h_step_5717, hc₀, hc⟩ := AuxNs3179.aux_sym_9480 A a aQ h_step_24672 (max (intermediateFieldAlgHomDef_23 w₀ ϖ) (intermediateFieldAlgHomDef_12 w₀ ϖ))
    (intermediateFieldAlgHomDef_12 w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA h_step_8071
  refine ⟨c₀, h_step_5717, hc₀, fun aux_sym_5078 => ?_⟩
  obtain ⟨aux_sym_2291, aux_sym_5952⟩ := AuxNs3179.exp_le_lem_23
  obtain ⟨c, h_step_36346, h_step_15598, h_step_33191, h_step_22210, h_step_29575, hx⟩ := hc aux_sym_5078 aux_sym_2291
  refine ⟨c, h_step_36346, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η h_step_21851 h_step_29774 n hn1 hnx N M f hN hM h_step_33210 h_step_3053 w hw sc h hs q _ aux_sym_1386 aux_sym_5010 => ?_⟩
  have K : AuxNs3179.AuxNs4519 A a aQ c₀ c aux_sym_5078 aux_sym_2291 B (max (intermediateFieldAlgHomDef_23 w₀ ϖ) (intermediateFieldAlgHomDef_12 w₀ ϖ)) (intermediateFieldAlgHomDef_12 w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (aux_sym_3966 A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_step_13788 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_33427 : x ^ c ≤ sc.T := hs.aux_sym_5686
  have h_step_14262 : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans h_step_33427
  have h_step_36435 : sc.T ^ c ≤ h := hs.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_36435
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_33416 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_step_17128 (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.aux_sym_4805
  have h_step_24761 : sc.T ≤ h * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.aux_sym_7862 P₀ hP₀).1.trans (sc.aux_sym_7862 P₀ hP₀).2)
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_5984 : Real.log sc.Y ≤ B * Real.log x := hs.log_fld_51
  have h_step_17450 : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) h_step_33416
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := h_step_5984
  have h_step_42752 := Real.log_mul aux_sym_8602.ne' aux_sym_4786.ne'
  have h_step_37385 := Real.log_nonneg aux_sym_9572
  have h_step_2540 := Real.log_nonneg h_step_23650
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have h_step_10141 : Real.log sc.T ≤ B * Real.log x := by linarith
  have h_step_10751 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.fld_1650]; exact_mod_cast (hs.thin P hP).1
  have h_step_43370 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.aux_sym_7862 P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [h_step_10751 P hP, h_step_33416, hlo, h_step_24761]
  have h_step_5942 : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_step_46093 : x ^ (0.9 : ℝ) ≤ x := by linarith [K.fld_1027, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have h_step_23097 : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans h_step_46093).trans (Nat.le_ceil x)
  have h_step_25833 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_step_21851
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have h_step_23063 : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := h_step_33427
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using h_step_23063 1 (by push_cast; linarith)
  have h_step_31469 : (x ^ c₀) ^ 14 ≤ sc.T := h_step_23063 14 (by push_cast; linarith)
  have h_step_14798 : (x ^ c₀) ^ 20 ≤ sc.T := h_step_23063 20 (by push_cast; linarith)
  have h_step_36411 : (x ^ c₀) ^ 50 ≤ h := (h_step_23063 50 (by push_cast; linarith)).trans (h_step_13241.trans h_step_36435)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.aux_sym_2272.trans (inv_anti₀ aux_sym_4786 h_step_13241)
  have h_step_6125 : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_step_31469)
  have h_step_32063 : sc.τ ≤ aux_sym_358 (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have h_step_52904 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le aux_sym_4786.le
    have h_step_26057 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]; linarith [sc.aux_sym_2272, div_le_one_of_le₀ aux_sym_9572 aux_sym_4786.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one h_step_52904 h_step_26057 (by norm_num)
      _ ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_step_14798)
  have h_step_42614 : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have h_step_28323 : h ≤ h ^ 2 := by nlinarith
  have h_step_39906 : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    h_step_36411.trans (h_step_28323.trans (le_mul_of_one_le_right (by positivity) h_step_42614))
  have h_step_46111 : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.log_fld_56 _ hlh; push_cast; linarith
  have h_step_29810 : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le h_step_14262 k
    have h_step_36882 : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ h_step_23650 (by omega))
        (hxk.trans (pow_le_pow_right₀ aux_sym_9572 (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) h_step_36882 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 h_step_29575
      _ ≤ sc.ω.Λ := hs.fld_1990
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := by
    by_cases aux_sym_10160 : w.aux_sym_9065 ≤ 1
    · linarith
    · push_neg at aux_sym_10160
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ aux_sym_10160.le (by norm_num : (10 : ℕ) ≠ 0), hs.aux_sym_5715]
  have h_step_27993 : h / (aux_sym_2818 N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (aux_sym_2818 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h_step_33210).trans K.sqrt_fld) aux_sym_8602.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right h_step_28323 (by positivity)
  set m : ℝ := max (intermediateFieldAlgHomDef_12 w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (intermediateFieldAlgHomDef_12 w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have h_step_9021 : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h_step_32186 : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI h_step_25364 : NeZero (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m) :=
    ⟨by unfold auxDef_9846 auxDef_8583; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ h_step_9021.ne')) h_step_32186.ne') h_step_32186.ne'⟩
  have h_step_53453 : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast h_step_9021
  have h_step_18603 : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast h_step_32186
  have hq3 : Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (aux_sym_3966 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold auxDef_9846 auxDef_8583
    push_cast
    rw [Real.log_mul (by positivity) h_step_18603.ne', Real.log_mul (by positivity) h_step_18603.ne',
      Real.log_mul aux_sym_2439.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h_step_41881 : 0 ≤ 2 * (aux_sym_3966 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have aux_sym_3024 := K.mod n hn1 hnx (Real.log q) aux_sym_5010
  have h_step_40326 : Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact aux_sym_3024.1
  have h_step_51106 : (0 : ℝ) < (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_46685 : Real.log q ≤ Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', h_step_22505, hn', hT', aux_sym_7719, hτ', hG', h_step_50089, hY', h_step_1917⟩ :=
    AuxNs3179.aux_eq_lem_9206 hs.toAuxStruct10 hx1 h_step_33191
  have h_step_41141 : ((auxDef_7627 β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold auxDef_7627
    have h_step_4851 : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) h_step_21851
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have h_step_8772 : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) h_step_25833.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.aux_sym_2084
    linarith
  have h_step_9267 : sc.Y ^ sc.n * (h * sc.T ^ (aux_sym_5078 + 1)) ^ aux_sym_2291 ≤ (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_step_51106, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul aux_sym_8602.ne' (by positivity), Real.log_pow]
    have := K.aux_sym_5969 _ _ _ h_step_5984 hlh h_step_10141 sc.n h_step_5942
    push_cast
    linarith
  have h_step_12378 : (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log h_step_51106).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.aux_sym_9616])
  have h_step_20624 := aux_sym_5952 (M := M) aux_sym_5078 c h_step_15598 h_step_33191 w.aux_sym_345 hs.toAuxStruct10 h_step_22505 hn' hT' aux_sym_7719 hτ' hG' h_step_50089 hY' f hβ₀ h_step_10314 h_step_25833
    (h_step_29774.trans K.fld_2581) h_step_41141 h_step_3053 h_step_23097 (auxDef_9846 q (aux_sym_3966 A x) (x ^ c₀) m) h_step_9267 h_step_12378
  have h_step_38639 : AuxNs6111 sc.ω sc.n n f β₀ h η :=
    ⟨aux_sym_8602, h_step_25833, sc.aux_sym_1418, h_step_23097, h_step_3053, h_step_10314, h_step_23650, fun P hP => by
      linarith [h_step_10751 P hP, h_step_33416, hlo, h_step_24761, h_step_49552, mul_le_mul_of_nonneg_left h_step_49552 aux_sym_8602.le]⟩
  have hD : Fintype.card w.toAuxStruct6.D = Fintype.card w₀.toAuxStruct6.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', h_step_25364,
    ?_, le_rfl, h_step_36411, h_step_22505, hn', hT' ▸ hST, ?_, hτ' ▸ h_step_32063, h_step_1917,
    aux_sym_1386.trans h_step_46685, h_step_40326, ?_, h_step_20624, K.fld_152, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (alg_hom_card_le_of_zmod_lem_3 w sc f β₀ h η h_step_38639 hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.aux_sym_3664, h_step_39906, h_step_46111, h_step_29810⟩, hs.fld_916.2.1, hs.aux_sym_5715.trans K.log_fld_43⟩
        ST := hST
        aux_sym_6435 := h_step_6125
        fld_2803 := h_step_32063
        fld_2789 := h_step_45000
        aux_sym_3054 := h_step_38639
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans h_step_36411
        hG := h_step_27993
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) h_step_33210
        aux_sym_3946 := K.aux_sym_3946
        aux_sym_8560 := Nat.le_add_left _ _
        fld_2904 := h_step_29774.trans K.fld_2904
        aux_sym_7269 := fun P hP => by
          have h_step_7542 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
          have h_step_26212 : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (h_step_43370 P hP)).trans h_step_5984
          have := K.aux_sym_7269 _ h_step_26212 sc.n h_step_5942
          rw [← Real.log_le_log_iff (by positivity) aux_sym_2439, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        log_card_fld := fun P hP => by
          show (Fintype.card w.toAuxStruct6.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left h_step_40326 (Nat.cast_nonneg _)).trans K.aux_sym_1480
        fld_1329 := fun P hP => by
          refine ⟨K.AuxStruct232.trans (hPx P hP).le, ?_⟩
          have h_step_28278 : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.fld_1027, hnx]
          exact_mod_cast h_step_28278
        fld_1270 := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_8071 (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := aux_sym_10268 }
  · rw [aux_sym_7719, inv_pow]
    exact inv_anti₀ (by positivity) (h_step_31469.trans (le_self_pow₀ aux_sym_9572 (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold aux_decl_411; linarith [aux_sym_3024.2]

end aux_sym_10207.AuxNs214
