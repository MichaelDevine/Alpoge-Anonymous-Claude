module

public import Proofs.Measure.MeasureZmodFilter11
import Proofs.Metric.DistSqrtNnrealLe
import Proofs.Prime.PrimeLogNnrealEq
import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem aux_lt_lem_423 {G Λ h_step_1836 h_step_29322 : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : h_step_1836 + h_step_29322 ≤ 1 / 2) :
    h_step_1836 + h_step_29322 + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have h_step_41509 : 0 < G := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have h_step_8429 : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have h_step_2024 : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right h_step_8429 (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have h_step_43002 : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right h_step_2024 (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem aux_sym_6813 {T G : ℝ} (hT : 1000 ≤ T) (h_step_41943 : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have aux_sym_4786 : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have aux_sym_9449 : 0 < t := Real.rpow_pos_of_pos aux_sym_4786 _
  have aux_sym_9278 : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg aux_sym_4786.le]
  have h_step_42554 : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have h_step_41509 : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 h_step_41943
    _ = 9 / t ^ 3 := by rw [aux_sym_9278]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ aux_sym_9449]
      have h_step_256 : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h_step_256 aux_sym_9449.le]

theorem of_zmod_dist_lem_11 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (h_step_52148 : τ' ≤ sc.τ) (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : AuxStruct302 w (∀ α, ZMod (q α))} {h_step_54172 h_step_55211 : ℝ} (h_step_25288 : AuxNs207.AuxNs243 ξ (sc.G ^ 4) (sc.G ^ 30) h_step_54172)
    (hyR : AuxNs207.AuxNs243 y (sc.G ^ 4) (sc.G ^ 30) h_step_55211)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {h_step_1836 h_step_29322 δ₀ : ℝ}
    (hε : h_step_1836 + h_step_29322 ≤ 1 / 2) (hξ : aux_sym_142.auxDef_258 sc τ' ξ h_step_31493 h_step_1836) (hy : aux_sym_142.auxDef_258 sc τ' y yp h_step_29322)
    (hD : sc.ω.AuxNs6603 (1 / 8) fun P =>
      ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E → dist (h_step_31493 P E) (yp P E) ≤ δ₀) :
    aux_sym_7087 ξ y (δ₀ + h_step_1836 + h_step_29322 + 2 * h_step_54172 + 2 * h_step_55211 + aux_sym_7357.aux_decl_302 sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  have h_step_41509 : 0 < sc.G := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have hτ1 : τ' ≤ 1 := by
    refine h_step_52148.trans (le_trans sc.fld_2523 (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) ?_))
    rw [div_le_one aux_sym_4786]
    exact sc.aux_sym_2272.trans (by rw [div_le_iff₀ aux_sym_4786]; nlinarith [sc.aux_sym_5686])
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (hξ X hX) (hy X hX)) hD
  have h_step_23599 : sc.ω.AuxNs6603 (h_step_1836 + h_step_29322 + 1 / 8) fun P =>
      dist (w.A.auxDef_6224 P (ξ.Y X)) (w.A.auxDef_6224 P (y.Y X)) ≤ δ₀ + h_step_1836 + h_step_29322 := by
    refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h_step_43370 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.aux_sym_7862 P hP).2 _
    have h_step_53201 : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := h_step_53201 α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, h_step_50981, h_step_25703⟩ := zmod_le_lem_6 (X := fun α o => X o α) hX hm
    have hpr : ∀ α, aux_sym_297 (fun o => (fun o α => E α o) o α ≠
        aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (h_step_25703 α).trans ?_
      have aux_sym_2439 : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ aux_sym_2439]
      have := h_step_53201 α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) h_step_50981 hpr
    have d2 := h2 (fun o α => E α o) h_step_50981 hpr
    have d3 := h3 (fun o α => E α o) h_step_50981
    have h_step_27276 : dist ((w.core P).aux_decl_62 (h_step_31493 P fun o α => E α o)) ((w.core P).aux_decl_62 (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).aux_lem_6748.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.auxDef_6224 P (ξ.Y X)) ((w.core P).aux_decl_62 (h_step_31493 P fun o α => E α o))
      ((w.core P).aux_decl_62 (yp P fun o α => E α o)) (w.A.auxDef_6224 P (y.Y X))
    rw [dist_comm ((w.core P).aux_decl_62 (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one h_step_41509]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.dist_sqrt_le_lem_4 (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (h_step_25288 X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω h_step_23599 (aux_lt_lem_423 hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have aux_sym_9278 : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) aux_sym_9897.1
  have h_step_1806 := aux_sym_6813 aux_sym_9278 sc.aux_sym_10381
  have e : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have aux_sym_1340 : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end aux_sym_10207.aux_sym_86.AuxNs4733
