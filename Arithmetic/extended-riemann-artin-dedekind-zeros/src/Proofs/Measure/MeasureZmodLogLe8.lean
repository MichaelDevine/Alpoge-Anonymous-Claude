module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureZmodDistEq
import Proofs.Measure.MeasureZmodDist32
import Proofs.Measure.MeasureZmodDist43
import Proofs.Measure.MeasureZmodLog22
import Proofs.Measure.MeasureZmodNnrealEq6
import Proofs.Measure.MeasureZmodLog20
import Proofs.Measure.MeasureExpLogLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs116

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem aux_le_lem_8315 (hT : auxDef_12108 sc) : 4 * aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3 ≤ aux_decl_302 sc 4 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have aux_sym_5406 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    congr 1
    ring
  have e1 : aux_decl_302 sc 1 = (u ^ 27)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have aux_sym_7858 : aux_decl_302 sc 3 = (u ^ 3)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have aux_sym_755 : aux_decl_302 sc 4 = (u ^ 1)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_decl_302
    norm_num
  have h_step_73 : sc.T = u ^ 81 := by
    rw [← aux_sym_5406]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_23329 : sc.T < sc.T :=
      calc sc.T = u ^ 81 := h_step_73
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := aux_sym_4786
    exact lt_irrefl _ h_step_23329
  rw [e1, aux_sym_7858, aux_sym_755, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with aux_sym_6589
  have aux_sym_10642 : 0 ≤ v := by positivity
  have h_step_38136 : v ≤ 1 / 3 := by
    rw [aux_sym_6589]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have h_step_19903 : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one aux_sym_10642 hv1 (by norm_num)
  have aux_sym_3543 : v ^ 2 ≤ 1 / 9 := by nlinarith
  have h_step_44241 : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right aux_sym_3543 aux_sym_10642
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem aux_le_lem_1803 (hT : auxDef_12108 sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3)) / √2 + 2 * aux_decl_302 sc 1) :
    (δ + (aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3)) / √2 + 2 * aux_decl_302 sc 1 ≤ δ + aux_decl_302 sc 4 := by
  have hk := aux_le_lem_8315 hT
  have aux_sym_4074 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have h_step_8440 : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have h_step_8231 : -(2 * aux_decl_302 sc 1) ≤ z := by linarith
  have hm : -(2 * aux_decl_302 sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right h_step_8231 (by linarith)
  have he1 : 0 ≤ aux_decl_302 sc 1 := by
    unfold aux_decl_302
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(aux_decl_302 sc 1) ≤ -(2 * aux_decl_302 sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3) := by linarith
  rw [hδ]
  nlinarith

instance h_step_23887 {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem zmod_log_of_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_step_54337 : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : AuxNs6750 sc p y lo U δ) :
    AuxNs6750 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (aux_sym_1256.aux_lem_18682 _)
        (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + aux_decl_302 sc 4) := by
  intro aux_sym_3604 _ h_step_40429 h_step_56044 J
  classical
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_47569 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_9279 : 0 ≤ aux_decl_302 sc 3 := Real.rpow_nonneg (le_trans (by positivity) aux_sym_4786) _
  obtain ⟨K, hK0, h_step_2236, h_step_52823⟩ := MeasureExpNs12.aux_lem_27612 hT
  obtain ⟨Q₀, Q', h_step_36099, h_step_54612, hM⟩ := MeasureExpNs12.log_le_lem_53 hT hq h_step_51167 aux_sym_3604 h_step_40429 h_step_56044
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_step_36099 α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(h_step_54612 α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (h_step_36099 α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (h_step_36099 α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans h_step_53901 h_step_2236
  have h_step_10913 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have h_step_19643 : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (h_step_36099 α) hK0
  have h_step_33897 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (h_step_36099 α) hK0) hK0, hlc]
  have h_step_31110 : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have h_step_24580 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [h_step_33897]
    linarith [(hM α).2.2.1]
  have h_step_46446 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left h_step_2236 (Nat.cast_nonneg _)
  have h_step_27788 : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left h_step_2236 (by positivity)
  have h_step_33652 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) (h_step_46446 α))
  have h_step_47736 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (h_step_33652 α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) (h_step_27788 α))
  have h_step_42690 := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have h_step_47189 := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have h_step_40112 := hex (fun α => Q₀ α * K) h_step_33652 (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have h_step_9356 := hex (fun α => Q₀ α * K * K) h_step_47736 (fun α => ⟨by rw [h_step_33897]; linarith [(hM α).2.1],
    by rw [h_step_33897]; linarith [(hM α).2.2.1]⟩)
  choose ζ h_step_37493 hζ using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_42690 α).1.some
  choose h_step_49150 h_step_17573 h_step_6966 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_42690 α).2.1.some
  choose h_step_44586 h_step_32835 h_step_25168 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_19643 α) (h_step_47189 α).2.2.1.some
  choose h_step_33576 _ h_step_38405 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_42690 α).2.2.1.some
  choose h_step_39718 _ h_step_22581 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_42690 α).2.2.2.1.some
  choose h_step_14729 _ h_step_43173 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_42690 α).2.2.2.2.1.some
  choose h_step_43552 _ h_step_45621 using fun α => eq_of_log_nnreal_lem_2 hT (h_step_183 α) (h_step_42690 α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (h_step_42690 α).1.some
  have h_step_43537 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901).trans (hM α).2.2.2.1)
  have h2 := AuxNs3428.zmod_card_of_log_lem_3 hT hσ h_step_183 hq h_step_43537 θ (fun α => (h_step_42690 α).1.some) y h1
  have h3 : aux_sym_7087 (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd
      (zmodNnrealDef_21 θ Q' (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))))
      (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302)) (√(∑ _α : σ, aux_decl_302 sc 3 ^ 2)) :=
    AuxNs3428.sum_of_zmod_dist_lem θ (e := fun _ => aux_decl_302 sc 3) (fun _ => h_step_9279) fun α Z X' h_step_24688 =>
      AuxNs3428.zmod_dist_le_of_log_lem_18 h_step_54337 hθ hT (h_step_46446 α) (h_step_31110 α) (hM α).2.2.2.2.2.2.1 (h_step_40112 α).1.some
        (h_step_40112 α).2.1.some (h_step_40112 α).2.2.1.some (h_step_40112 α).2.2.2.1.some (h_step_40112 α).2.2.2.2.1.some
        (h_step_40112 α).2.2.2.2.2.some (h_step_27788 α) (h_step_24580 α) (h_step_9356 α).2.1.some (hζ α) (h_step_6966 α) (h_step_25168 α) (h_step_38405 α)
        (h_step_22581 α) (h_step_43173 α) (h_step_45621 α) h_step_24688
  simp only [h_step_37493, h_step_17573, h_step_32835] at h3
  have h4 := aux_lem_9056 h2 h3
  let aux_sym_7179 : ∀ s : σ ⊕ σ, w.AuxNs3805 sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (h_step_42690 α).2.1.some
    | .inr α => (h_step_47189 α).2.2.1.some
  have h5 := AuxNs3428.zmod_lem_40 (Q := Sum.elim Q₀ Q') (fun s => (aux_sym_7179 s).toAuxStruct96.toAuxStruct302)
    (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y)))) h4
  have hsum : √(∑ _α : σ, aux_decl_302 sc 3 ^ 2) = aux_decl_302 sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_step_9279, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set h_step_9422 : ℝ := (δ + (aux_decl_302 sc 1 + 2 * aux_decl_302 sc 3)) / √2 with h_step_38521
  have hB : δ * √(Fintype.card σ) + aux_decl_302 sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, aux_decl_302 sc 3 ^ 2) =
      h_step_9422 * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), h_step_38521]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have aux_sym_10106 := aux_lem_29511 h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_step_2238 : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact h_step_183 α
    | inr α => exact h_step_19643 α
  have h_step_20988 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ aux_sym_3604 s := fun s =>
    (mul_le_mul_of_nonneg_left h_step_47569 (Nat.cast_nonneg _)).trans (h_step_40429 s)
  have h_step_21864 : ∀ s, (aux_sym_3604 s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := MeasureZmodNs136.card_of_zmod_log_lem_2 hT hσ2 _ h_step_2238 aux_sym_7179 aux_sym_10106 h_step_20988 h_step_21864 J
  refine ⟨h7.1, fun A X h_step_34477 => ?_⟩
  have d := h7.2 A X h_step_34477
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ h_step_9422 + 2 * aux_decl_302 sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (aux_le_lem_1803 hT hnn) hpos.le)

end aux_sym_10207.aux_sym_7357.MeasureZmodNs116
