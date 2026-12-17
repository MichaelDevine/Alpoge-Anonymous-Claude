import Proofs.MvPolynomial.MvpolyDetLinearMap3
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem aux_eq_lem_2204 {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem aux_eq_lem_8657 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem aux_eq_lem_12504 {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : aux_sym_87 (auxDef_2553 r (m + 1))) :
    ((weight (fun v : aux_sym_384 (auxDef_2553 r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * aux_sym_377 p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, aux_lem_25787, mul_add]
  | single v k =>
    have aux_sym_6589 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, aux_sym_9444.finsupp_eq_lem_38, aux_sym_3308, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at aux_sym_6589 ⊢
    rw [← Nat.add_sub_cancel' aux_sym_6589, pow_add]
    field_simp

theorem aux_lem_24186 : auxDef_1003 := by
  intro aux_sym_6395 hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ h_step_36383 he h_step_31735
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have aux_sym_6094 : 0 < p ^ m := pow_pos hp0 m
  have h_step_14950 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast aux_sym_6094
  set w : aux_sym_384 (auxDef_2553 r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ aux_sym_384 (auxDef_2553 r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (AuxStruct4 K (auxDef_2553 r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : aux_sym_87 (auxDef_2553 r (m + 1)) | aux_sym_377 p 1 I ≤ c})
  have h_step_13410 : ∀ Q' ∈ U, Q' ∈ aux_sym_7393 p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (aux_sym_7393 p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact aux_sym_9444.aux_sym_6734 hI Q) hQ'
  have h_step_20643 : ∀ Q' ∈ U, Q' ∈ submoduleDef_45 p (auxDef_2553 r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := submoduleDef_45 p (auxDef_2553 r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : aux_sym_377 p 1 a ≤ γ - aux_sym_377 p 1 I := aux_mem_lem_2196 I hQ ha
      show aux_sym_377 p 1 a ≤ γ
      linarith [aux_sym_9444.aux_le_lem_1892 (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : MvpolySubmoduleIdealStruct w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((aux_le_lem_6122 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : aux_sym_377 p 1 a ≤ γ := h_step_20643 Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [aux_eq_lem_12504, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h_step_14950.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) aux_sym_6094
    · have aux_sym_6589 : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel aux_sym_6589]
    · obtain ⟨R, hR, h_step_12408, hRS⟩ := h_step_31735
      refine ⟨R, ?_, h_step_12408, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h_step_36383) aux_sym_6094
  have aux_sym_5952 : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ aux_sym_7393 p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine aux_sym_9444.aux_le_lem_5763 ?_ Q (aux_mem_lem_2559 (h_step_13410 Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (aux_eq_lem_8657 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, aux_eq_lem_12504, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h_step_14950]
  obtain ⟨R, h_step_12408, hRS, h_step_45480, h_step_38055⟩ :=
    aux_sym_6395 (aux_sym_384 (auxDef_2553 r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (aux_sym_7393 p (c + δ) Q) hfd hlt aux_sym_5952
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h_step_22472 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with h_step_53689
  have hT : 0 < T := by
    rw [h_step_53689]
    exact_mod_cast Nat.mul_pos hδ aux_sym_6094
  have h_step_25880 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, h_step_53689, hwr, ← aux_eq_lem_2204, Nat.cast_le]
  have hfin : A.Finite := h_step_25880 ▸ finsupp_le_lem_16 h_step_22472 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => h_step_25880 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h_step_40890 := aux_le_lem_6238 h_step_22472 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h_step_22472 v
  have aux_sym_903 : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have aux_sym_1561 : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [h_step_53689]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h_step_40890
    exact h_step_40890.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have h_step_7688 : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [aux_sym_903]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) aux_sym_1561 k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, h_step_12408, by rwa [hrange] at hRS, h_step_45480, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_step_38055 a ha
  rw [aux_eq_lem_12504, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show aux_sym_377 p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_step_14950
  calc (p : ℝ) ^ m * aux_sym_377 p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left h_step_7688 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end aux_sym_5167.aux_sym_9444
