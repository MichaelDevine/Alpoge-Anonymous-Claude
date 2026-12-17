module
public import Proofs.Measure.MeasureGaloisNumberField284
import Proofs.Measure.MeasureGaloisNumberField322
import Proofs.Galois.GaloisNumberFieldDist28
import Proofs.Galois.GaloisNumberFieldAlgHom33
import Proofs.Galois.GaloisNumberFieldAlgHomLe61
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.Galois.GaloisNumberFieldAlgHomLe70
import Proofs.ZMod.ZmodFinsetCard11
import Proofs.Measure.MeasureFilterLog10
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace MeasureGaloisNs45

theorem aux_le_lem_4396 {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have aux_sym_10106 : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have h_step_21241 : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem aux_le_lem_100 {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ aux_sym_9572
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ aux_sym_9572 hk))

end MeasureGaloisNs45

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace AuxNs4346

theorem aux_eq_zero_lem_342 [NeZero w.m0] (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : AuxStruct286}
    (hT : s.T = D.aux_sym_5316.T) (J : ∀ α, w.AuxNs3532 s (D.M α) (fun τ' => (algHomDef_44 D.σ (D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)) ((D.aux_sym_8806 α).auxDef_13255 (D.iA α)) τ').aux_sym_3831))
    (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (hX : AuxNs2909 (fun o i => X i o)) :
    AuxNs3846 (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X) ⊞₂ aux_sym_9505 w.W (fun o i => D.auxDef_2719 X i o)) ∧ (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X) ⊞₂ aux_sym_9505 w.W (fun o i => D.auxDef_2719 X i o)).aux_sym_181 = 0 ∧
      aux_sym_34 (fun o i => X i o) (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X) ⊞₂ aux_sym_9505 w.W (fun o i => D.auxDef_2719 X i o)) ∧
      aux_sym_2804 (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X)) ^ 2 + H (fun o i => D.auxDef_2719 X i o) ≤ D.aux_sym_5316.T ^ 9 - D.aux_sym_5316.T ^ 8 := by
  classical
  have h_step_33693 : ∀ i, AuxNs2909 (X i) := (aux_iff_lem_1763.mp hX).1
  have h_step_290 : ∀ α, aux_sym_3147 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.fld_1219 α]
    simp only [aux_sym_7425.M, aux_sym_7425.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, AuxNs2909 (auxDef_14257 D X i) := fun i =>
    aux_sym_1069.aux_sym_9113 (aux_lem_32402 (h_step_290 i.1) (D.fld_713 i.1) (h_step_33693 i))
  have h_step_51081 : ∀ i : κ × Fin D.N, auxDef_10189 (auxDef_14257 D X i) (fun o i => X i o) := fun i o o' h => by
    show zmodDef_208 w.m0 (D.M i.1) (X i o) = zmodDef_208 w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_step_1540 : auxDef_10189 (fun o i => D.auxDef_2719 X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = auxDef_7646 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have h_step_46122 : Loc (fun o i => D.auxDef_2719 X i o) := hX.1.aux_decl_1006 h_step_1540
  have hk' : ∀ i : κ × Fin D.N, aux_sym_34 (auxDef_14257 D X i) (w.aux_sym_8035 (J i.1) (auxDef_14257 D X i)) ∧ AuxNs3846 (w.aux_sym_8035 (J i.1) (auxDef_14257 D X i)) :=
    fun i => (aux_lem_16178 w.toAuxStruct6 (auxDef_14257 D X i)).aux_sym_4518 fun τ' _ =>
      ⟨(AuxNs1686.AuxStruct96.aux_sym_2841 w (J i.1 τ').toAuxStruct96).eqv.aux_sym_35 (hmid i),
        (AuxNs1686.AuxStruct96.aux_sym_2841 w (J i.1 τ').toAuxStruct96).aux_sym_3123 _ (hmid i)⟩
  have hY : w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X) ∈ auxDef_11741 w.toAuxStruct6 (fun o i => X i o) :=
    (aux_lem_16178 w.toAuxStruct6 (fun o i => X i o)).aux_sym_4518 fun i _ => ⟨(hk' i).1.mono (h_step_51081 i), (hk' i).2⟩
  have hR : aux_sym_9505 w.W (fun o i => D.auxDef_2719 X i o) ∈ auxDef_11741 w.toAuxStruct6 (fun o i => X i o) :=
    ⟨(aux_sym_9660 h_step_46122).mono h_step_1540, aux_lem_13361 h_step_46122⟩
  have hS := (aux_lem_16178 w.toAuxStruct6 (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.aux_sym_181, hS.1, ?_⟩
  set T : ℝ := D.sc.T with h_step_53689
  have h_step_49552 : (100 : ℝ) ≤ T := D.sc.aux_sym_5686
  have h_step_35489 : D.aux_sym_5316.T = T ^ k := D.fld_2165.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have h_step_45764 : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.finrank_card_eq_lem]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.finrank_card_eq_lem]; exact Module.finrank_pos
    exact_mod_cast this
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := hD1.trans w.card_le_lem_138
  have h_step_53920 : d ≤ T := by
    rw [h_step_45764]
    exact w.card_le_lem_138.trans ((le_self_pow₀ h_step_18879 (by norm_num)).trans D.aux_sym_7415.2.2.2)
  have aux_sym_6653 : 0 ≤ d := by rw [h_step_45764]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have h_step_37854 : 0 ≤ A := Nat.cast_nonneg _
  have h_step_590 : A ≤ T ^ k := by
    refine MeasureGaloisNs45.aux_le_lem_100 (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.aux_sym_9794
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have h_step_6507 : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.aux_sym_5316.T with hx
  have h_step_6518 : (100 : ℝ) ≤ x := D.aux_sym_5316.aux_sym_5686
  have h_step_53037 : s.T = x := hT
  have h_step_55190 : aux_sym_2804 (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X)) ≤ A * (d * (2 * √x)) := by
    unfold AuxNs1686.algHomNnrealFinsetDef
    refine (GaloisNumberFieldNs129.le_of_finset_lem_146 w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => GaloisNumberFieldNs34.alg_hom_card_le_of_nnreal_lem w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_53037]
  have hsq : aux_sym_2804 (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := aux_sym_6881 (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X))
    have h1 : aux_sym_2804 (w.algHomNnrealFinsetDef (fun i : κ × Fin D.N => J i.1) (auxDef_14257 D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 h_step_55190 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [h_step_35489]; exact h_step_590
    have hdx : d ≤ x := by rw [h_step_35489]; exact h_step_53920.trans h_step_6507
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ h_step_37854 hAx 2) (pow_le_pow_left₀ aux_sym_6653 hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.aux_sym_1782 α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.aux_sym_1782 α) ≤ aux_sym_9753 ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.aux_sym_1782 α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [aux_sym_7425.aux_sym_1782, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have h_step_40234 : aux_sym_9753 = w.m0 * D.M α * D.v₁ * D.v' α := (D.fld_713 α).trans (by rw [h_step_290 α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = aux_sym_9753 := h_step_40234.symm
    have hpos : (0 : ℝ) < Fintype.card (D.aux_sym_1782 α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.aux_sym_1782 α)) ≤ Real.log ((aux_sym_9753 : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 := by rw [Real.log_pow]
      _ ≤ D.z := D.log_card_fld_2
  have hH : H (fun o i => D.auxDef_2719 X i o) ≤ A * T := by
    refine (aux_sym_9833.log_card_le_lem_38 h_step_46122).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.aux_sym_1782 i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.aux_sym_7790
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_43708 : H (fun o i => D.auxDef_2719 X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [h_step_35489]; exact h_step_590
    have h_step_17829 : T ≤ x := by rw [h_step_35489]; exact h_step_6507
    rw [pow_two]
    exact mul_le_mul hAx h_step_17829 (by linarith) (by linarith)
  exact MeasureGaloisNs45.aux_le_lem_4396 h_step_6518 hsq h_step_43708

end AuxNs4346
end aux_sym_9833.Field.AuxNs305
