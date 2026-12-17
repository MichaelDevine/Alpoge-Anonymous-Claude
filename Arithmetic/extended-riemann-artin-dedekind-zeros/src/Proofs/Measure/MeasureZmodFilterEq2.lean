module

public import Proofs.Topology.ZmodFilterFinset2
import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasureDistNnreal4
import Proofs.Measure.MeasureZmodDist43
import Proofs.Metric.DistNnrealFinset19
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasureFilterDist22
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4212

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace MeasureZmodNs6

variable {w : aux_sym_9833.AuxNs1686}

theorem eq_of_nnreal_lem_154 {Γ : Type} (X : aux_sym_1797 → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    aux_decl_921 X (K • z) = K • aux_decl_921 X z := by
  have hc := aux_lem_5172 (X := w.A.M.F) X
  have hp := dist_le_lem_121 hc.1 hc.2 z
  refine AuxNs6234.aux_eq_lem_5884 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [aux_sym_1725, aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [aux_eq_lem_14871, aux_sym_3973, show aux_decl_921 X z = AuxNs355.proj {y | aux_sym_34 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem aux_eq_lem_12314 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] {y y' : AuxStruct302 w (Γ × Φ)} (X : aux_sym_1797 → Γ)
    (h : ∀ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U) → y.Y (aux_sym_352 X U) = y'.Y (aux_sym_352 X U)) :
    (AuxNs207.push y).Y X = (AuxNs207.push y').Y X := by
  show AuxNs207.auxDef_1542 y X = AuxNs207.auxDef_1542 y' X
  unfold AuxNs207.auxDef_1542
  split_ifs with h1
  · rw [h _ h1.choose_spec]
  · rfl

theorem aux_exists_lem_569 {Γ Φ : Type} [Fintype Γ] [Fintype Φ] [Nonempty Φ] {X : aux_sym_1797 → Γ}
    (hX : AuxNs2909 X) : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U) := by
  obtain ⟨U, hU, hi⟩ := aux_lem_9289 Φ hX.1
  exact ⟨U, aux_sym_3104.2 ⟨hX, hU, hi.symm⟩⟩

theorem zmod_eq_lem_207 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (((aux_decl_351 n j p).val : ℕ) : ZMod (2 ^ n)) = p.1 := by
  rw [eq_of_zmod_lem_138 hnj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem eq_of_zmod_lem_139 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (aux_decl_351 n j p).val / 2 ^ n = p.2.val := by
  have hP : 0 < 2 ^ n := by positivity
  rw [eq_of_zmod_lem_138 hnj, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]

def aux_sym_271 {n j : ℕ} (hnj : n ≤ j) (θ ρ : ℝ≥0) (F : AuxStruct302 w (ZMod (2 ^ j))) :
    AuxStruct302 w (ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :=
  AuxNs207.nnreal_aux ρ Prod.snd
    (AuxNs207.aux_sym_254 _ (AuxNs207.aux_lem_18682 (Equiv.ofBijective _ (aux_bijective_lem_47 hnj))) (AuxStruct302.smul θ F))

theorem sqrt_of_zmod_dist_lem {sc : AuxStruct286} {j : ℕ} (hj : sc.n ≤ j) (F : AuxStruct302 w (ZMod (2 ^ j))) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ B : aux_sym_1797 → ZMod (2 ^ j), AuxNs2909 B →
      dist (aux_decl_921 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (F.Y B ⊞₂ (sc.T ^ 2).toNNReal • aux_sym_9505 w.A.toAuxStruct53 fun o => (B o).val / 2 ^ sc.n))
        (aux_sym_9505 w.A.toAuxStruct53 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    AuxNs207.aux_sym_7087 (AuxNs207.push (aux_sym_271 hj θ (θ * (sc.T ^ 2).toNNReal) F)) (AuxStruct302.aux_sym_8746 θ) (θ * Real.sqrt E) := by
  intro A hA
  have hex := aux_exists_lem_569 (Φ := ZMod (2 ^ (j - sc.n))) hA
  have hU : AuxNs2909 (aux_sym_352 A hex.choose) := hex.choose_spec
  have h_step_27571 : (AuxNs207.push (aux_sym_271 hj θ (θ * (sc.T ^ 2).toNNReal) F)).Y A =
      aux_decl_921 A ((aux_sym_271 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (aux_sym_352 A hex.choose)) := by
    show AuxNs207.auxDef_1542 _ A = _
    rw [AuxNs207.auxDef_1542, dif_pos hex]
  have hB : AuxNs2909 fun o => aux_decl_351 sc.n j (A o, hex.choose o) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.ofBijective _ (aux_bijective_lem_47 hj))) _ hU
  have aux_sym_8976 : (fun o => ((aux_decl_351 sc.n j (A o, hex.choose o)).val : ZMod (2 ^ sc.n))) = A :=
    funext fun o => zmod_eq_lem_207 hj (A o, hex.choose o)
  have h_step_30432 : aux_sym_9505 w.A.toAuxStruct53 (fun o => (aux_decl_351 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) =
      aux_sym_9505 w.A.toAuxStruct53 hex.choose := by
    have e : (fun o => (aux_decl_351 sc.n j (A o, hex.choose o)).val / 2 ^ sc.n) = fun o => (hex.choose o).val :=
      funext fun o => eq_of_zmod_lem_139 hj (A o, hex.choose o)
    rw [e]
    exact aux_eq_lem_12077 (fun _ _ h => congrArg ZMod.val h) (fun _ _ h => ZMod.val_injective _ h)
  have h1 := htop _ hB
  rw [aux_sym_8976, h_step_30432] at h1
  have hY : (aux_sym_271 hj θ (θ * (sc.T ^ 2).toNNReal) F).Y (aux_sym_352 A hex.choose) =
      θ • (F.Y (fun o => aux_decl_351 sc.n j (A o, hex.choose o)) ⊞₂
        (sc.T ^ 2).toNNReal • aux_sym_9505 w.A.toAuxStruct53 hex.choose) := by
    rw [aux_sym_7451, ← mul_smul]
    rfl
  rw [h_step_27571, hY, eq_of_nnreal_lem_154]
  show dist (θ • _) (θ • aux_sym_9505 w.A.toAuxStruct53 A) ≤ _
  rw [aux_sym_10020.aux_sym_9889]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

def aux_sym_313 {sc : AuxStruct286} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i) (θ ρ : ℝ≥0)
    (F : ∀ i, AuxStruct302 w (ZMod (2 ^ k i))) :
    ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (2 ^ sc.n) × ZMod (2 ^ (k α.2 - sc.n))) :=
  fun α => aux_sym_271 (hk α.2) θ ρ (F α.2)

theorem sqrt_card_eq_of_nnreal_lem {σ : Type} [Fintype σ] (θ : ℝ≥0) (E : ℝ) :
    Real.sqrt (∑ _α : σ, ((θ : ℝ) * Real.sqrt E) ^ 2) = θ * Real.sqrt (Fintype.card σ * E) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hE : 0 ≤ E
  · rw [mul_pow, Real.sq_sqrt hE, ← mul_assoc, mul_comm (Fintype.card σ : ℝ), mul_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg θ)]
  · push_neg at hE
    have h2 : (Fintype.card σ : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE.le
    rw [Real.sqrt_eq_zero'.2 hE.le, Real.sqrt_eq_zero'.2 h2]
    simp

end MeasureZmodNs6

theorem sqrt_card_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {κ m : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, sc.n ≤ k i)
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AuxNs3805 sc (2 ^ k i) a) (θ : ℝ≥0) {E : ℝ}
    (htop : ∀ i, ∀ B : aux_sym_1797 → ZMod (2 ^ k i), AuxNs2909 B →
      dist (aux_decl_921 (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          ((J i).Y B ⊞₂ (sc.T ^ 2).toNNReal • aux_sym_9505 w.A.toAuxStruct53 fun o => (B o).val / 2 ^ sc.n))
        (aux_sym_9505 w.A.toAuxStruct53 fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ E) :
    AuxNs207.aux_sym_7087
      (AuxNs207.push (AuxNs207.add
        (AuxNs207.aux_sym_254 (auxDef_11098 (κ := κ) hk) (AuxNs207.aux_lem_18682 (auxDef_11098 (κ := κ) hk))
          (AuxStruct302.smul θ (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302)))
        (AuxNs207.nnreal_aux (θ * (sc.T ^ 2).toNNReal) Prod.snd AuxNs207.aux_sym_256)))
      (AuxStruct302.aux_sym_8746 θ) (θ * Real.sqrt (Fintype.card (AuxStruct196 κ m) * E)) := by
  have hN := AuxNs207.aux_sym_7087.aux_decl_151 (F := fun α => AuxNs207.push (MeasureZmodNs6.aux_sym_313 (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal)
      (fun i => (J i).toAuxStruct96.toAuxStruct302) α))
    (F' := fun _ : AuxStruct196 κ m => AuxStruct302.aux_sym_8746 (w := w) (Γ := ZMod (2 ^ sc.n)) θ)
    fun α => MeasureZmodNs6.sqrt_of_zmod_dist_lem (hk α.2) _ θ (htop α.2)
  rw [MeasureZmodNs6.sqrt_card_eq_of_nnreal_lem] at hN
  intro X hX
  obtain ⟨h_step_6166, h_step_33693⟩ := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  have hR : (AuxStruct302.aux_sym_8746 (w := w) θ).Y X =
      (AuxStruct302.aux_decl_151 fun _ : AuxStruct196 κ m => AuxStruct302.aux_sym_8746 (w := w) (Γ := ZMod (2 ^ sc.n)) θ).Y X := by
    show θ • aux_sym_9505 w.A.toAuxStruct53 X = aux_sym_4518 Finset.univ fun α => θ • aux_sym_9505 w.A.toAuxStruct53 fun o => X o α
    rw [← aux_sym_1256.aux_sym_670, aux_sym_9833.finset_eq_lem_162 w.A h_step_33693 fun α => (h_step_6166 α).1]
  rw [MeasureZmodNs6.aux_eq_lem_12314 (y' := AuxNs207.aux_sym_254 AuxNs207.auxDef_10805 (AuxNs207.aux_lem_18682 AuxNs207.auxDef_10805)
      (AuxStruct302.aux_decl_151 (MeasureZmodNs6.aux_sym_313 (κ := κ) hk θ (θ * (sc.T ^ 2).toNNReal) fun i => (J i).toAuxStruct96.toAuxStruct302))) X ?_,
    AuxNs207.aux_eq_lem_6429 _ X hX, hR]
  · exact hN X hX
  intro U hU
  have hV : AuxNs2909 fun o => AuxNs207.auxDef_10805 (aux_sym_352 X U o) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 AuxNs207.auxDef_10805) _ hU
  have h_step_4437 : AuxNs2909 U := (aux_sym_3104.1 hU).2.1
  obtain ⟨-, h_step_54534⟩ := (aux_iff_lem_1763 (E := fun α o => U o α)).1 h_step_4437
  have hP := AuxNs3428.of_nnreal_lem_384
    (fun α : AuxStruct196 κ m => AuxNs207.aux_sym_254 _ (AuxNs207.aux_lem_18682 (Equiv.ofBijective _ (aux_bijective_lem_47 (hk α.2))))
      (AuxStruct302.smul θ (J α.2).toAuxStruct96.toAuxStruct302))
    (fun _ => Prod.snd) (θ * (sc.T ^ 2).toNNReal) _ hV h_step_54534
  refine Eq.trans ?_ hP.symm
  change (θ • AuxStruct302.auxDef_6884 _ _) ⊞₂ ((0 : w.A.M.F) ⊞₂ (θ * (sc.T ^ 2).toNNReal) • aux_sym_9505 w.A.toAuxStruct53 _) = _
  rw [aux_sym_3680]
  unfold AuxStruct302.auxDef_6884
  rw [aux_sym_1256.aux_sym_670]
  rfl

end aux_sym_10207.Filter.AuxNs4212
