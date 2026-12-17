module

public import Proofs.Measure.MeasureIntegrableIntegralLe2
import Proofs.Polynomial.PolyMatrixDetEq3
import Proofs.Polynomial.PolyNnrealFinsetLe
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem sum_eq_lem_277 {k' : ℕ} (D : AuxStruct29 M k) (D' : AuxStruct29 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux_sym_366 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.aux_sym_228.step (a + (∑ v, q v : ℤ)) = D.aux_sym_228.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have h_step_12408 : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, AuxNs2652 (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have aux_sym_3811 : ∀ w, AuxNs2652 (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).aux_sym_366 (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, h_step_12408 w hw]
      exact AuxNs2652.aux_sym_256
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' h_step_12408 fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← AuxNs6545.aux_eq_lem_13198 D R int, ← AuxNs6545.aux_eq_lem_13198 D' R' aux_sym_3811]
  exact AuxNs6545.aux_eq_lem_6375 (AuxNs6545.aux_eq_lem_9362 (D := AuxNs6545.auxDef_9698 D R int) (D' := AuxNs6545.auxDef_9698 D' R' aux_sym_3811) hg hz h0 hR h_step_12408) sum a
theorem sum_eq_lem_482 {k' : ℕ} (D : AuxStruct29 M k) (D' : AuxStruct29 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux_sym_366 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.aux_sym_228.aux_sym_347 (c • p) = (D.aux_sym_228.aux_sym_347 p).aux_sym_366 (∑ v, q v : ℤ) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  change (D'.aux_sym_228.step a).aux_sym_347 (c • p) = (D.aux_sym_228.step (a - (∑ v, q v : ℤ))).aux_sym_347 p
  rw [AuxNs4727.aux_eq_lem_6979 _ p hc, ← aux_sym_10033.sum_eq_lem_277 D D' e q hg hz h0, sub_add_cancel]
theorem aux_le_lem_5152 (D D' : AuxStruct29 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.aux_sym_228.step a ≤ D'.aux_sym_228.step a := fun e => by
  simpa only [AuxStruct26.Sub.aux_eq_lem_13938] using
    AuxNs6545.aux_le_lem_6127 (f := 1) hg.symm (fun v b => (AuxStruct26.Sub.aux_eq_lem_13938 _).trans_le (hz v b)) a e
theorem aux_eq_lem_14601 (D D' : AuxStruct29 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.aux_sym_228.step a = (D.aux_sym_228.step a).aux_sym_1354 γ := by
  have int : ∀ v, AuxNs2652 (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← AuxNs6545.aux_eq_lem_13198 D' D.R int]
  exact AuxNs6545.aux_eq_lem_6663 (D' := AuxNs6545.auxDef_9698 D' D.R int) γ hg hz rfl _
theorem eq_of_matrix_det_lem_36 (D D' : AuxStruct29 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  aux_sym_6440.ext (funext fun a => (congrArg (AuxNs4727.aux_sym_347 · p)
    (aux_eq_lem_14601 D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (AuxNs4727.aux_eq_lem_2935 _ _ p))
theorem aux_eq_lem_7945 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (D : AuxStruct29 M k) (D' : AuxStruct29 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = aux_sym_3844.aux_decl_926 φ hφ (D.z v)) (a : ℝ) :
    D'.aux_sym_228.step a = (D.aux_sym_228.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := AuxNs6545.aux_exists_lem_315 D D'
  rw [← AuxNs6545.aux_eq_lem_13198 D R h, ← AuxNs6545.aux_eq_lem_13198 D' R h']
  exact AuxNs4727.ext (funext (AuxNs6545.aux_eq_lem_14679 (fun ι _ => aux_eq_lem_8930 φ hφ ι) (D := AuxNs6545.auxDef_9698 D R h) (D' := AuxNs6545.auxDef_9698 D' R h') hg
    (fun v b => congrArg (aux_sym_6440.step · b) (hz v)) rfl _))
theorem aux_eq_lem_1171 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (D : AuxStruct29 M k) (D' : AuxStruct29 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = aux_sym_3844.aux_decl_926 φ hφ (D.z v)) (p : K × K) :
    D'.aux_sym_228.aux_sym_347 p = aux_sym_3844.aux_decl_926 φ hφ (D.aux_sym_228.aux_sym_347 p) :=
  aux_sym_6440.ext (funext fun a => (congrArg (AuxNs4727.aux_sym_347 · p) (aux_eq_lem_7945 φ hφ D D' hg hz a)).trans (AuxNs4727.aux_eq_lem_14799 _ φ hφ p))
theorem aux_le_lem_8271 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (D : AuxStruct29 M k) (D' : AuxStruct29 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.aux_sym_4638 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p') := by
  obtain ⟨R, h, h'⟩ := AuxNs6545.aux_exists_lem_315 D D'
  rw [← AuxNs6545.aux_eq_lem_10511 D R h, ← AuxNs6545.aux_eq_lem_10511 D' R h']
  set D₁ := AuxNs6545.auxDef_9698 D R h
  set D₁' := AuxNs6545.auxDef_9698 D' R h'
  have range : D₁'.aux_sym_5734 = D₁.aux_sym_5734 := rfl
  have aux_sym_5298 : ∑ v, (D₁'.z v).aux_sym_181 = ∑ v, (D₁.z v).aux_sym_181 :=
    Finset.sum_congr rfl fun v _ => (congrArg aux_sym_6440.aux_sym_181 (hz v)).trans (d.aux_eq_lem_485 _)
  have aux_sym_8350 := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.aux_sym_5734)) =>
    (d.aux_sym_6370 _ _).ge.trans (aux_sym_3844.aux_le_lem_1915 (aux_le_lem_10513 d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.finset_sum_mem_lem_51 hp, ← range, D₁'.finset_sum_mem_lem_51 hp', aux_sym_5298, d.aux_sym_127] at aux_sym_8350
  exact (sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by linarith)
theorem aux_ne_zero_lem_566 (D : AuxStruct29 M k) (f : M.toAuxStruct26.subalgebraDef_25) (hf : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D.z v).step a) :
    (∀ e, (D.aux_decl_973 e).linearMapDef_4 f ≤ D.aux_decl_973 e) ∧ (∀ e e', (D.aux_sym_10797 e e').linearMapDef_4 f ≤ D.aux_sym_10797 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.aux_sym_228.aux_sym_347 p).step a).linearMapDef_4 f ≤ (D.aux_sym_228.aux_sym_347 p).step a :=
  ⟨AuxNs6545.aux_le_lem_6333 rfl rfl hf, AuxNs6545.aux_le_lem_9222 rfl rfl hf, fun p _ a => AuxNs6545.aux_le_lem_9779 (AuxNs6545.aux_le_lem_6127 rfl hf a) p⟩
theorem aux_lem_4136 (n n' : M.F) (hn : aux_sym_6440.aux_sym_9799 n n') (D : AuxStruct29 M k) (hk : ∀ v, aux_sym_6440.AuxNs5301 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : aux_sym_6440.AuxNs5301 n n' (D.aux_sym_228.aux_sym_347 p) := fun a => by
  have word : AuxStruct26.AuxNs457 {U | aux_sym_6440.AuxNs6352 n n' U} Unit ((D.aux_sym_228.aux_sym_347 p).step a) := by
    rw [D.aux_eq_lem_9634, D.aux_eq_lem_8791 _ hp]
    exact (D.aux_lem_23312 (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [aux_sym_3844.aux_eq_lem_9034] using aux_sym_3844.aux_lem_1533 hn (fun _ hU => hU) word
theorem nnreal_sum_eq_lem_3 (c : AuxNs66 M) (D D' : AuxStruct29 M k) (hg : D'.g = D.g)
    (hk : ∀ v, aux_sym_6440.AuxNs5301 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, aux_sym_8686, total, aux_sym_4418, steps, -, aux_sym_10934⟩ := c.aux_lem_251
  refine (aux_sym_6440.aux_eq_lem_1030 (AuxNs6545.nnreal_le_of_finset_i_sup_lem aux_sym_8686 total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let aux_sym_9049 : AuxStruct29 M k :=
      { D with z := fun v => (D.z v).aux_sym_366 (a v * m : ℤ), R := _, int := fun v => (D.int v).aux_sym_366 _ }
    have shift := sum_eq_lem_277 D aux_sym_9049 (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.aux_sym_228.step b).aux_sym_347 p).linearMapDef_4 (π m) ≤ _
    rw [← shift]
    refine AuxNs6545.aux_le_lem_9779 (AuxNs6545.aux_le_lem_6127 (D := aux_sym_9049) hg (fun v b' => ?_) _) p
    rw [hz]
    exact AuxNs6545.nnreal_le_lem_74 aux_sym_4418 (fun b'' => (aux_sym_10934 _).1 (hk v b'')) (a v) m b'
  · simp only [D.sum_eq_lem_765 hp, D'.sum_eq_lem_765 hp, hz, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end aux_sym_10033
end aux_sym_4249
