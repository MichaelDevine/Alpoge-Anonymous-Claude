module
public import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Polynomial.PolyMatrixDetLe13
import Proofs.Polynomial.PolyNnrealFinsetLe2
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasurableMeasureIntegrableEq41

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
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, AuxNs2652 (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, AuxNs2652 (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).aux_sym_366 (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ AuxNs2652.aux_sym_256
  have h_step_10213 : ((AuxNs6545.auxDef_9698 D' R₂ h₂).aux_sym_5734 : ℤ) = (AuxNs6545.auxDef_9698 D R₁ h₁).aux_sym_5734 + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← AuxNs6545.aux_eq_lem_13198 D' R₂ h₂, ← AuxNs6545.aux_eq_lem_13198 D R₁ h₁]
  exact AuxNs6545.aux_eq_lem_6375 (AuxNs6545.aux_eq_lem_9362 (D := AuxNs6545.auxDef_9698 D R₁ h₁)
    (D' := AuxNs6545.auxDef_9698 D' R₂ h₂) hg hz h0 hR hoff) h_step_10213 a

theorem sum_eq_lem_482 {k' : ℕ} (D : AuxStruct29 M k) (D' : AuxStruct29 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux_sym_366 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.aux_sym_228.aux_sym_347 (c • p) = (D.aux_sym_228.aux_sym_347 p).aux_sym_366 (∑ v, q v : ℤ) := by
  refine aux_sym_6440.ext (funext fun b => ?_)
  change (D'.aux_sym_228.step b).aux_sym_347 (c • p) = (D.aux_sym_228.step (b - (∑ v, q v : ℤ))).aux_sym_347 p
  rw [AuxNs4727.aux_eq_lem_6979 _ _ hc, ← sum_eq_lem_277 D D' e q hg hz h0, sub_add_cancel]

theorem aux_le_lem_5152 (D D' : AuxStruct29 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.aux_sym_228.step a ≤ D'.aux_sym_228.step a :=
  AuxNs4727.aux_iff_lem_16.2 fun e => by
    simpa only [AuxStruct26.Sub.aux_eq_lem_13938] using AuxNs6545.aux_le_lem_6127 (f := 1) hg.symm
      (fun v b => by simpa only [AuxStruct26.Sub.aux_eq_lem_13938] using hz v b) a e

theorem aux_eq_lem_14601 (D D' : AuxStruct29 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.aux_sym_228.step a = (D.aux_sym_228.step a).aux_sym_1354 γ := by
  have h : ∀ v, AuxNs2652 (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← AuxNs6545.aux_eq_lem_13198 D' D.R h a]
  exact AuxNs6545.aux_eq_lem_6663 (D := D) (D' := AuxNs6545.auxDef_9698 D' D.R h) γ hg hz rfl (D.aux_sym_204 a)

theorem eq_of_matrix_det_lem_36 (D D' : AuxStruct29 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  change (D'.aux_sym_228.step a).aux_sym_347 p = (D.aux_sym_228.step a).aux_sym_347 _
  rw [aux_eq_lem_14601 D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, AuxNs4727.aux_eq_lem_2935]
  rfl

theorem aux_eq_lem_7945 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (D : AuxStruct29 M k) (D' : AuxStruct29 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = aux_sym_3844.aux_decl_926 φ hφ (D.z v)) (a : ℝ) :
    D'.aux_sym_228.step a = (D.aux_sym_228.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := AuxNs6545.aux_exists_lem_315 D D'
  rw [← AuxNs6545.aux_eq_lem_13198 D' R hR' a, ← AuxNs6545.aux_eq_lem_13198 D R hR a]
  exact AuxNs4727.ext (funext fun e => AuxNs6545.aux_eq_lem_14679 (D := AuxNs6545.auxDef_9698 D R hR)
    (D' := AuxNs6545.auxDef_9698 D' R hR') (aux_eq_lem_8930 φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((AuxNs6545.auxDef_9698 D R hR).aux_sym_204 a) e)

theorem aux_eq_lem_1171 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (D : AuxStruct29 M k) (D' : AuxStruct29 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = aux_sym_3844.aux_decl_926 φ hφ (D.z v)) (p : K × K) :
    D'.aux_sym_228.aux_sym_347 p = aux_sym_3844.aux_decl_926 φ hφ (D.aux_sym_228.aux_sym_347 p) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  change (D'.aux_sym_228.step a).aux_sym_347 p = φ.app Unit ((D.aux_sym_228.step a).aux_sym_347 p)
  rw [aux_eq_lem_7945 φ hφ D D' hg hz a, AuxNs4727.aux_eq_lem_14799 _ φ hφ]

theorem aux_le_lem_8271 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) (D : AuxStruct29 M k) (D' : AuxStruct29 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.aux_sym_4638 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p') := by
  obtain ⟨R, hR, hR'⟩ := AuxNs6545.aux_exists_lem_315 D D'
  set E := AuxNs6545.auxDef_9698 D R hR
  set E' := AuxNs6545.auxDef_9698 D' R hR'
  have hE := E.finset_sum_mem_lem_51 hp
  have h_step_42058 := E'.finset_sum_mem_lem_51 hp'
  rw [AuxNs6545.aux_eq_lem_10511] at hE h_step_42058
  have hm : ∑ v, (E'.z v).aux_sym_181 = ∑ v, (E.z v).aux_sym_181 :=
    Finset.sum_congr rfl fun v _ => (congrArg aux_sym_6440.aux_sym_181 (hz v)).trans (d.aux_eq_lem_485 _)
  rw [show E'.aux_sym_5734 = E.aux_sym_5734 from rfl, hm, d.aux_sym_127] at h_step_42058
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.aux_sym_5734)) fun e _ =>
    (d.aux_sym_6370 _ _).symm.trans_le (aux_sym_3844.aux_le_lem_1915 (aux_le_lem_10513 d E E' hg rfl hz (e + 1)))
  nlinarith [aux_sym_6881 (D.aux_sym_228.aux_sym_347 p), aux_sym_6881 (D'.aux_sym_228.aux_sym_347 p')]

theorem aux_ne_zero_lem_566 (D : AuxStruct29 M k) (f : M.toAuxStruct26.subalgebraDef_25) (hf : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D.z v).step a) :
    (∀ e, (D.aux_decl_973 e).linearMapDef_4 f ≤ D.aux_decl_973 e) ∧ (∀ e e', (D.aux_sym_10797 e e').linearMapDef_4 f ≤ D.aux_sym_10797 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.aux_sym_228.aux_sym_347 p).step a).linearMapDef_4 f ≤ (D.aux_sym_228.aux_sym_347 p).step a := by
  have h₂ : ∀ e e', (D.aux_sym_10797 e e').linearMapDef_4 f ≤ D.aux_sym_10797 e e' := fun e e' => AuxNs6545.aux_le_lem_9222 rfl rfl hf e e'
  refine ⟨fun e => AuxNs6545.aux_le_lem_6333 rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [AuxStruct29.aux_eq_lem_9634]
  exact AuxNs6545.aux_le_lem_9779 (𝔟 := D.aux_sym_7152 (D.aux_sym_204 a)) (h_step_20252 := D.aux_sym_7152 (D.aux_sym_204 a)) (h₂ _) p

theorem aux_lem_4136 (n n' : M.F) (hn : aux_sym_6440.aux_sym_9799 n n') (D : AuxStruct29 M k) (hk : ∀ v, aux_sym_6440.AuxNs5301 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : aux_sym_6440.AuxNs5301 n n' (D.aux_sym_228.aux_sym_347 p) := fun a => by
  have hw := (D.aux_lem_23312 (𝒰 := {S | aux_sym_6440.AuxNs6352 n n' S}) (fun v b => .gen (hk v b)) (D.aux_sym_204 a) (D.aux_sym_204 a)).1
  have h := aux_sym_3844.aux_lem_1533 hn (fun U hU => hU) (hw.map (aux_sym_8762 p _))
  rwa [aux_sym_3844.aux_eq_lem_9034, aux_sym_3844.aux_eq_lem_9034, ← D.aux_eq_lem_8791 _ hp, ← AuxStruct29.aux_eq_lem_9634] at h

theorem nnreal_sum_eq_lem_3 (c : AuxNs66 M) (D D' : AuxStruct29 M k) (hg : D'.g = D.g)
    (hk : ∀ v, aux_sym_6440.AuxNs5301 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, aux_sym_8686, total, aux_sym_4418, steps, -, aux_sym_10934⟩ := c.aux_lem_251
  refine (aux_sym_6440.aux_eq_lem_1030 (fun α β => AuxNs6545.nnreal_le_of_finset_i_sup_lem (n := ∑ v, a v) aux_sym_8686 total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let aux_sym_9049 : AuxStruct29 M k := ⟨D.g, D.det, D.aux_sym_6434, fun v => (D.z v).aux_sym_366 (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).aux_sym_366 _⟩
    have hs := sum_eq_lem_277 D aux_sym_9049 (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.aux_sym_228.step α).aux_sym_347 p).linearMapDef_4 (π m) ≤ (D'.aux_sym_228.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).aux_sym_347 p
    rw [hb, ← hs]
    exact AuxNs6545.aux_le_lem_9779 (fun e => AuxNs6545.aux_le_lem_6127 (D := aux_sym_9049) hg (fun v b => by
      rw [hz v]; exact AuxNs6545.nnreal_le_lem_74 aux_sym_4418 (fun b m => (aux_sym_10934 _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [AuxStruct29.sum_eq_lem_765 _ hp, AuxStruct29.sum_eq_lem_765 _ hp]
    simp only [hz, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end aux_sym_10033
end aux_sym_4249
