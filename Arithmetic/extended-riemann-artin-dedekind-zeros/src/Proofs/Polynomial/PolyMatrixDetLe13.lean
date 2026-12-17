module
public import Proofs.Polynomial.PolyMatrixDet39
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2
import Proofs.Polynomial.PolyMatrixDetEq23

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs6545
open AuxStruct26 AuxStruct26.Sub
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} {k k' : ℕ}

private theorem aux_le_lem_10535 {f : M.toAuxStruct26.subalgebraDef_25} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).linearMapDef_4 f ≤ B j) : (aux_sym_3244 A).linearMapDef_4 f ≤ aux_sym_3244 B :=
  aux_iff_lem_1027.2 fun x hx =>
    (aux_iff_lem_857 _ _).2 fun j => aux_iff_lem_1027.1 (h j) (fun _ => x j) ((aux_iff_lem_857 _ _).1 hx j)

private theorem aux_eq_lem_15231 {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (aux_sym_3244 A) = aux_sym_3244 fun j => φ.app Unit (A j) := by
  unfold aux_sym_3244; rw [hφ.i_inf_eq_lem_2]; exact iInf_congr fun j => φ.matrix_fld_24 _ _

theorem aux_eq_lem_9362 {D : AuxStruct29 M k} {D' : AuxStruct29 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux_sym_366 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (h_step_12408 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.aux_decl_973 n = D.aux_decl_973 n := by
  have aux_sym_6589 : ∀ v, aux_decl_349 (D'.g (e v)) (aux_sym_5829 D' (e v)) n = aux_decl_349 (D.g v) (aux_sym_5829 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : aux_sym_5829 D' (e v) = aux_sym_5829 D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [aux_sym_5829, hz, aux_sym_6440.aux_sym_3903, this]; congr 1; ring
    rw [eq_of_det_lem_22 (D.det v) (D'.det _) hc (aux_mono_lem_108 D' _), hl]
  ext x
  simp only [aux_iff_lem_427]
  refine ⟨fun h v => aux_sym_6589 v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (aux_sym_6589 v).symm ▸ h v
  · rw [eq_of_det_lem_32 (D'.det w) fun j => by simp [aux_sym_5829, h0 w hw, h_step_12408 w hw, aux_sym_6440.aux_sym_8603]]
    trivial

theorem matrix_eq_lem_297 {D D' : AuxStruct29 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.aux_decl_973 n = (D.aux_decl_973 n).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [AuxStruct29.aux_decl_973, hg, hz, hR, eq_of_matrix_lem_552, ← Sub.aux_eq_lem_195, AuxNs1519.matrix_eq_lem_290 γ,
      aux_sym_3844.i_inf_eq_lem]

theorem aux_eq_lem_14679 {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {D : AuxStruct29 M k} {D' : AuxStruct29 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.aux_sym_10797 e e' = φ.app _ (D.aux_sym_10797 e e') := by
  have hG : ∀ n, D'.aux_decl_973 n = φ.app _ (D.aux_decl_973 n) := fun n => by
    simp only [AuxStruct29.aux_decl_973, hφ.i_inf_eq_lem_2, φ.aux_sym_2216, aux_eq_lem_15231 hφ, hz, hg, hR]
  have h_step_10213 : D'.aux_sym_5734 = D.aux_sym_5734 := by simp only [AuxStruct29.aux_sym_5734, hR]
  have hl : D'.aux_sym_6066 = D.aux_sym_6066 := by simp only [AuxStruct29.aux_sym_6066, hg, hR]
  simp only [AuxStruct29.aux_sym_10797]
  rw [h_step_10213, hl]
  simp only [AuxStruct29.aux_decl_813, hG, φ.matrix_fld_24, hφ.i_sup_eq_lem_71, φ.aux_sym_2216]

theorem aux_le_lem_6333 {f : M.toAuxStruct26.subalgebraDef_25} {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D'.z v).step a) (n : ℕ) : (D.aux_decl_973 n).linearMapDef_4 f ≤ D'.aux_decl_973 n := by
  simp only [AuxStruct29.aux_decl_973, hg, hR]
  exact le_iInf fun v => (Sub.aux_le_lem_3456 f (iInf_le _ v)).trans <| by
    rw [eq_of_matrix_lem_313]; exact aux_lem_91 _ (aux_le_lem_10535 fun j => hz v _)

def auxDef_11467 (f : M.toAuxStruct26.subalgebraDef_25) (𝔟 : AuxNs4727 M) : AuxNs4727 M :=
  ⟨fun e => (𝔟.b e).linearMapComapDef_2 f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (aux_sym_47 _ (auxDef_4167 α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← eq_of_matrix_lem_516, ← 𝔟.sat α β e h]; rfl⟩

theorem aux_le_lem_9779 {f : M.toAuxStruct26.subalgebraDef_25} {𝔟 h_step_20252 : AuxNs4727 M} (h : ∀ e, (𝔟.b e).linearMapDef_4 f ≤ h_step_20252.b e) (p : K × K) :
    (𝔟.aux_sym_347 p).linearMapDef_4 f ≤ h_step_20252.aux_sym_347 p := by
  simp only [AuxNs4727.aux_sym_347, aux_sym_3844.i_sup_eq_lem_75]
  exact iSup_mono fun e => (eq_of_matrix_lem_313 f _ _).trans_le (aux_lem_91 _ (h e))

theorem aux_iff_lem_2055 (γ : GL (Fin 2) K) {𝔟 h_step_20252 : AuxNs4727 M} : 𝔟.aux_sym_1354 γ ≤ h_step_20252 ↔ 𝔟 ≤ h_step_20252.aux_sym_1354 γ⁻¹ := by
  rw [AuxNs4727.aux_iff_lem_16, AuxNs4727.aux_iff_lem_16]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (h_step_20252.b e).map _
  rw [iff_of_matrix_lem_7, AuxNs1519.matrix_eq_lem_290 γ⁻¹, inv_inv]

variable [Infinite K]

theorem aux_eq_lem_6375 {D : AuxStruct29 M k} {D' : AuxStruct29 M k'} {q : ℤ} (hG : ∀ n, D'.aux_decl_973 n = D.aux_decl_973 n)
    (hR : (D'.aux_sym_5734 : ℤ) = D.aux_sym_5734 + q) (a : ℝ) : D'.aux_sym_228.step (a + q) = D.aux_sym_228.step a := by
  show D'.aux_sym_7152 (D'.aux_sym_204 (a + q)) = D.aux_sym_7152 (D.aux_sym_204 a)
  have : D'.aux_sym_204 (a + q) = D.aux_sym_204 a := by
    simp only [AuxStruct29.aux_sym_204, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact aux_eq_lem_3175 (hG _)

theorem aux_eq_lem_6663 {D D' : AuxStruct29 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.aux_sym_7152 e = (D.aux_sym_7152 e).aux_sym_1354 γ := by
  refine le_antisymm (aux_iff_lem_1618.2 ?_) ((aux_iff_lem_2055 γ).2 (aux_iff_lem_1618.2 ?_))
  · rw [matrix_eq_lem_297 γ hg hz hR]; exact aux_lem_91 _ (D.aux_le_lem_2179 le_rfl)
  · rw [matrix_eq_lem_297 (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact aux_lem_91 _ (D'.aux_le_lem_2179 le_rfl)

theorem aux_le_lem_9222 {f : M.toAuxStruct26.subalgebraDef_25} {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.aux_sym_10797 e e').linearMapDef_4 f ≤ D'.aux_sym_10797 e e' := by
  have h : D.aux_sym_7152 e ≤ auxDef_11467 f (D'.aux_sym_7152 e) :=
    aux_iff_lem_1618.2 ((aux_lem_23800 f _ _).1 ((aux_le_lem_6333 hg hR hz e).trans (D'.aux_le_lem_2179 le_rfl)))
  exact (aux_lem_23800 f _ _).2 (AuxNs4727.aux_iff_lem_16.1 h e')

theorem aux_le_lem_6127 {f : M.toAuxStruct26.subalgebraDef_25} {D D' : AuxStruct29 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.aux_sym_228.step a).b e).linearMapDef_4 f ≤ (D'.aux_sym_228.step a).b e := by
  obtain ⟨R, h, h'⟩ := aux_exists_lem_315 D D'
  rw [← aux_eq_lem_13198 D R h, ← aux_eq_lem_13198 D' R h']
  exact aux_le_lem_9222 (D := auxDef_9698 D R h) (D' := auxDef_9698 D' R h') hg rfl hz _ e

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
