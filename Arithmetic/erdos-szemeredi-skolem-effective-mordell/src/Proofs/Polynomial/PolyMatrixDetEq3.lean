module

public import Proofs.Polynomial.PolyMatrixDet3
public import Proofs.LinearMap.LinearMapTendstoEventuallyIff
import Proofs.Polynomial.PolyMatrixEnnrealEq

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

theorem aux_eq_lem_9362 {D : AuxStruct29 M k} {D' : AuxStruct29 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux_sym_366 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (h_step_12408 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.aux_decl_973 n = D.aux_decl_973 n := by
  have node : ∀ v, aux_decl_349 (D'.g (e v)) (aux_sym_5829 D' (e v)) n = aux_decl_349 (D.g v) (aux_sym_5829 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : aux_sym_5829 D' (e v) = aux_sym_5829 D v := funext fun j => by
      rw [aux_sym_5829, aux_sym_5829, hz, aux_sym_6440.aux_sym_3903, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, eq_of_det_lem_22 (D.det v) (D'.det _) hc (aux_mono_lem_108 D v)]
  have free : ∀ w ∉ Set.range e, aux_decl_349 (D'.g w) (aux_sym_5829 D' w) n = ⊤ := fun w hw =>
    eq_of_det_lem_32 (D'.det w) (fun j => by rw [aux_sym_5829, h0 w hw, h_step_12408 w hw]; exact aux_sym_6440.aux_eq_lem_12571 (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem matrix_eq_lem_297 {D D' : AuxStruct29 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.aux_decl_973 n = (D.aux_decl_973 n).map (matrixDef_277 (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [AuxNs1519.matrix_eq_lem_290, AuxStruct29.aux_decl_973, AuxStruct29.aux_decl_973, aux_sym_3844.i_inf_eq_lem]
  refine iInf_congr fun v => ?_
  rw [← AuxNs1519.matrix_eq_lem_290, Sub.aux_eq_lem_195, hg, hz, hR, eq_of_matrix_lem_552]

theorem aux_eq_lem_14679 {φ : M.toAuxStruct26.Hom N.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {D : AuxStruct29 M k} {D' : AuxStruct29 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.aux_sym_10797 e e' = φ.app _ (D.aux_sym_10797 e e') := by
  have aux_sym_9676 : ∀ n, D'.aux_decl_973 n = φ.app _ (D.aux_decl_973 n) := fun n => by
    rw [AuxStruct29.aux_decl_973, AuxStruct29.aux_decl_973, hφ.i_inf_eq_lem_2]
    refine iInf_congr fun v => ?_
    rw [φ.aux_sym_2216, hg, hR, aux_sym_3244, aux_sym_3244, hφ.i_inf_eq_lem_2]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.matrix_fld_24 _ _).symm)
  have h_step_5875 : ∀ n n', D'.aux_decl_813 n n' = φ.app _ (D.aux_decl_813 n n') := fun n n' => by
    rw [AuxStruct29.aux_decl_813, AuxStruct29.aux_decl_813, hφ.i_sup_eq_lem_71]
    exact iSup_congr fun i => by rw [φ.aux_sym_2216, aux_sym_9676]
  have range : D'.aux_sym_5734 = D.aux_sym_5734 := by rw [AuxStruct29.aux_sym_5734, hR, AuxStruct29.aux_sym_5734]
  have aux_sym_6066 : D'.aux_sym_6066 = D.aux_sym_6066 := by rw [AuxStruct29.aux_sym_6066, hg, hR, AuxStruct29.aux_sym_6066]
  rw [AuxStruct29.aux_sym_10797, AuxStruct29.aux_sym_10797, φ.matrix_fld_24, ← h_step_5875, range, aux_sym_6066]

theorem aux_le_lem_6333 {f : M.toAuxStruct26.subalgebraDef_25} {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D'.z v).step a) (n : ℕ) : (D.aux_decl_973 n).linearMapDef_4 f ≤ D'.aux_decl_973 n := by
  refine aux_iff_lem_1027.2 fun x hx => aux_iff_lem_427.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := aux_iff_lem_427.1 hx v
  refine ⟨fun j => f.1 (y j), (aux_iff_lem_857 _ _).2 fun j => ?_, by rw [hg, eq_of_matrix_lem_516]⟩
  rw [aux_sym_5829, hR]
  exact hz v _ ⟨_, (aux_iff_lem_857 _ _).1 hy j, rfl⟩

def auxDef_11467 (f : M.toAuxStruct26.subalgebraDef_25) (𝔟 : AuxNs4727 M) : AuxNs4727 M :=
  ⟨fun e => (𝔟.b e).linearMapComapDef_2 f, fun α β e h => Sub.ext fun x => by
    rw [iff_of_matrix_lem, aux_iff_lem_262, aux_iff_lem_262, ← 𝔟.sat α β e h, iff_of_matrix_lem, eq_of_matrix_lem_516]⟩

theorem aux_le_lem_9779 {f : M.toAuxStruct26.subalgebraDef_25} {𝔟 h_step_20252 : AuxNs4727 M} (h : ∀ e, (𝔟.b e).linearMapDef_4 f ≤ h_step_20252.b e) (p : K × K) :
    (𝔟.aux_sym_347 p).linearMapDef_4 f ≤ h_step_20252.aux_sym_347 p := by
  rw [AuxNs4727.aux_sym_347, aux_sym_3844.i_sup_eq_lem_75]
  exact iSup_mono fun e => (eq_of_matrix_lem_313 f _ _).trans_le (Sub.aux_lem_91 _ (h e))

theorem aux_iff_lem_2055 (γ : GL (Fin 2) K) {𝔟 h_step_20252 : AuxNs4727 M} : 𝔟.aux_sym_1354 γ ≤ h_step_20252 ↔ 𝔟 ≤ h_step_20252.aux_sym_1354 γ⁻¹ :=
  forall_congr' fun e => iff_of_matrix_lem_7.trans (by
    change _ ↔ _ ≤ (h_step_20252.b e).map _
    rw [AuxNs1519.matrix_eq_lem_290, inv_inv])

variable [Infinite K]

theorem aux_eq_lem_6375 {D : AuxStruct29 M k} {D' : AuxStruct29 M k'} {q : ℤ} (hG : ∀ n, D'.aux_decl_973 n = D.aux_decl_973 n)
    (hR : (D'.aux_sym_5734 : ℤ) = D.aux_sym_5734 + q) (a : ℝ) : D'.aux_sym_228.step (a + q) = D.aux_sym_228.step a := by
  have idx : D'.aux_sym_204 (a + q) = D.aux_sym_204 a := by
    rw [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_204, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.aux_sym_7152 (D'.aux_sym_204 (a + q)) = D.aux_sym_7152 (D.aux_sym_204 a)
  rw [idx, aux_eq_lem_3175 (hG _)]

theorem aux_eq_lem_6663 {D D' : AuxStruct29 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.aux_sym_7152 e = (D.aux_sym_7152 e).aux_sym_1354 γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [aux_iff_lem_2055, aux_iff_lem_1618, aux_iff_lem_1618, matrix_eq_lem_297 γ hg hz hR, iff_of_matrix_lem_7]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [AuxNs1519.matrix_eq_lem_290, inv_inv]

theorem aux_le_lem_9222 {f : M.toAuxStruct26.subalgebraDef_25} {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.aux_sym_10797 e e').linearMapDef_4 f ≤ D'.aux_sym_10797 e e' :=
  (aux_lem_23800 f).l_le (D.aux_le_lem_1546 (𝔟 := auxDef_11467 f (D'.aux_sym_7152 e))
    ((aux_lem_23800 f).le_u ((aux_le_lem_6333 hg hR hz e).trans (D'.aux_le_lem_2179 le_rfl))) e')

theorem aux_le_lem_6127 {f : M.toAuxStruct26.subalgebraDef_25} {D D' : AuxStruct29 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).linearMapDef_4 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.aux_sym_228.step a).b e).linearMapDef_4 f ≤ (D'.aux_sym_228.step a).b e := by
  obtain ⟨R, h, h'⟩ := aux_exists_lem_315 D D'
  rw [← aux_eq_lem_13198 D R h, ← aux_eq_lem_13198 D' R h']
  exact aux_le_lem_9222 (D := auxDef_9698 D R h) (D' := auxDef_9698 D' R h') hg rfl hz _ e

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
