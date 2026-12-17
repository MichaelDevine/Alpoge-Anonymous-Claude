module

public import Proofs.Measure.MeasurePolyMatrixMono
public import Proofs.Polynomial.PolyMatrixDet15
import Proofs.Matrix.MatrixEnnrealNnrealEq2

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs6545
open AuxStruct26 AuxStruct26.Sub
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k k' : ℕ}

def aux_sym_5829 (D : AuxStruct29 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem aux_mono_lem_108 (D : AuxStruct29 M k) (v : Fin k) : Monotone (aux_sym_5829 D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem aux_iff_lem_427 {D : AuxStruct29 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.aux_decl_973 e).1 ↔ ∀ v, x ∈ (aux_decl_349 (D.g v) (aux_sym_5829 D v) e).1 := aux_sym_3844.i_inf_iff_lem_3

def auxDef_9698 (D : AuxStruct29 M k) (R : Fin k → ℕ) (h : ∀ v, AuxNs2652 (D.z v) (R v)) : AuxStruct29 M k := { D with R := R, int := h }

theorem aux_eq_lem_2519 {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem aux_exists_lem_315 {N : aux_sym_3844.{0} K} (D : AuxStruct29 M k) (D' : AuxStruct29 N k) :
    ∃ R : Fin k → ℕ, (∀ v, AuxNs2652 (D.z v) (R v)) ∧ ∀ v, AuxNs2652 (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem aux_eq_lem_5104 {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (aux_sym_6589 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.aux_decl_973 (e + 1) = (D.aux_decl_973 e).map (auxDef_4167 (D.g v 0 0) (D.g v 0 1) e) := by
  have node : aux_decl_349 (D'.g v) (aux_sym_5829 D' v) (e + 1) =
      (aux_decl_349 (D.g v) (aux_sym_5829 D v) e).map (auxDef_4167 (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine aux_eq_lem_3275 ?_ (fun j => ?_) e
    · simpa [aux_sym_5829, hz, aux_sym_6589] using (D.int v).2.2
    · simp [aux_sym_5829, hz, aux_sym_6589]
  have other : ∀ w ≠ v, (aux_decl_349 (D'.g w) (aux_sym_5829 D' w) (e + 1)).aux_sym_254 (auxDef_4167 (D.g v 0 0) (D.g v 0 1) e) =
      aux_decl_349 (D.g w) (aux_sym_5829 D w) e := fun w h => by
    have : aux_sym_5829 D' w = aux_sym_5829 D w := funext fun j => by rw [aux_sym_5829, aux_sym_5829, hz, hw w h]
    rw [hg, this, eq_of_det_lem_27 (D.det w) (D.aux_sym_6434 h) (aux_mono_lem_108 D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (aux_iff_lem_427.1 hx v)
    refine ⟨y, aux_iff_lem_427.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (aux_iff_lem_427.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine aux_iff_lem_427.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, aux_iff_lem_427.1 hy w, rfl⟩, (other w h).ge (aux_iff_lem_427.1 hy w)]

variable [Infinite K]

theorem aux_iff_lem_1618 {D : AuxStruct29 M k} {e : ℕ} {𝔟 : AuxNs4727 M} : D.aux_sym_7152 e ≤ 𝔟 ↔ D.aux_decl_973 e ≤ 𝔟.b e :=
  ⟨fun h => (D.aux_le_lem_2179 le_rfl).trans (h e), D.aux_le_lem_1546⟩

theorem aux_eq_lem_3175 {D : AuxStruct29 M k} {D' : AuxStruct29 M k'} {e : ℕ} (h : D'.aux_decl_973 e = D.aux_decl_973 e) : D'.aux_sym_7152 e = D.aux_sym_7152 e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [aux_iff_lem_1618, aux_iff_lem_1618, h]

private theorem aux_eq_lem_4019 {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (aux_sym_6589 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.aux_sym_5734 = D.aux_sym_5734 + 1) (a : ℝ) :
    D'.aux_sym_228.step a = D.aux_sym_228.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.aux_sym_7152 (D'.aux_sym_204 a) = D.aux_sym_7152 (D.aux_sym_204 a)
  obtain h | ⟨h, h'⟩ : D'.aux_sym_204 a = D.aux_sym_204 a + 1 ∨ D'.aux_sym_204 a = 0 ∧ D.aux_sym_204 a = 0 := by
    simp only [AuxStruct29.aux_sym_204, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, aux_iff_lem_1618, aux_iff_lem_1618, aux_eq_lem_5104 hg hz aux_sym_6589 hw, iff_of_matrix_lem_7, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact aux_eq_lem_3175 (Sub.aux_eq_lem_13290 _ _)

private theorem aux_lem_21242 {D' : AuxStruct29 M k} (a : ℝ) (n : ℕ) : ∀ D : AuxStruct29 M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.aux_sym_5734 = D.aux_sym_5734 + n → D'.aux_sym_228.step a = D.aux_sym_228.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [aux_eq_lem_2519 hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := auxDef_9698 D _ fun w => (D.int w).mono (up w)
    have sum : D₁.aux_sym_5734 = D.aux_sym_5734 + 1 := by simp [D₁, auxDef_9698, AuxStruct29.aux_sym_5734, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (aux_eq_lem_4019 (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, auxDef_9698]) (fun w h => by simp [D₁, auxDef_9698, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, auxDef_9698] using aux_sym_6589
    · simpa [D₁, auxDef_9698, h] using le w

theorem aux_eq_lem_13198 (D : AuxStruct29 M k) (R : Fin k → ℕ) (h : ∀ v, AuxNs2652 (D.z v) (R v)) (a : ℝ) :
    (auxDef_9698 D R h).aux_sym_228.step a = D.aux_sym_228.step a := by
  have up : ∀ {D D' : AuxStruct29 M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.aux_sym_228.step a = D.aux_sym_228.step a :=
    fun hg hz le => aux_lem_21242 a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, AuxNs2652 (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := auxDef_9698 D _ int) (D := auxDef_9698 D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem aux_eq_lem_10511 (D : AuxStruct29 M k) (R : Fin k → ℕ) (h : ∀ v, AuxNs2652 (D.z v) (R v)) (p : K × K) :
    (auxDef_9698 D R h).aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p :=
  aux_sym_6440.ext (funext fun a => congrArg (AuxNs4727.aux_sym_347 · p) (aux_eq_lem_13198 D R h a))

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
