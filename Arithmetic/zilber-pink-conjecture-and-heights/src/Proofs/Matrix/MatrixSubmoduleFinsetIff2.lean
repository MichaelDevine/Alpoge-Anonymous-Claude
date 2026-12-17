module

public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.MatrixSubmoduleNs6
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : AuxStruct26.{u} R}

theorem aux_iff_lem_1798 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : aux_sym_47 M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    eq_of_matrix_lem_220 Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr aux_sym_46 (iff_of_matrix_lem.trans (h ▸ aux_sym_46))

theorem aux_eq_lem_16494 (S : M.Sub ι) (T : M.Sub κ) :
    T.aux_decl_828 S = (S.aux_decl_828 T).aux_sym_254 (aux_sym_10991 R (Equiv.prodComm ι κ)) :=
  aux_eq_lem_16641 fun x => by rw [aux_iff_lem_777, aux_iff_lem_1798, aux_iff_lem_1798]; exact and_comm

theorem aux_eq_lem_4362 (T : M.Sub κ) : (⊥ : M.Sub ι).aux_decl_828 T = ⊥ :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_1798, aux_sym_334]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def matrixDef_290 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem eq_of_matrix_lem_225 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    aux_sym_47 M.W (matrixDef_290 κ t) x p = aux_sym_47 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [aux_sym_9294, aux_sym_9294, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [matrixDef_290, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem eq_of_matrix_lem_500 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixDef_290 κ t)).map (matrixDef_290 κ s) = X.map (matrixDef_290 κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      aux_sym_47 M.W (matrixDef_290 κ s * matrixDef_290 κ t) y = aux_sym_47 M.W (matrixDef_290 κ (s * t)) y := by
    funext p; simp only [aux_sym_10662, eq_of_matrix_lem_225]
  rw [aux_eq_lem_195]
  exact aux_eq_lem_16641 fun y => by simp only [aux_sym_206, h]

theorem le_of_matrix_lem_11 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.aux_decl_828 T).map (matrixDef_290 κ t) ≤ (S.map t).aux_decl_828 T := by
  rw [aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := aux_sym_206.1 hy
  rw [aux_iff_lem_1798] at hx ⊢
  refine ⟨fun k => aux_sym_206.2 ⟨_, hx.1 k, funext fun j => (eq_of_matrix_lem_225 t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => aux_sym_47 M.W (matrixDef_290 κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [eq_of_matrix_lem_225, aux_sym_9294]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem eq_of_matrix_lem_198 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.aux_decl_828 T ⊓ aux_sym_254 (matrixDef_290 κ t) ⊥ = (S ⊓ aux_sym_254 t ⊥).aux_decl_828 T :=
  aux_eq_lem_16641 fun x => by
    have h : aux_sym_47 M.W (matrixDef_290 κ t) x = 0 ↔ ∀ k, aux_sym_47 M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, eq_of_matrix_lem_225, Pi.zero_apply]
      exact forall_comm
    simp only [aux_iff_lem_49, aux_iff_lem_1798, iff_of_matrix_lem, aux_sym_334, h, forall_and]
    tauto

theorem matrix_lem_42 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ aux_sym_254 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ aux_sym_254 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← eq_of_matrix_lem_378, aux_eq_lem_255, Matrix.fromCols_mul_fromRows, aux_eq_lem_195, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine aux_eq_lem_16641 fun y => ?_
  simp only [aux_sym_206]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [aux_sym_7577, aux_sym_7577, aux_sym_334.1 (iff_of_matrix_lem.1 (aux_iff_lem_49.1 hx).2), aux_sym_2933]

theorem matrix_eq_lem_151 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ aux_sym_254 k ⊥ ⊓ aux_sym_254 p ⊥ = n ⊓ aux_sym_254 (Matrix.fromRows k p) ⊥ :=
  aux_eq_lem_16641 fun x => by
    simp [aux_sym_7577, funext_iff, Sum.forall, and_assoc]

theorem matrix_eq_lem_150 [DecidableEq ι'] :
    aux_sym_254 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  aux_eq_lem_16641 fun x => by
    simp [aux_sym_7577, funext_iff, Sum.forall]

end Elements

section h_step_37960
variable {M : aux_sym_3844.{u} R}

theorem aux_eq_lem_13407 (S : M.Sub ι) (T : M.Sub κ) :
    aux_sym_6360 (M := M) (T.aux_decl_828 S) = aux_sym_6360 (M := M) (S.aux_decl_828 T) := by
  rw [aux_eq_lem_16494]; exact aux_eq_lem_7229 _ _

def auxDef_235 (T : M.Sub κ) (S : M.Sub ι) : Prop := aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_6360 S * aux_sym_6360 T

theorem of_matrix_lem_42 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    aux_sym_6360 (M := M) (S.aux_decl_828 T) =
      aux_sym_6360 (M := M) ((S.aux_decl_828 T).map (matrixDef_290 κ t)) + aux_sym_6360 (M := M) ((S ⊓ aux_sym_254 t ⊥).aux_decl_828 T) := by
  rw [← eq_of_matrix_lem_198]; exact eq_of_matrix_lem_354 _ _

variable {T : M.Sub κ}

theorem eq_of_matrix_lem_19 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : auxDef_235 T S)
    (hK : auxDef_235 T (S ⊓ aux_sym_254 t ⊥)) :
    aux_sym_6360 (M := M) ((S.aux_decl_828 T).map (matrixDef_290 κ t)) = aux_sym_6360 (M := M) (S.map t) * aux_sym_6360 T := by
  have h := congrArg (· * aux_sym_6360 T) (eq_of_matrix_lem_354 (M := M) t S)
  simp only [MatrixSubmoduleNs6.auxDef_235] at hS hK h
  linarith [of_matrix_lem_42 t S T]

theorem le_of_matrix_lem_92 (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : auxDef_235 T n)
    (hK : auxDef_235 T (n ⊓ aux_sym_254 (π * q) ⊥)) (hq : auxDef_235 T (n.map q)) :
    aux_sym_6360 (M := M) ((n.map q ⊓ aux_sym_254 π ⊥).aux_decl_828 T) ≤ aux_sym_6360 (M := M) (n.map q ⊓ aux_sym_254 π ⊥) * aux_sym_6360 T := by
  have h1 := eq_of_matrix_lem_19 (π * q) hn hK
  rw [← eq_of_matrix_lem_500] at h1
  have h2 := aux_sym_4351.monotone (aux_lem_91 (matrixDef_290 κ π) (le_of_matrix_lem_11 q n T))
  have h3 := congrArg (· * aux_sym_6360 T) (eq_of_matrix_lem_354 (M := M) π (n.map q))
  simp only [MatrixSubmoduleNs6.auxDef_235, aux_eq_lem_195] at hq h3
  linarith [of_matrix_lem_42 π (n.map q) T]

theorem of_matrix_lem_271 {n : M.Sub ι}
    (aux_sym_3863 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), auxDef_235 T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), auxDef_235 T (n ⊓ aux_sym_254 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : auxDef_235 T ((n ⊓ aux_sym_254 k ⊥).map p) := by
  classical
  set X := (n ⊓ aux_sym_254 k ⊥).map p
  have hn : auxDef_235 T n := by simpa [Sub.aux_lem_78] using aux_sym_3863 (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← matrix_eq_lem_151] at hK
  have ge := aux_sym_4351.monotone (le_of_matrix_lem_11 p (n ⊓ aux_sym_254 k ⊥) T)
  rw [eq_of_matrix_lem_19 p (kernels k) hK] at ge
  have le := le_of_matrix_lem_92 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (aux_sym_3863 _)
  rw [matrix_lem_42, eq_of_matrix_lem_640 matrix_eq_lem_150] at le
  have e := of_matrix_lem_42 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [matrix_eq_lem_150, inf_bot_eq, aux_eq_lem_4362, aux_eq_zero_lem_1398, add_zero] at e
  have m := aux_sym_4351.monotone
    (le_of_matrix_lem_11 (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end h_step_37960

end aux_sym_4249.AuxNs65.MatrixSubmoduleNs6
