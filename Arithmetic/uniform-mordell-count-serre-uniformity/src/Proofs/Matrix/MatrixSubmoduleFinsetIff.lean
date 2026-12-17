module

public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.Matrix.MatrixEnnrealNnrealEq2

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
  refine and_congr aux_sym_46 (iff_of_matrix_lem.trans ?_)
  rw [eq_of_matrix_lem_220 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact aux_sym_46

theorem aux_eq_lem_16494 (S : M.Sub ι) (T : M.Sub κ) : T.aux_decl_828 S = (S.aux_decl_828 T).aux_sym_254 (aux_sym_10991 R (Equiv.prodComm ι κ)) :=
  aux_eq_lem_16641 fun _ => aux_iff_lem_1798.trans <| and_comm.trans <| Iff.symm <| aux_iff_lem_777.trans aux_iff_lem_1798

theorem aux_eq_lem_4362 (T : M.Sub κ) : (⊥ : M.Sub ι).aux_decl_828 T = ⊥ :=
  bot_unique fun _ hx => aux_sym_334.2 <| funext fun p => congrFun (aux_sym_334.1 ((aux_iff_lem_1798.1 hx).1 p.2)) p.1

open Classical in
def matrixDef_290 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem eq_of_matrix_lem_225 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    aux_sym_47 M.W (matrixDef_290 κ t) x p = aux_sym_47 M.W t (fun i => x (i, p.2)) p.1 := by
  rw [aux_sym_9294, aux_sym_9294, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [matrixDef_290, hk.symm]) (by simp)]
  simp [matrixDef_290]

theorem eq_of_matrix_lem_500 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixDef_290 κ t)).map (matrixDef_290 κ s) = X.map (matrixDef_290 κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      aux_sym_47 M.W (matrixDef_290 κ s) (aux_sym_47 M.W (matrixDef_290 κ t) x) = aux_sym_47 M.W (matrixDef_290 κ (s * t)) x := fun x => by
    funext p
    simp only [eq_of_matrix_lem_225, aux_sym_10662]
  refine aux_eq_lem_16641 fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem le_of_matrix_lem_11 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.aux_decl_828 T).map (matrixDef_290 κ t) ≤ (S.map t).aux_decl_828 T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := aux_iff_lem_1798.1 hx
  simp only [aux_iff_lem_1798, eq_of_matrix_lem_225]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => aux_sym_47 M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [aux_sym_9294]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem eq_of_matrix_lem_198 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.aux_decl_828 T ⊓ aux_sym_254 (matrixDef_290 κ t) ⊥ = (S ⊓ aux_sym_254 t ⊥).aux_decl_828 T :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_49, aux_iff_lem_1798, iff_of_matrix_lem, aux_sym_334, funext_iff, eq_of_matrix_lem_225, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem matrix_lem_42 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ aux_sym_254 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ aux_sym_254 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← eq_of_matrix_lem_378, aux_eq_lem_255, aux_eq_lem_195]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have aux_sym_1626 : ∀ x ∈ (n ⊓ aux_sym_254 k ⊥).1,
      aux_sym_47 M.W (Matrix.fromRows k p) x = aux_sym_47 M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [aux_sym_7577, aux_sym_7577, aux_sym_2933, aux_sym_334.1 (iff_of_matrix_lem.1 hx.2)]
  exact aux_eq_lem_16641 fun y => exists_congr fun x => and_congr_right fun hx => by rw [aux_sym_1626 x hx]

theorem matrix_eq_lem_151 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ aux_sym_254 k ⊥ ⊓ aux_sym_254 p ⊥ = n ⊓ aux_sym_254 (Matrix.fromRows k p) ⊥ :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_49, iff_of_matrix_lem, aux_sym_334, aux_sym_7577, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem matrix_eq_lem_150 [DecidableEq ι'] :
    aux_sym_254 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => aux_sym_334.2 <| funext fun i => by
    simpa [aux_sym_7577] using congrFun (aux_sym_334.1 (iff_of_matrix_lem.1 hx)) (.inr i)

end Elements

section h_step_37960
variable {M : aux_sym_3844.{u} R}

theorem aux_eq_lem_13407 (S : M.Sub ι) (T : M.Sub κ) : aux_sym_6360 (M := M) (T.aux_decl_828 S) = aux_sym_6360 (M := M) (S.aux_decl_828 T) := by
  rw [aux_eq_lem_16494, aux_eq_lem_7229]

def auxDef_235 (T : M.Sub κ) (S : M.Sub ι) : Prop := aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_6360 S * aux_sym_6360 T

theorem of_matrix_lem_42 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    aux_sym_6360 (M := M) (S.aux_decl_828 T) =
      aux_sym_6360 (M := M) ((S.aux_decl_828 T).map (matrixDef_290 κ t)) + aux_sym_6360 (M := M) ((S ⊓ aux_sym_254 t ⊥).aux_decl_828 T) := by
  rw [← eq_of_matrix_lem_198, ← eq_of_matrix_lem_354]

theorem le_of_matrix_lem_41 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    aux_sym_6360 (M := M) (S.aux_decl_828 T) ≤ aux_sym_6360 (M := M) ((S.map t).aux_decl_828 T) + aux_sym_6360 (M := M) ((S ⊓ aux_sym_254 t ⊥).aux_decl_828 T) := by
  rw [of_matrix_lem_42 t]
  exact add_le_add_left (aux_sym_4351.monotone (le_of_matrix_lem_11 t S T)) _

variable {T : M.Sub κ}

theorem eq_of_matrix_lem_19 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : auxDef_235 T S) (hK : auxDef_235 T (S ⊓ aux_sym_254 t ⊥)) :
    aux_sym_6360 (M := M) ((S.aux_decl_828 T).map (matrixDef_290 κ t)) = aux_sym_6360 (M := M) (S.map t) * aux_sym_6360 T := by
  have e := of_matrix_lem_42 t S T
  rw [hS, hK, eq_of_matrix_lem_354 t S] at e
  linarith

theorem le_of_matrix_lem_51 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : auxDef_235 T S) (hK : auxDef_235 T (S ⊓ aux_sym_254 t ⊥)) :
    aux_sym_6360 (M := M) (S.map t) * aux_sym_6360 T ≤ aux_sym_6360 (M := M) ((S.map t).aux_decl_828 T) :=
  (eq_of_matrix_lem_19 t hS hK).ge.trans (aux_sym_4351.monotone (le_of_matrix_lem_11 t S T))

theorem le_of_matrix_lem_92 (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : auxDef_235 T n)
    (hK : auxDef_235 T (n ⊓ aux_sym_254 (π * q) ⊥)) (hq : auxDef_235 T (n.map q)) :
    aux_sym_6360 (M := M) ((n.map q ⊓ aux_sym_254 π ⊥).aux_decl_828 T) ≤ aux_sym_6360 (M := M) (n.map q ⊓ aux_sym_254 π ⊥) * aux_sym_6360 T := by
  have image : aux_sym_6360 (M := M) (n.map (π * q)) * aux_sym_6360 T ≤ aux_sym_6360 (M := M) (((n.map q).aux_decl_828 T).map (matrixDef_290 κ π)) := by
    rw [← eq_of_matrix_lem_19 _ hn hK, ← eq_of_matrix_lem_500]
    exact aux_sym_4351.monotone (AuxStruct26.Sub.aux_lem_91 _ (le_of_matrix_lem_11 q n T))
  have e := of_matrix_lem_42 π (n.map q) T
  rw [hq, eq_of_matrix_lem_354 π (n.map q), AuxStruct26.Sub.aux_eq_lem_195] at e
  linarith

theorem of_matrix_lem_271 {n : M.Sub ι}
    (aux_sym_3863 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), auxDef_235 T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), auxDef_235 T (n ⊓ aux_sym_254 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : auxDef_235 T ((n ⊓ aux_sym_254 k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (le_of_matrix_lem_51 p (kernels k) (by rw [matrix_eq_lem_151]; exact kernels _))
  have hn : auxDef_235 T n := by simpa using aux_sym_3863 (1 : Matrix ι ι R)
  have upper := le_of_matrix_lem_92 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (aux_sym_3863 _)
  rw [matrix_lem_42, eq_of_matrix_lem_640 matrix_eq_lem_150] at upper
  have lower := le_of_matrix_lem_41 (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ aux_sym_254 k ⊥).map p) T
  rw [matrix_eq_lem_150, inf_bot_eq, aux_eq_lem_4362, aux_eq_zero_lem_1398, add_zero] at lower
  exact lower.trans upper

end h_step_37960

end aux_sym_4249.AuxNs65.MatrixSubmoduleNs6
