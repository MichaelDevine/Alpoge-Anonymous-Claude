import Proofs.Matrix.MatrixFinrankPrime
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank11

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5415.AuxNs3427
open aux_sym_6671 Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_6671.aux_sym_2639.R
variable {F : ℕ → ℕ} (g : AuxStruct114 F) (lin : aux_sym_5021.aux_sym_556 F)
include g lin

theorem aux_decl_349 {σ : Type} [Fintype σ] {n R : ℕ} (b : aux_sym_6058 R) (c : Fintype.card σ ≤ R) (l : n ≤ R) {M : Matrix σ (Fin n) ℚ} (a : aux_sym_5021.aux_sym_10453 R M)
    {W : aux_sym_5898 n} (w : aux_sym_5021.aux_sym_5784 R W) (i : ∀ x ∈ W, M *ᵥ x = 0 → x = 0) :
    ∃ B : Matrix (Fin n) σ ℚ, aux_sym_5021.aux_sym_10453 (F (F R)) B ∧ ∀ x ∈ W, B *ᵥ M *ᵥ x = x := by
  classical
  obtain ⟨f, hf⟩ := (M.mulVecLin.comp W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x u => Subtype.ext (i x x.2 u))
  have k : ∀ (y : σ → ℚ) (x : aux_sym_3583 n ℚ) (r : ℚ), ((fun p => ((M *ᵥ x) p : ℂ)) ⬝ᵥ fun p => (y p : ℂ)) = r ↔ y ⬝ᵥ M *ᵥ x = r := fun y x r => by
    rw [dotProduct_comm y]
    simp only [dotProduct]
    norm_cast
  choose y e s using fun j => (lin (F R) σ {x // x ∈ W ∧ aux_sym_5021.aux_sym_8288 R x} (of fun x p => ((M *ᵥ x.1) p : ℂ)) (fun x => (x.1 j : ℂ)) ⊥ (aux_sym_5021.aux_sym_8675 g b)
    (c.trans (aux_sym_5021.aux_sym_4613 g R)) (fun x p => aux_sym_5021.aux_sym_2284 (Rat.castHom ℂ) (aux_sym_5021.of_matrix_card_lem_8 g b ((Fintype.card_fin n).trans_le l) a x.2.2 p))
    fun x => aux_sym_5021.aux_sym_2284 (Rat.castHom ℂ) (x.2.2.mono (aux_sym_5021.aux_sym_4613 g R) j)).2 (LinearMap.toMatrix' (W.subtype.comp f) j) (funext fun x =>
      (k _ _ _).2 (congrFun ((LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hf ⟨x.1, x.2.1⟩))) j))
  exact ⟨of y, s, fun x m => LinearMap.eqOn_span (f := (of y).mulVecLin.comp M.mulVecLin) (g := .id)
    (fun x u => funext fun j => (k _ _ _).1 (congrFun (e j) ⟨x, u⟩)) (w m)⟩

theorem aux_sym_240 (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (aux_sym_5655 : aux_sym_6671.F.AuxNs5713) (sp : auxDef_11408) (on : aux_sym_2281.auxDef_3747) (dec : aux_sym_5021.matrixSumDef_7 F) (aux_sym_4837 : aux_sym_5021.matrixLinearMapDef_6 F) (aux_sym_9323 : aux_sym_5021.aux_sym_8373 F) :
    auxDef_9501 (aux_sym_8270 F) := fun D R s => by
  classical
  obtain ⟨m, aux_sym_6281, H, π, _, d1, -, d2⟩ := dec D R s
  let p := fun j => ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 (H j).L (H j).y₀ g m)
  choose E ι _ _ e1 e2 aux_sym_7858 aux_sym_755 using fun j : {j // ¬ p j} => aux_sym_4837 (H j) _ (d1 j).1 (d1 j).2.1 j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  have hm := fun j => (d1 j).2.2.2.2.1
  have c : Fintype.card {j // ¬ p j} ≤ R := (Fintype.card_subtype_le _).trans ((Fintype.card_fin m).trans_le (aux_sym_6281.trans s.2.1.1))
  have a : ∀ j, aux_sym_5021.aux_sym_10453 (F^[3] R) (ι j * π j) := fun j => aux_sym_5021.aux_lem_2140 g (aux_sym_5021.aux_sym_3013 g s.1 2) ((Fintype.card_fin _).trans_le
    ((d1 j).1.2.1.1.trans (aux_sym_5021.up g R 1 2))) (aux_sym_755 j) (aux_sym_5021.aux_sym_10453.mono (aux_sym_5021.up g R 1 2) (d1 j).2.2.1)
  obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := aux_decl_349 g lin (σ := Σ j, Fin (E j).n) (aux_sym_5021.aux_sym_3013 g s.1 3) (Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _
    (F^[2] R) fun j _ => (Fintype.card_fin _).trans_le ((e1 j).2.2.elim fun _ h => h.1.1.2.1.1)).trans ((AuxNs924.aux_sym_351 (c.trans (aux_sym_5021.up g R 0 2))
      le_rfl).trans (aux_sym_5021.aux_le_lem_6280 g (aux_sym_5021.aux_sym_3013 g s.1 2) (k := 1))))) (s.2.1.1.trans (aux_sym_5021.up g R 0 3)) (M := of fun q => (ι q.1 * π q.1) q.2) (fun q => a q.1 q.2)
    (W := V ⊓ ⨅ j : {j // p j}, LinearMap.ker (π j).mulVecLin) (aux_sym_5021.aux_sym_5784.mono (aux_sym_5021.up g R 1 3) ((aux_sym_9323 D R _ ⊥ ⟨s.1, s.2.1⟩).2.1 fun x y u => ⟨by
      obtain ⟨v, h, w, k, rfl⟩ := Submodule.mem_sup.1 (v1.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [aux_sym_5935, add_mulVec, aux_eq_lem_10312 w, aux_iff_lem_1823.1 k y u.1, neg_zero, add_zero]
      exact (v3 _ (mem_connectedComponentIn D.mem)).1.1.2.1 v h y u.1, (Submodule.mem_iInf _).2 fun j => show π j *ᵥ _ = 0 by
        rw [mulVec_mulVec, (hm j).1, ← mulVec_mulVec, show π j *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 j, mulVec_zero]⟩))
    fun a h u => v1.disjoint.le_bot ⟨h.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 h.2 ⟨j, c⟩) fun c =>
      (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
        ((finrank_fin_fun ℚ).trans (aux_sym_7858 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a (ι ⟨j, c⟩) (π j)).trans
          (funext fun i => congrFun u ⟨⟨j, c⟩, i⟩)))⟩
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => of fun i l => B i ⟨j, l⟩, c.trans (aux_sym_5021.up g R 0 99), fun j =>
    ⟨aux_lem_4254 (hm j) ⟨(aux_sym_7858 j).2.2.1, (aux_sym_7858 j).2.2.2.1⟩, (e2 j).mono (aux_sym_5021.up g R 2 99), (a j).mono (aux_sym_5021.up g R 3 99), fun i l => aux_sym_8407.mono (aux_sym_5021.up g R 5 99) i ⟨j, l⟩, _,
      (e1 j).mono (aux_sym_5021.up g R 2 99), fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex aux_sym_6281 a u => Eq.trans (funext fun i =>
        (Finset.sum_apply _ _ _).trans (Fintype.sum_sigma fun q : Σ j, Fin (E j).n => B i q * ((ι q.1 * π q.1) *ᵥ a) q.2).symm)
      (aux_sym_6691 a ⟨(v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j => (aux_sym_8619 aux_sym_10256 aux_sym_5791 aux_sym_5655 sp (hm j) aux_sym_6281).resolve_left (fun i => ?_) a u⟩)⟩
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := aux_lem_6514 (U := U) (hm j) ex.1.1.1
  exact (aux_iff_lem_1000.1 ex).2.2 U le_rfl aux_sym_6281.1.2 ex.1 (w.aux_decl_139 (U' := ⊤) i (fun _ _ => trivial) (aux_lem_32513 on c w.1))

end aux_sym_4729.AuxNs5415.AuxNs3427
