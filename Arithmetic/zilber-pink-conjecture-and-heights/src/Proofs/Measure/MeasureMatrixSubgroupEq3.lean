module
public import Proofs.Measure.MeasureMatrixAlgHom2
public import Proofs.Metric.ZmodDistLogLe16
public import Proofs.Measure.MeasureSubgroupZmodEq3
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

section AuxNs5259
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem finset_eq_lem_88 {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    aux_sym_10283 p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = aux_sym_5944 p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold aux_sym_5944
  rw [Int.cast_zero]

end AuxNs5259

variable {Y N' H' k : ℕ} {G : Subgroup auxDef_4947} [Fintype G]

theorem of_zmod_nnreal_lem_83 (w : AuxNs1686) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_47210 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (h_step_52168 : (matrixLogSqrtDef (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_step_47210 hk ht hθ hθ₁ x).aux_sym_8606 P) :
    (matrixLogSqrtDef (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_step_47210 hk ht hθ hθ₁ x).aux_sym_8408 P (w.A.res P)
        (w.aux_decl_413 P n ![om, om] Ê) =
      (w.core P).aux_decl_62 (((k : ℝ) * t).toNNReal⁻¹ •
        (finsetDef_241 (P : ℕ) (subgroupZmodPrimeDef (P : ℕ) Y H' G)
          (subgroupZmodNnrealDef_2 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (finsetDef_12 Y N') G) (auxDef_12044 Y H' hk x)).aux_sym_347
          ((0 : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ)))) := by
  set D := matrixLogSqrtDef (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_step_47210 hk ht hθ hθ₁ x with hD
  set x' := auxDef_12044 Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => AuxNs5259.aux_sym_118 Y H' (x' j).1 with hc
  have h_step_5611 : ∀ j, D.aux_sym_9587 j = !![1, -(c j); 0, 1] := fun j => rfl
  have aux_sym_10268 : ∀ j, D.aux_sym_118 P j = (((c j : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
    intro j
    simp [AuxNs966.aux_sym_118, h_step_5611]
  have h_step_22216 : ∀ j, subgroupZmodPrimeDef (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ))) := by
    intro j
    simp [subgroupZmodPrimeDef, aux_sym_138, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply h_step_52168.1
    exact (aux_sym_10268 a).trans ((congrArg _ hab).trans (aux_sym_10268 b).symm)
  have hu : w.aux_decl_413 P n ![om, om] Ê = (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n om (Ê 1)) := by
    simp only [AuxNs1686.aux_decl_413, AuxNs2796.finset_eq_lem_94, AuxNs1686.aux_decl_194, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have h_step_14683 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have h_step_6544 : ∀ j, (w.A.res P).F (D.fld_1515 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : auxDef_4947) • finsetDef_215 (w.A.res P) (finsetDef_12 Y N')) := by
    intro j
    show (w.A.res P).F (((aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')).aux_sym_226 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : auxDef_4947).1) = _
    obtain ⟨I, hI⟩ := of_finset_lem_193 (finsetDef_12 Y N')
    have hps : ((aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')).aux_sym_226 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).AuxNs392 := ⟨I, hI.aux_sym_226 h_step_14683⟩
    rw [← AuxStruct53.aux_eq_lem_11722 _ _ hps, AuxStruct53.scale _ _ _ hθ.ne' ⟨I, hI⟩, AuxStruct53.eq_of_nnreal_lem_290,
      AuxStruct53.aux_eq_lem_22]
    rfl
  have aux_sym_9320 : (fun j => t.toNNReal • ((w.aux_decl_413 P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.aux_sym_8746 j)) ⊞₂
      (w.A.res P).F (D.fld_1515 j))) = fun j => (w.core P).aux_decl_62
        (subgroupZmodNnrealDef_2 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (finsetDef_12 Y N') G (x' j)) := by
    funext j
    rw [h_step_6544 j, hu]
    simp only [subgroupZmodNnrealDef_2, zmodNnrealDef_28, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_1073, Core.aux_sym_5140, eq_of_finset_lem_386,
      Core.aux_eq_lem_12468 (w.core P) (aux_lem_5531 _ _ _)]
    rfl
  unfold AuxNs966.aux_sym_8408 finsetDef_241
  rw [aux_eq_lem_14502, Core.eq_of_nnreal_lem_250]
  congr 1
  refine (finset_eq_lem_88 (P : ℕ) (D.aux_sym_118 P) c aux_sym_10268 (fun j => t.toNNReal • ((w.aux_decl_413 P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.aux_sym_8746 j)) ⊞₂ (w.A.res P).F (D.fld_1515 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).aux_decl_62 (finset_eq_lem_88 (P : ℕ) (fun j => subgroupZmodPrimeDef (P : ℕ) Y H' G (x' j)) c h_step_22216
    fun j => subgroupZmodNnrealDef_2 (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (finsetDef_12 Y N') G (x' j))).symm
  rw [eq_of_zmod_lem_85 (w.core P) c hinj]
  exact congrArg (fun z => aux_sym_5944 (P : ℕ) c z 0) aux_sym_9320

end aux_sym_9833
