import Proofs.Derivation.DerivationMatrixDet33
import Proofs.Valuation.ValuationRingHomAlgHomEq

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem aux_eq_lem_13599 (f h : F) : aux_sym_31 X f h = f * X.D h := rfl

theorem of_derivation_lem_272 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : AuxNs1031 d a) (f : F) :
    AuxNs1031 d (a + aux_sym_31 X f) := fun c => by simp [ha c]

theorem aux_lem_128 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : AuxNs1031 d a) (u : k) :
    AuxNs1031 (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem finsupp_sum_eq_of_finset_lem {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [AuxNs699 k F]

theorem aux_iff_lem_444 (cl : AuxNs2638) {n : ℤ} {E : AuxNs84 k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-E P - n * X.K P) q := by
  rw [Frame.R, cl.aux_sym_3971]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem aux_lem_20476 (cl : AuxNs2638) {P : aux_sym_9762 k F} {n : ℤ} {f : F} (c : k) (h : P.aux_decl_218 n f) : P.aux_decl_218 n (c • f) := by
  simpa [Algebra.smul_def] using P.aux_sym_1014 cl.aux_sym_7194 (P.aux_sym_1816 cl.fld_124 c) h

theorem AuxNs1001.add (cl : AuxNs2638) {a a' : Derivation ℤ F F} {D : Finset (aux_sym_9762 k F)} {z : aux_sym_9762 k F → F} {N : ℕ}
    (h : AuxNs1001 a D z N) (h' : AuxNs1001 a' D z N) : AuxNs1001 (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.aux_sym_3120 k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.aux_sym_3120 k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem AuxNs1001.smul (cl : AuxNs2638) {a : Derivation ℤ F F} {D : Finset (aux_sym_9762 k F)} {z : aux_sym_9762 k F → F} {N : ℕ}
    (h : AuxNs1001 a D z N) (u : k) : AuxNs1001 (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using aux_lem_20476 cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using aux_lem_20476 cl u (h.2 P hP)⟩

theorem aux_iff_lem_778 (co : algHomDef_52) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ) (w : F) :
    P.aux_decl_218 (i + X.K P) w ↔ P.aux_decl_218 i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem finsupp_sum_iff_of_finset_lem (cl : AuxNs2638) (co : algHomDef_52) {D : Finset (aux_sym_9762 k F)} {z : aux_sym_9762 k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.aux_sym_61 (z P) = 1) (w : F) :
    AuxNs1001 (aux_sym_31 X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [aux_iff_lem_444 cl]
  simp only [finsupp_sum_eq_of_finset_lem, AuxNs1001, aux_eq_lem_13599]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (aux_iff_lem_778 co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (aux_iff_lem_778 co (P.aux_eq_lem_12895 cl.fld_1474) _ w).2 (h.2 P hP)
  · exact (aux_iff_lem_778 co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (aux_iff_lem_778 co (P.aux_eq_lem_12895 cl.fld_1474) _ w).1 (by simpa [hP] using h P)

end aux_sym_5167.AuxNs6291.AuxNs253
