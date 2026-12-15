import Proofs.CoreArithmetic.CoreArithmeticNs3036CoreArithmeticNs30

noncomputable section

namespace Arithmetic2.SearchHeights

open V.SchemeSetting

namespace CoreArithmeticNs3036

theorem core_arithmetic_eq_lem_8752 (cl : MvpolyPolyStruct146) (dl : ComputableStruct8) (IsMatrixLinearExistsPred212 : ComputableComputableStruct) :
    SchemesCurvesNs14 fun (a : (ℕ × List ℕ) × List SearchProcedure) η => ArtinGaloisNs14 a.1.1 a.1.2 a.2 η := by
  have h_prime_mem_hyp_6 : Primrec fun p : ((ℕ × List ℕ) × List SearchProcedure) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List SearchProcedure) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd h_prime_mem_hyp_6) (Primrec.list_length.comp h_prime_mem_hyp_6)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List SearchProcedure) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := linear_recurrence_eq_lem_788 cl IsMatrixLinearExistsPred212 hQ (IsMatrixLinearExistsPred212.var Computable.snd) (linear_recurrence_eq_of_computable_lem_46 IsMatrixLinearExistsPred212 h_prime_mem_hyp_6)
  exact linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.below (IsMatrixLinearExistsPred212.or (linear_recurrence_eq_lem_1002 dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem core_arithmetic_eq_lem_22024 (cl : MvpolyPolyStruct146) (dl : ComputableStruct8) (IsMatrixLinearExistsPred212 : ComputableComputableStruct) :
    SchemesCurvesNs14 fun (a : CoreArithmeticNs30) η => a.2.CoreArithmeticModelNs a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : CoreArithmeticNs30 => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : SchemesCurvesNs14 fun (a : CoreArithmeticNs30) x => a.2.1.val (IsCoreArithmeticExistsPred22 a.1.2 x) ≠ 0 :=
    linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.not (IsMatrixLinearExistsPred212.eq (core_arithmetic_eq_lem_18348 IsMatrixLinearExistsPred212) (IsMatrixLinearExistsPred212.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : SchemesCurvesNs14 fun (a : CoreArithmeticNs30) x => a.2.artinGaloisDef_50 a.1.1 a.1.2 x 0 = 1 :=
    linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.eq (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (Primrec.id.pair (Primrec.const 0)))
      (IsMatrixLinearExistsPred212.int (Computable.const 1))) fun _ _ => by simp
  have matrix_linear_eq_lem_12938 : SchemesCurvesNs14 fun (a : CoreArithmeticNs30) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    linear_recurrence_eq_lem_1002 dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have combinatoricsGraphDef_634 : SchemesCurvesNs14 fun (a : CoreArithmeticNs30) x => ∀ j < a.2.2.1.length, a.2.artinGaloisDef_50 a.1.1 a.1.2 x j ≠ 0 ∧
      MatrixLinearNs602 (a.2.2.2.1.getD j []) (a.2.artinGaloisDef_50 a.1.1 a.1.2 x j) (IsCoreArithmeticExistsPred22 a.1.2 x) := by
    have r1 : SchemesCurvesNs14 fun (p : CoreArithmeticNs30 × ℕ) x => p.1.2.artinGaloisDef_50 p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.not (IsMatrixLinearExistsPred212.eq (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (IsMatrixLinearExistsPred212.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : CoreArithmeticNs30 × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : SchemesCurvesNs14 fun (p : CoreArithmeticNs30 × ℕ) x =>
        MatrixLinearNs602 (p.1.2.2.2.1.getD p.2 []) (p.1.2.artinGaloisDef_50 p.1.1.1 p.1.1.2 x p.2) (IsCoreArithmeticExistsPred22 p.1.1.2 x) :=
      linear_recurrence_eq_lem_788 cl IsMatrixLinearExistsPred212 hQ (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212)
        (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_10152 IsMatrixLinearExistsPred212) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (IsMatrixLinearExistsPred212.below (IsMatrixLinearExistsPred212.and r1 r2) hlen.to_comp).1
  have combinatoricsGraphDef_290 : SchemesCurvesNs14 fun (a : CoreArithmeticNs30) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.artinGaloisDef_50 a.1.1 a.1.2 x j := by
    have s : SchemesCurvesNs14 fun (q : (CoreArithmeticNs30 × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.artinGaloisDef_50 q.1.1.1.1 q.1.1.1.2 x q.2 :=
      IsMatrixLinearExistsPred212.eq (IsMatrixLinearExistsPred212.var (Primrec.snd.comp Primrec.fst).to_comp)
        (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : SchemesCurvesNs14 fun (p : CoreArithmeticNs30 × ℕ) x => x p.2 = 0 :=
      linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.eq (IsMatrixLinearExistsPred212.var Computable.snd) (IsMatrixLinearExistsPred212.int (Computable.const 0))) fun _ _ => by simp
    exact (IsMatrixLinearExistsPred212.below (IsMatrixLinearExistsPred212.or z (IsMatrixLinearExistsPred212.below s (hlen.comp Primrec.fst).to_comp).2) core_arithmetic_eq_lem_17856.to_comp).1
  have polynomial_rings_prop_lem_1164 : SchemesCurvesNs14 fun (a : CoreArithmeticNs30) x => ∀ l < a.1.2.length, MatrixLinearNs602 (a.2.2.2.2.2.2.1.getD l [])
      (IsCoreArithmeticExistsPred22 a.1.2 x l) (IsCoreArithmeticExistsPred22 (List.range a.1.2.length) fun i =>
        a.2.sum_eq_lem_32 a.1.1 a.1.2 x (i + 1) / a.2.sum_eq_lem_32 a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : CoreArithmeticNs30 × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : LinearRecurrenceNs8 fun (q : (CoreArithmeticNs30 × ℕ) × ℕ) x =>
        q.1.1.2.sum_eq_lem_32 q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.sum_eq_lem_32 q.1.1.1.1 q.1.1.1.2 x 0 :=
      IsMatrixLinearExistsPred212.div (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_24854 IsMatrixLinearExistsPred212) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_24854 IsMatrixLinearExistsPred212) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := IsMatrixLinearExistsPred212.pick (T := fun p : CoreArithmeticNs30 × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (core_arithmetic_eq_lem_22400.comp Primrec.fst))).to_comp hψ
    exact (IsMatrixLinearExistsPred212.below (linear_recurrence_eq_lem_788 cl IsMatrixLinearExistsPred212 hQ (core_arithmetic_eq_lem_10152 IsMatrixLinearExistsPred212) hpk)
      (Primrec.list_length.comp core_arithmetic_eq_lem_22400).to_comp).1
  have matrix_linear_eq_lem_5150 : Primrec fun ν : (CoreArithmeticNs30 × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (CoreArithmeticNs30 × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp matrix_linear_eq_lem_5150 (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : LinearRecurrenceNs8 fun (ν : (CoreArithmeticNs30 × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    core_arithmetic_eq_lem_2612 (polynomial_rings_eq_of_computable_lem_4 IsMatrixLinearExistsPred212 (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((CoreArithmeticNs30 × ℕ) × ℕ) × (SearchProcedure × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((CoreArithmeticNs30 × ℕ) × ℕ) × (SearchProcedure × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have zmodDef_48 := IsMatrixLinearExistsPred212.val (Primrec.fst.comp (Primrec.snd (α := (CoreArithmeticNs30 × ℕ) × ℕ) (β := SearchProcedure × List (List ℕ)))).to_comp
    (IsMatrixLinearExistsPred212.div (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (ha.pair Primrec.snd)) (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (ha.pair hb)))
  have hrange : Primrec fun w : ((CoreArithmeticNs30 × ℕ) × ℕ) × (SearchProcedure × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have mvpoly_poly_tot_deg_le_lem_206 := IsMatrixLinearExistsPred212.prod (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21338 cl IsMatrixLinearExistsPred212) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := IsMatrixLinearExistsPred212.sum (IsMatrixLinearExistsPred212.mul zmodDef_48 mvpoly_poly_tot_deg_le_lem_206) (Primrec.snd.comp he).to_comp
  have matrix_linear_prop_lem_1382 := (IsMatrixLinearExistsPred212.below (IsMatrixLinearExistsPred212.below (IsMatrixLinearExistsPred212.eq (IsMatrixLinearExistsPred212.mul hL (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_24854 IsMatrixLinearExistsPred212) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp core_arithmetic_eq_lem_22400)).to_comp).1
  exact linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.and c1 (IsMatrixLinearExistsPred212.and c2 (IsMatrixLinearExistsPred212.and matrix_linear_eq_lem_12938 (IsMatrixLinearExistsPred212.and combinatoricsGraphDef_634 (IsMatrixLinearExistsPred212.and combinatoricsGraphDef_290 (IsMatrixLinearExistsPred212.and polynomial_rings_prop_lem_1164 matrix_linear_prop_lem_1382))))))
    fun _ _ => Iff.rfl

end CoreArithmeticNs3036

theorem core_arithmetic_eq_lem_7602 : CoreArithmeticNs3036 := fun cl dl IsMatrixLinearExistsPred212 =>
  ⟨CoreArithmeticNs3036.core_arithmetic_eq_lem_22024 cl dl IsMatrixLinearExistsPred212, CoreArithmeticNs3036.core_arithmetic_eq_lem_8752 cl dl IsMatrixLinearExistsPred212⟩

end Arithmetic2.SearchHeights
