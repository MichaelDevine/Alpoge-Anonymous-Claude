import Proofs.LinearRecurrence.CoreArithmeticNs3036PolynomialRings1352

noncomputable section

namespace Arithmetic2.SearchHeights.CoreArithmeticNs3036

open V.SchemeSetting

abbrev CoreArithmeticNs30 : Type := (ℕ × List ℕ) × ArtinGaloisNs2698

theorem core_arithmetic_eq_lem_17856 : Primrec fun a : CoreArithmeticNs30 => a.1.1 := Primrec.fst.comp Primrec.fst

theorem core_arithmetic_eq_lem_22400 : Primrec fun a : CoreArithmeticNs30 => a.1.2 := Primrec.snd.comp Primrec.fst

theorem core_arithmetic_eq_lem_10152 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) : LinearRecurrenceNs8 fun (p : CoreArithmeticNs30 × ℕ) x => IsCoreArithmeticExistsPred22 p.1.1.2 x p.2 :=
  linear_recurrence_eq_of_computable_lem_46 IsMatrixLinearExistsPred212 core_arithmetic_eq_lem_22400

theorem core_arithmetic_eq_lem_18348 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) : LinearRecurrenceNs8 fun (a : CoreArithmeticNs30) x => a.2.1.val (IsCoreArithmeticExistsPred22 a.1.2 x) :=
  IsMatrixLinearExistsPred212.val (Primrec.fst.comp Primrec.snd).to_comp (core_arithmetic_eq_lem_10152 IsMatrixLinearExistsPred212)

theorem core_arithmetic_eq_lem_21014 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) : LinearRecurrenceNs8 fun (p : CoreArithmeticNs30 × ℕ) x => p.1.2.artinGaloisDef_50 p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : LinearRecurrenceNs8 fun (p : CoreArithmeticNs30 × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (IsCoreArithmeticExistsPred22 p.1.1.2 x) :=
    core_arithmetic_eq_lem_2612 (IsMatrixLinearExistsPred212.div (IsMatrixLinearExistsPred212.int (Computable.const 1)) (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_18348 IsMatrixLinearExistsPred212) Primrec.fst)) fun _ _ => by simp
  have h2 : LinearRecurrenceNs8 fun (p : (CoreArithmeticNs30 × ℕ) × ℕ) x => IsCoreArithmeticExistsPred22 (List.range p.1.1.1.1) x p.2 :=
    linear_recurrence_eq_of_computable_lem_46 IsMatrixLinearExistsPred212 (Primrec.list_range.comp (core_arithmetic_eq_lem_17856.comp Primrec.fst))
  have hc : Primrec fun p : CoreArithmeticNs30 × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact core_arithmetic_eq_lem_2612 (IsMatrixLinearExistsPred212.val hc.to_comp (IsMatrixLinearExistsPred212.cons h1 h2)) fun _ _ => rfl

theorem core_arithmetic_eq_lem_23570 (cl : MvpolyPolyStruct146) (IsMatrixLinearExistsPred212 : ComputableComputableStruct) : LinearRecurrenceNs8 fun (p : CoreArithmeticNs30 × ℕ × ℕ) x => p.1.2.MatrixLinearNs108 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have core_arithmetic_eq_lem_15176 : LinearRecurrenceNs8 fun (q : (CoreArithmeticNs30 × ℕ × ℕ) × ℕ) x =>
      computable_eq_lem_6 (q.1.1.2.artinGaloisDef_50 q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => IsCoreArithmeticExistsPred22 q.1.1.1.2 x i) q.2 :=
    IsMatrixLinearExistsPred212.cons (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_10152 IsMatrixLinearExistsPred212) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : CoreArithmeticNs30 × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact core_arithmetic_eq_lem_2612 (IsMatrixLinearExistsPred212.sub (IsMatrixLinearExistsPred212.int (Computable.const 0)) (IsMatrixLinearExistsPred212.div (IsMatrixLinearExistsPred212.val d1 core_arithmetic_eq_lem_15176) (IsMatrixLinearExistsPred212.val d0 core_arithmetic_eq_lem_15176)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem core_arithmetic_eq_lem_24854 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) : LinearRecurrenceNs8 fun (p : CoreArithmeticNs30 × ℕ) x => p.1.2.sum_eq_lem_32 p.1.1.1 p.1.1.2 x p.2 := by
  have hj : LinearRecurrenceNs8 fun (q : (CoreArithmeticNs30 × ℕ) × ℕ) x => q.1.1.2.artinGaloisDef_50 q.1.1.1.1 q.1.1.1.2 x q.2 :=
    linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : CoreArithmeticNs30 × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact core_arithmetic_eq_lem_2612 (IsMatrixLinearExistsPred212.div (IsMatrixLinearExistsPred212.val (Primrec.fst.comp hf).to_comp hj) (IsMatrixLinearExistsPred212.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem core_arithmetic_eq_lem_21338 (cl : MvpolyPolyStruct146) (IsMatrixLinearExistsPred212 : ComputableComputableStruct) : LinearRecurrenceNs8 fun (p : CoreArithmeticNs30 × ℕ × List ℕ) x => p.1.2.mvpolyPolyMvpolyDef p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (CoreArithmeticNs30 × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (CoreArithmeticNs30 × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (CoreArithmeticNs30 × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (CoreArithmeticNs30 × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have h_step_hyp_15034 := linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_23570 cl IsMatrixLinearExistsPred212) (ha.pair (hl.pair hI))
  have artin_galois_le_lem_508 := linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_23570 cl IsMatrixLinearExistsPred212) (ha.pair (hl.pair hb))
  have artinGaloisDef_324 := linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (ha.pair hI)
  have artinGaloisDef_92 := linear_recurrence_eq_lem_572 IsMatrixLinearExistsPred212 (core_arithmetic_eq_lem_21014 IsMatrixLinearExistsPred212) (ha.pair hb)
  have h_step_hyp_1538 := IsMatrixLinearExistsPred212.div (IsMatrixLinearExistsPred212.sub (IsMatrixLinearExistsPred212.mul h_step_hyp_15034 artinGaloisDef_92) (IsMatrixLinearExistsPred212.mul artinGaloisDef_324 artin_galois_le_lem_508)) (IsMatrixLinearExistsPred212.pow artinGaloisDef_92 (Computable.const 2))
  exact core_arithmetic_eq_lem_2612 (IsMatrixLinearExistsPred212.det (Primrec.list_length.comp (core_arithmetic_eq_lem_22400.comp Primrec.fst)).to_comp h_step_hyp_1538) fun _ _ => rfl

end Arithmetic2.SearchHeights.CoreArithmeticNs3036
