import Proofs.PolynomialRings.PolynomialRingsNs1016PolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1016
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

def IsPolynomialRingsIffPred52 (r m n N i j l : ℕ) (x : ℕ → ℂ) (f : ℂ) : Prop :=
  x (2 * i) * computable_eq_lem_6 1 x j = 0 ∨ EffectiveForm.CoreArithmeticNs156 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * computable_eq_lem_6 1 x j ^ n))
    fun u => if u % 2 = 0 then EffectiveForm.core_arithmetic_prop_lem_2 r x u / x (2 * i) else computable_eq_lem_6 1 (EffectiveForm.core_arithmetic_prop_lem_2 r x) (u / 2) / computable_eq_lem_6 1 x j

theorem core_arithmetic_iff_lem_14 (r : ℕ) (x : ℕ → ℂ) (m n N : ℕ) :
    EffectiveForm.MatrixLinearProductsNs r x m n N ↔ ∃ f, f ≠ 0 ∧ ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, IsPolynomialRingsIffPred52 r m n N i j l x f := Iff.rfl

abbrev PolynomialRingsStruct316 : Type := (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem polynomial_rings_eq_lem_5462 (T : PolynomialRingsNs54) : SchemesCurvesNs14 fun (p : PolynomialRingsStruct316) w =>
    IsPolynomialRingsIffPred52 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * k)) (w 1) := by
  have pa : Primrec fun p : PolynomialRingsStruct316 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : PolynomialRingsStruct316 => p.1.1.1.1 := Primrec.fst.comp pa
  have pm : Primrec fun p : PolynomialRingsStruct316 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have suppCoeffSumDef_2 : Primrec fun p : PolynomialRingsStruct316 => p.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have matrix_linear_eq_lem_1198 : Primrec fun p : PolynomialRingsStruct316 => p.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have pi : Primrec fun p : PolynomialRingsStruct316 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun p : PolynomialRingsStruct316 => p.1.2 := Primrec.snd.comp Primrec.fst
  have pl : Primrec fun p : PolynomialRingsStruct316 => p.2 := Primrec.snd
  have two : Primrec fun s : ℕ × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have combinatoricsGraphDef_344 : Primrec fun s : (PolynomialRingsStruct316 × ℕ) × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hxi : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct316) w => w (2 * (2 * p.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hxl : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct316) w => w (2 * (2 * p.2 + 1)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hf : LinearRecurrenceNs8 fun (_ : PolynomialRingsStruct316) w => w 1 := T.term.var (Computable.const 1)
  have hcj : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct316) w => computable_eq_lem_6 1 (fun k => w (2 * k)) p.1.2 :=
    T.term.comp (polynomial_rings_eq_lem_748 T) (f := fun p : PolynomialRingsStruct316 => p.1.2) (v := fun s : PolynomialRingsStruct316 × ℕ => 2 * s.2) pj.to_comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
  have hy : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct316) w => w 1 * w (2 * (2 * p.2 + 1)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1 + 1) /
      (w (2 * (2 * p.1.1.2)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1) * computable_eq_lem_6 1 (fun k => w (2 * k)) p.1.2 ^ p.1.1.1.2.2.1) :=
    T.term.div (T.term.mul hf (T.term.pow hxl (Primrec.succ.comp (Primrec.nat_mul.comp pm suppCoeffSumDef_2)).to_comp))
      (T.term.mul (T.term.pow hxi (Primrec.nat_mul.comp pm suppCoeffSumDef_2).to_comp) (T.term.pow hcj suppCoeffSumDef_2.to_comp))
  have h_eq_hyp_4572 : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct316 × ℕ) w => EffectiveForm.core_arithmetic_prop_lem_2 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 :=
    T.term.comp (polynomial_rings_eq_lem_1004 T) (f := fun q : PolynomialRingsStruct316 × ℕ => (q.1.1.1.1.1, q.2)) (v := fun s : (PolynomialRingsStruct316 × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp combinatoricsGraphDef_344.to_comp
  have hcc : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct316 × ℕ) w => computable_eq_lem_6 1 (EffectiveForm.core_arithmetic_prop_lem_2 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) :=
    T.term.comp (polynomial_rings_eq_lem_4624 T) (f := fun q : PolynomialRingsStruct316 × ℕ => (q.1.1.1.1.1, q.2 / 2))
      (v := fun s : (PolynomialRingsStruct316 × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))).to_comp combinatoricsGraphDef_344.to_comp
  have h_step_hyp_29674 : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct316 × ℕ) w => w (2 * (2 * q.1.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (pi.comp Primrec.fst))).to_comp
  have h_step_hyp_1512 : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct316 × ℕ) w => computable_eq_lem_6 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.comp (polynomial_rings_eq_lem_748 T) (f := fun q : PolynomialRingsStruct316 × ℕ => q.1.1.2) (v := fun s : (PolynomialRingsStruct316 × ℕ) × ℕ => 2 * s.2)
      (pj.comp Primrec.fst).to_comp combinatoricsGraphDef_344.to_comp
  have hz : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct316 × ℕ) w => if q.2 % 2 = 0 then EffectiveForm.core_arithmetic_prop_lem_2 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 /
      w (2 * (2 * q.1.1.1.2)) else computable_eq_lem_6 1 (EffectiveForm.core_arithmetic_prop_lem_2 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) /
        computable_eq_lem_6 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.ite (b := fun q : PolynomialRingsStruct316 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      (T.term.div h_eq_hyp_4572 h_step_hyp_29674) (T.term.div hcc h_step_hyp_1512)
  have h0 := polynomial_rings_eq_zero_lem_90 T (T.term.mul hxi hcj)
  have hc := polynomial_rings_eq_of_computable_lem_16 T (N := fun p : PolynomialRingsStruct316 => p.1.1.1.2.2.2) matrix_linear_eq_lem_1198.to_comp hy hz
  exact matrix_linear_eq_of_matrix_det_lem_120 (T.term.or h0 hc) fun p w => Iff.rfl

theorem polynomial_rings_eq_lem_5754 (T : PolynomialRingsNs54) : LinearRecurrenceNs10 fun (a : ℕ × ℕ × ℕ × ℕ) x => EffectiveForm.MatrixLinearProductsNs a.1 x a.2.1 a.2.2.1 a.2.2.2 := by
  have h2 := (T.term.below (polynomial_rings_eq_lem_5462 T) (n := fun q : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp).1
  have h1 := convex_measure_le_lem_444 T h2 (n := fun s : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * s.1.1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)).to_comp
  have h0 := (T.term.below h1 (n := fun a : ℕ × ℕ × ℕ × ℕ => a.1) Computable.fst).1
  have hf := polynomial_rings_ne_lem_10 T (T.term.var (f := fun _ : ℕ × ℕ × ℕ × ℕ => 1) (Computable.const 1)) (polynomial_rings_eq_lem_22 T)
  refine polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T (T.term.and hf h0).1) fun a x => ?_
  simp only [zmod_exists_lem_20, core_arithmetic_eq_lem_16074, core_arithmetic_iff_lem_14]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

end Arithmetic2.EffectiveForm.PolynomialRingsNs1016
