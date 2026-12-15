import Proofs.PolynomialRings.PolynomialRingsNs1016PolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1016
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

theorem polynomial_rings_lt_lem_152 (T : PolynomialRingsNs54) : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ) x => EffectiveForm.Proj a.1 a.2 x := by
  have core_arithmetic_eq_lem_15176 : Primrec fun s : (List SearchProcedure × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ) w =>
      IsLinearRecurrenceExistsPred2 a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    polynomial_rings_prop_of_computable_lem_10 T computable_eq_lem_882 (f := fun a : List SearchProcedure × ℕ => a.1) Computable.fst core_arithmetic_eq_lem_15176.to_comp fun _ _ => Iff.rfl
  refine polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => coreArithmeticDef_1216 x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem polynomial_rings_ne_zero_lem_356 (T : PolynomialRingsNs54) : SchemesCurvesNs14 fun (r : ℕ) x => EffectiveForm.CoreArithmeticNs1740 r x := by
  have h1 : SchemesCurvesNs14 fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    polynomial_rings_ne_lem_10 T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (polynomial_rings_eq_lem_22 T)
  have h2 : SchemesCurvesNs14 fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    polynomial_rings_ne_lem_10 T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (polynomial_rings_eq_lem_22 T)
  exact matrix_linear_eq_of_matrix_det_lem_120 (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def IsPolynomialRingsIffPred50 (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ EffectiveForm.CoreArithmeticNs156 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else EffectiveForm.core_arithmetic_prop_lem_2 r x u / x (2 * l + 1)

theorem core_arithmetic_iff_lem_20 (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    EffectiveForm.IsArtinGaloisExistsPred4 r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, IsPolynomialRingsIffPred50 r n N l i e x γ τ f := Iff.rfl

abbrev PolynomialRingsStruct388 : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem polynomial_rings_eq_lem_1104 (T : PolynomialRingsNs54) : SchemesCurvesNs14 fun (p : PolynomialRingsStruct388) w =>
    IsPolynomialRingsIffPred50 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : PolynomialRingsStruct388 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : PolynomialRingsStruct388 => p.1.1.1.1 := Primrec.fst.comp pa
  have suppCoeffSumDef_2 : Primrec fun p : PolynomialRingsStruct388 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have matrix_linear_eq_lem_1198 : Primrec fun p : PolynomialRingsStruct388 => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : PolynomialRingsStruct388 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : PolynomialRingsStruct388 => p.1.2 := Primrec.snd.comp Primrec.fst
  have combinatorics_graph_eq_lem_5482 : Primrec fun p : PolynomialRingsStruct388 => p.2 := Primrec.snd
  have linearRecurrenceDef_156 : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct388) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (linearRecurrenceDef_156 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct388) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (linearRecurrenceDef_156 (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : LinearRecurrenceNs8 fun (_ : PolynomialRingsStruct388) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : LinearRecurrenceNs8 fun (_ : PolynomialRingsStruct388) w => w 1 := T.term.var (Computable.const 1)
  have hy : LinearRecurrenceNs8 fun (p : PolynomialRingsStruct388) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi suppCoeffSumDef_2.to_comp)) (T.term.pow hτ combinatorics_graph_eq_lem_5482.to_comp))
      (T.term.pow hxl suppCoeffSumDef_2.to_comp)
  have hγ : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct388 × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have h_eq_hyp_4572 : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct388 × ℕ) w => EffectiveForm.core_arithmetic_prop_lem_2 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (polynomial_rings_eq_lem_1004 T) (f := fun q : PolynomialRingsStruct388 × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (PolynomialRingsStruct388 × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (linearRecurrenceDef_156 Primrec.snd).to_comp
  have h_step_hyp_19912 : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct388 × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (linearRecurrenceDef_156 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct388 × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      EffectiveForm.core_arithmetic_prop_lem_2 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : PolynomialRingsStruct388 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div h_eq_hyp_4572 h_step_hyp_19912)
  have h0 := polynomial_rings_eq_zero_lem_90 T hxl
  have hc := polynomial_rings_eq_of_computable_lem_16 T (N := fun p : PolynomialRingsStruct388 => p.1.1.1.2.2) matrix_linear_eq_lem_1198.to_comp hy hz
  exact matrix_linear_eq_of_matrix_det_lem_120 (T.term.or h0 hc) fun p w => Iff.rfl

theorem polynomial_rings_eq_lem_3486 (T : PolynomialRingsNs54) : LinearRecurrenceNs10 fun (b : ℕ × ℕ × ℕ) u =>
    EffectiveForm.IsArtinGaloisExistsPred4 b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := convex_measure_le_lem_444 T (polynomial_rings_eq_lem_1104 T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := polynomial_rings_ne_lem_10 T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (polynomial_rings_eq_lem_22 T)
  refine polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T (T.term.and hf h0).1) fun b u => ?_
  simp only [zmod_exists_lem_20, core_arithmetic_eq_lem_16074, Nat.mul_zero, linear_recurrence_eq_lem_822, core_arithmetic_iff_lem_20]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem polynomial_rings_exists_lem_168 (T : PolynomialRingsNs54) : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) z => ∃ x, EffectiveForm.Proj a.1 a.2.1 x ∧
    EffectiveForm.CoreArithmeticNs1740 a.2.1 x ∧ EffectiveForm.IsArtinGaloisExistsPred4 a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List SearchProcedure × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) w => EffectiveForm.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    polynomial_rings_prop_of_computable_lem_10 T (polynomial_rings_lt_lem_152 T) (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) w => EffectiveForm.CoreArithmeticNs1740 a.2.1 fun i => w (2 * i + 1) :=
    polynomial_rings_prop_of_computable_lem_10 T (polynomial_rings_ne_zero_lem_356 T).1 (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) w =>
      EffectiveForm.IsArtinGaloisExistsPred4 a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    polynomial_rings_prop_of_computable_lem_10 T (polynomial_rings_eq_lem_3486 T) (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List SearchProcedure × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T (T.val_fld_5320.and hP (T.val_fld_5320.and hL hN))) fun a z => ?_
  simp only [core_arithmetic_eq_zero_lem_388, core_arithmetic_eq_lem_16074, linear_recurrence_eq_lem_822]

end Arithmetic2.EffectiveForm.PolynomialRingsNs1016
