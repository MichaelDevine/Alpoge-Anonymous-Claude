import Proofs.PolynomialRings.PolynomialRingsNs1016PolynomialRingsLt
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1016
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

abbrev PolynomialRingsStruct46 : Type := (List SearchProcedure × ℕ × ℕ × ℕ) × SearchProcedure

theorem polynomial_rings_eq_lem_666 (T : PolynomialRingsNs54) (C : EffectiveForm.MvpolyPolyFinrankStruct) :
    LinearRecurrenceNs10 fun (a : List SearchProcedure × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => EffectiveForm.IsArtinGaloisExistsPred426 a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : LinearRecurrenceNs8 fun (q : PolynomialRingsStruct46 × ℕ) w => computable_eq_lem_6 (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : PolynomialRingsStruct46) w => w 1) (ψ := fun (q : PolynomialRingsStruct46 × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have zmodDef_48 : LinearRecurrenceNs8 fun (b : PolynomialRingsStruct46) w => b.2.val (computable_eq_lem_6 (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : PolynomialRingsStruct46 => b.2) Computable.snd hc
  have S1 : SchemesCurvesNs14 fun (b : PolynomialRingsStruct46) w => b.2.val (computable_eq_lem_6 (w 1) fun i => w (2 * i)) ≠ 0 :=
    polynomial_rings_ne_lem_10 T zmodDef_48 (polynomial_rings_eq_lem_22 T)
  have core_arithmetic_eq_lem_15176 : Primrec fun s : PolynomialRingsStruct46 × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (polynomial_rings_eq_zero_lem_264.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : LinearRecurrenceNs10 fun (b : PolynomialRingsStruct46) w => ∃ x, EffectiveForm.Proj b.1.1 b.1.2.1 x ∧ EffectiveForm.CoreArithmeticNs1740 b.1.2.1 x ∧
      EffectiveForm.IsArtinGaloisExistsPred4 b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => computable_eq_lem_6 (w 1) (fun i => w (2 * i)) (i + 1))
        (computable_eq_lem_6 (w 1) (fun i => w (2 * i)) 0) :=
    polynomial_rings_prop_of_computable_lem_10 T (polynomial_rings_exists_lem_168 T) (f := fun b : PolynomialRingsStruct46 => b.1) Computable.fst core_arithmetic_eq_lem_15176.to_comp fun b w => by simp
  have CoreArithmeticNs2740 := C PolynomialRingsStruct46 _ hNF
  have CoreArithmeticNs3744 : LinearRecurrenceNs10 fun (b : PolynomialRingsStruct46) γ => ∃ τ, b.2.val (computable_eq_lem_6 τ γ) ≠ 0 :=
    polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T S1.1) fun b γ => by
      simp only [zmod_exists_lem_20, core_arithmetic_eq_lem_16074]
      exact polynomial_rings_exists_lem_334
  have E2 : LinearRecurrenceNs10 fun (b : PolynomialRingsStruct46) γ => ¬∃ τ, b.2.val (computable_eq_lem_6 τ γ) ≠ 0 ∧ ¬∃ x, EffectiveForm.Proj b.1.1 b.1.2.1 x ∧
      EffectiveForm.CoreArithmeticNs1740 b.1.2.1 x ∧ EffectiveForm.IsArtinGaloisExistsPred4 b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C PolynomialRingsStruct46 _ (polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T (T.val_fld_5320.and S1.1 CoreArithmeticNs2740)) fun b γ => by
      simp only [zmod_exists_lem_20, core_arithmetic_eq_lem_16074]
      exact polynomial_rings_exists_lem_334)
  have h_eq_hyp_8938 := T.val_fld_5320.any (l := fun a : List SearchProcedure × ℕ × ℕ × ℕ => artinGaloisDef_1072 a.2.2.2) (T.val_fld_5320.and CoreArithmeticNs3744 E2)
    (computable_eq_lem_310.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := polynomial_rings_prop_of_computable_lem_10 T h_eq_hyp_8938 (f := fun a : List SearchProcedure × ℕ × ℕ × ℕ => a)
    (v := fun s : (List SearchProcedure × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ artinGaloisDef_1072 a.2.2.2, (∃ τ, p.val (computable_eq_lem_6 τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (computable_eq_lem_6 τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, EffectiveForm.Proj a.1 a.2.1 x ∧ EffectiveForm.CoreArithmeticNs1740 a.2.1 x ∧
        EffectiveForm.IsArtinGaloisExistsPred4 a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine polynomial_rings_eq_lem_6914 (polynomial_rings_exists_lem_748 T hodd) fun a _ => ?_
  simp only [core_arithmetic_eq_zero_lem_388]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, computable_iff_lem_4.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, computable_iff_lem_4.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end Arithmetic2.EffectiveForm.PolynomialRingsNs1016
