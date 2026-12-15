import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticEqPart14

noncomputable section

namespace Arithmetic2.EffectiveForm.CombinatoricsGraphNs382

open Parshin Parshin.Data2 CoreArithmeticNs2284
open Parshin.LinearRecurrenceNs8 (detProdDef coreArithmeticDef_98 val_lt_lem_294)

variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type} (al : ArtinGaloisStruct668) (mvpolyPolyDef_182 : ArtinGaloisStruct62) (tr : LogStruct36) (mm : MatrixStruct60)
  {S : P → WittSubspaceNs8}

theorem artin_galois_eq_lem_630 (T : WittSubspaceNs8) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : ArtinGaloisNs2378 S)
include hS

theorem submoduleMvpolyPolyDef : ArtinGaloisNs2378 fun π => (S π).g := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_12440 : ArtinGaloisNs2378 fun π => (S π).n₀ := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_12842 : ArtinGaloisNs2378 fun π => (S π).n₁ := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem artinGaloisDef_970 : ArtinGaloisNs2378 fun π => (S π).A := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem polynomial_rings_eq_lem_48 : ArtinGaloisNs2378 fun π => (S π).m := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_17954 : ArtinGaloisNs2378 fun π => (S π).s := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_2118 : ArtinGaloisNs2378 fun π => (S π).r := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_10966 : ArtinGaloisNs2378 fun π => (S π).M := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_16610 : ArtinGaloisNs2378 fun π => (S π).M' := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega
theorem core_arithmetic_eq_lem_24412 : ArtinGaloisNs2378 fun π => (S π).M₁ := hS.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega

theorem core_arithmetic_eq_lem_6082 {w : P → ℕ} (hw : ArtinGaloisNs2378 w) : ArtinGaloisNs2378 fun π => dim (S π).g (w π) := ((ArtinGaloisNs2378.const 2).mul hw).core_arithmetic_prop_lem_12.mul (submoduleMvpolyPolyDef hS).core_arithmetic_prop_lem_12
theorem core_arithmetic_eq_lem_25656 : ArtinGaloisNs2378 fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((ArtinGaloisNs2378.const 2).mul (core_arithmetic_eq_lem_12440 hS)).add (core_arithmetic_eq_lem_12842 hS)).core_arithmetic_prop_lem_12
theorem core_arithmetic_eq_lem_19922 : ArtinGaloisNs2378 fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((ArtinGaloisNs2378.const 2).mul (core_arithmetic_eq_lem_12440 hS)).add (core_arithmetic_eq_lem_12842 hS)).add (.const 1)

theorem core_arithmetic_eq_lem_21216 : FewOptimal fun π => CoreArithmeticNs3794 (S π) :=
  ((FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_12440 hS))).sum_prod_mem_of_mvpoly_poly_lem ((FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_12440 hS))).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_12842 hS))))).core_arithmetic_prop_lem_8
    (((FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (.const 2))).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_25656 hS)))).core_arithmetic_prop_lem_8 (FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS))))

theorem core_arithmetic_eq_lem_10582 : FewOptimal fun π => ArtinGaloisStruct574 (S π) :=
  (FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (.const 2))).core_arithmetic_prop_lem_8 ((FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_25656 hS))).sum_prod_mem_of_mvpoly_poly_lem
    (((FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS))).polynomial_rings_eq_lem_20 (core_arithmetic_eq_lem_21216 hS)).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS)))))

end

variable (z : ∀ π, PolynomialRingsNs50 (V π) (S π)) (ν : P → ℕ)

include al

theorem core_arithmetic_eq_lem_24922 (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, CoreArithmeticNs3794 (S π)) :
    WittSubspaceNs1056 V fun π τ => ((z π).map τ.φ).complex_analytic_eq_lem_98 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).complex_analytic_eq_lem_98 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).complex_analytic_eq_lem_98 (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [PolynomialRingsNs50.complex_analytic_eq_lem_98, PolynomialRingsNs50.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact core_arithmetic_eq_lem_10084 al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem core_arithmetic_eq_lem_802 (hS : ArtinGaloisNs2378 S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, ArtinGaloisStruct574 (S π)) :
    WittSubspaceNs1056 V fun π τ => ((z π).map τ.φ).IsSubmoduleAbsExistsPred66 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).IsSubmoduleAbsExistsPred66 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [PolynomialRingsNs50.IsSubmoduleAbsExistsPred66, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact core_arithmetic_eq_lem_10084 al _ al.one al.zero
  · exact al.det ((core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS)).comp hρ) fun _ _ ρ' _ j => core_arithmetic_eq_of_matrix_lem_412 al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).complex_analytic_eq_lem_98 (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (core_arithmetic_eq_lem_24922 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem core_arithmetic_eq_lem_7328 (hS : ArtinGaloisNs2378 S) (t : ∀ π, CoreArithmeticNs3794 (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    WittSubspaceNs1056 V fun π τ => ((z π).map τ.φ).artinGaloisDef_50 (ν π) (t π) (j π) := by
  simp only [PolynomialRingsNs50.artinGaloisDef_50]
  exact al.div (al.det (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS)) fun _ _ ρ _ l => core_arithmetic_eq_of_matrix_lem_744 al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (core_arithmetic_eq_lem_24922 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include mvpolyPolyDef_182

theorem core_arithmetic_eq_lem_1234 (m : P → ℕ → ℕ) (j : P → ℕ) (hm : ArtinGaloisNs2378 fun π => m π (j π)) (t : ∀ π, CoreArithmeticNs3794 (S π)) :
    CombinatoricsGraphNs4 V fun π τ => ((z π).map τ.φ).exp_eventually_lem_18 τ.v (m π) (j π) (t π) :=
  mvpolyPolyDef_182.elim (f := fun π τ t => ((z π).map τ.φ).exp_eventually_lem_18 τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => mvpolyPolyDef_182.inv (mvpolyPolyDef_182.pow (mvpolyPolyDef_182.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    mvpolyPolyDef_182.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).exp_eventually_lem_18 τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => mvpolyPolyDef_182.inv (mvpolyPolyDef_182.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => mvpolyPolyDef_182.zero

include tr in
theorem core_arithmetic_eq_lem_13296 (hS : ArtinGaloisNs2378 S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : ArtinGaloisNs2378 c) (hm : ∀ π j, m π j ≤ c π) :
    MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).IsConvexMeasureLePred100 τ.v (ν π) (m π) :=
  tr.log (mvpolyPolyDef_182.max mvpolyPolyDef_182.one (mvpolyPolyDef_182.many
    (I := fun π => CoreArithmeticNs3794 (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).artinGaloisDef_50 (ν π) x.1 x.2) * ((z π).map τ.φ).exp_eventually_lem_18 τ.v (m π) x.2.1 x.1)
    ((core_arithmetic_eq_lem_21216 hS).sum_prod_mem_of_mvpoly_poly_lem ((FewOptimal.fin (core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS))).polynomial_rings_eq_lem_44 _)) fun _ _ ρ hρ x => mvpolyPolyDef_182.mul
      (mvpolyPolyDef_182.atom (core_arithmetic_eq_lem_7328 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (core_arithmetic_eq_lem_1234 al mvpolyPolyDef_182 (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).core_arithmetic_le_lem_78 fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem core_arithmetic_eq_lem_6012 (hS : ArtinGaloisNs2378 S) (t : ∀ π, ArtinGaloisStruct574 (S π)) : CombinatoricsGraphNs4 V fun π τ => ((z π).map τ.φ).artinGaloisDef_1142 τ.v (ν π) (t π) :=
  mvpolyPolyDef_182.elim (f := fun π τ t => ((z π).map τ.φ).artinGaloisDef_1142 τ.v (ν π) t) t (fun _ _ _ _ _ => mvpolyPolyDef_182.one) fun _ _ ρ hρ _ =>
    mvpolyPolyDef_182.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).complex_analytic_eq_lem_98 (ν (ρ π))) (fun _ _ => 1)
      ((core_arithmetic_eq_lem_6082 hS (core_arithmetic_eq_lem_19922 hS)).comp hρ) (core_arithmetic_eq_lem_21216 (hS.comp hρ)) (fun _ _ ρ' _ j =>
        core_arithmetic_eq_lem_24922 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => mvpolyPolyDef_182.one).1

include tr

theorem core_arithmetic_eq_lem_10594 (hS : ArtinGaloisNs2378 S) : MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).matrixLinearDef_20 τ.v (ν π) :=
  tr.log (mvpolyPolyDef_182.max mvpolyPolyDef_182.one (mvpolyPolyDef_182.many (f := fun π τ a => val_lt_lem_294 τ.v (((z π).map τ.φ).IsSubmoduleAbsExistsPred66 (ν π))
    (((z π).map τ.φ).artinGaloisDef_1142 τ.v (ν π)) (((z π).map τ.φ).p a)) (FewOptimal.fin (core_arithmetic_eq_lem_2118 hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).IsSubmoduleAbsExistsPred66 (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).artinGaloisDef_1142 τ.v (ν (ρ π)))
        ((core_arithmetic_eq_lem_6082 hS (.const 2)).comp hρ) (core_arithmetic_eq_lem_10582 (hS.comp hρ))
        (fun _ _ ρ' h_le_hyp_10960 j => core_arithmetic_eq_lem_802 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp h_le_hyp_10960))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' h_le_hyp_10960 j => core_arithmetic_eq_lem_6012 al mvpolyPolyDef_182 mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp h_le_hyp_10960)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨FewOptimal.fin ((core_arithmetic_eq_lem_6082 hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end Arithmetic2.EffectiveForm.CombinatoricsGraphNs382
