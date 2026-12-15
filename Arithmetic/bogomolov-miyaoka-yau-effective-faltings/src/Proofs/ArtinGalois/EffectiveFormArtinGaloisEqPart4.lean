import Proofs.ArtinGalois.EffectiveFormTensorLiouville22
import Proofs.MatrixLinear.Data2SumEq1562
import Proofs.ArtinGalois.Data2ArtinGaloisEqPart9
import Proofs.ArtinGalois.Data2ArtinGaloisEqPart5
import Proofs.ArtinGalois.Data2PolynomialRingsEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

theorem artin_galois_eq_lem_3304 : IsCoreArithmeticEqPred48 := by
  intro o normSumDef_16 k K _ _ _ _ z g n₀ n₁ N s
  have re := polynomial_rings_eq_lem_5158 o.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem o.val.coreArithmeticDef_992
  have mvpolyPolyDef_182 := sum_eq_lem_1562 o.term.polynomial_rings_eq_lem_4394 (artin_galois_eq_lem_8478 o.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem o.val.coreArithmeticDef_992 re)
    (artin_galois_eq_lem_7600 o.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem o.val o.val.val_fld_5476 re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (normSumDef_16.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : convex_measure_le_of_zmod_lem n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : ArtinGaloisNs2320 g n₀ n₁ → K | MatrixLinearNs118 X b ∧ ∀ w : convex_measure_le_of_zmod_lem n₀ n₁,
        LinearRecurrenceNs4 X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, core_arithmetic_iff_lem_726 X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((mvpolyPolyDef_182 k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h1 i) _
        (LinearRecurrenceNs4.convex_measure_mem_lem_12 (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : convex_measure_le_of_zmod_lem n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end Arithmetic2.EffectiveForm
