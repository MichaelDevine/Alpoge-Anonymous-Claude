import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem inj_eq_lem_390 : IsMatrixLinearEqPred166 := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : Place L (S.K i) => (⟨i, P⟩ : S.CoreArithmeticNs3758) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have matrix_linear_eq_lem_2250 : ∀ i P, S.matrixLinearDef_696 i P = if ⟨i, P⟩ ∈ S.convexMeasureDef_14 then 1 else 0 := fun i P =>
    SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ ((S.convexMeasureDef_14.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.nat_deg_exists_lem (S.gen β) = (S.X β.1).K β.2 + S.matrixLinearDef_696 β.1 β.2 := fun β => by
    have p1 := β.2.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have p0 := β.2.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
    obtain ⟨d0, d1⟩ := (S.X β.1).matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 β.2 p1
    rw [MatrixLinearNs2202.gen, matrix_linear_eq_lem_2250, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 one_ne_zero d0, β.2.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]; ring⟩
  refine ⟨fun i => ?_, matrix_linear_eq_lem_2250, ge, fun n E q hE => ?_⟩
  · rw [MatrixLinearNs2202.d, SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_2456, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_of_support_subset _
      (s := S.convexMeasureDef_14.preimage _ (inj i).injOn) (fun P h => by simpa [matrix_linear_eq_lem_2250] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (matrix_linear_eq_lem_2250 i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, MatrixLinearNs2202.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + E i)) → ∀ β ∈ S.convexMeasureDef_14,
      β.2.suppSumProdDef 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((hC.val_fld_2362 _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.nat_deg_exists_lem (S.gen β ^ n))))
    rw [β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + E i)) ∧ ∀ β ∈ S.convexMeasureDef_14,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => Place.artin_galois_mem_lem_22 _ hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.artin_galois_ne_zero_lem_92.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.CoreArithmeticNs3758 => (γ.2.matrix_linear_iff_lem_4 hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Place.val_eq_of_prime_spectrum_ideal_lem _ hC c (reg h.1 β hβ),
          Place.val_eq_of_prime_spectrum_ideal_lem _ hC c (reg h.1 _ (S.artin_galois_ne_zero_lem_92.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end Arithmetic2.CoreArithmeticNs3662.Local2
