import Proofs.ArtinGalois.ArtinGaloisNs2232MonoCardStruct
import Proofs.MatrixLinear.ArtinGaloisNs2232MatrixSumEq
import Proofs.PolynomialRings.PolynomialRingsNs1468TensorPower

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs2232
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open ArtinGaloisNs298 (CoreArithmeticNs1386 TensorLiouvilleUltraNs)
open PureShimuraBounds (A)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_548 {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : CoreArithmeticNs1386 R 𝒢) :
    MatrixLinearNs2372.F.Closed2 Y (polynomial_rings_iff_lem_218 θ) (TensorLiouvilleUltraNs Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem polynomial_rings_prop_lem_2000 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (am : IsSubmoduleAbsExistsPred50) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (tensorPower : PureShimuraBounds.U.ArtinGaloisNs444) (absDef_436 : IsPolynomialRingsDvdPred) (lm : IsPolynomialRingsDvdPred4) (polynomialRingsDef_452 : IsProdDvdPred)
    (matrix_linear_eventually_of_submodule_lem_4 : PolynomialRingsNs954) (S : WittSubspaceNs1120) (zp : IsArtinGaloisEqPred502 S) : IsMonoExistsPred6 S := fun g r M B h => by
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  obtain ⟨b₀, d⟩ := mvpoly_poly_exists_lem_270 fx mvpolyPolyDef_182 (top a t l1 h)
  have k : ∀ j, ∃ h_step_hyp_12926 h_exists_hyp_290, PolynomialRingsNs922 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (PolynomialRingsNs272 M ⊥) (CoreArithmeticNs3754 M ⊥) j ((g + r) ^ 2 + B.E.n) h_step_hyp_12926 h_exists_hyp_290 ∧ ∀ R, ∃ c,
      ∀ 𝒢, CoreArithmeticNs1386 R 𝒢 → IsNcardAbsLePred30 (PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r)) (PolynomialRingsNs1468.tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) h_step_hyp_12926 c
        (TensorLiouvilleUltraNs (PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r)) (PolynomialRingsNs1468.tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := tensorPower B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.core_arithmetic_eq_of_matrix_lem_476.1 m0
    have abelian_heights_eq_lem_2914 := h.core_arithmetic_eq_of_matrix_lem_476.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' abelian_heights_eq_lem_2914 (r * j) B' _ _ _ ((S.C B'.D).base _ m abelian_heights_eq_lem_2914).1
    obtain ⟨c, h_step_hyp_5426, tac_step_4⟩ := h'.core_arithmetic_eq_of_matrix_lem_476.2.2.1
    obtain ⟨⟨h_step_hyp_7054, finrankDef_12⟩, -⟩ := a.b.val_fld_2890 _ (r * j) _ c h_step_hyp_5426 tac_step_4
    obtain ⟨𝒟, ε, -, q⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem a.l.val_fld_3830 (a.b.val_fld_5832 _ _ _ c h_step_hyp_5426 tac_step_4) finrankDef_12
    have u : polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      OptimalSubvarieties.MatrixLinearNs192.polynomial_rings_eq_lem_952 (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : MatrixLinearNs2372.F.IsAbsEqPred30 (B'.X (r * j)) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (PolynomialRingsNs272 (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 abelian_heights_eq_lem_2914 B'
    rw [u] at z
    obtain ⟨h_step_hyp_52516, prop_fld_1252⟩ := h'.mod
    obtain ⟨h_step_hyp_46864, matrix_linear_mem_of_norm_lem_8⟩ := PolynomialRingsNs1468.artin_galois_le_lem_3398 mvpolyPolyDef_182 j
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := polynomialRingsDef_452 g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : CoreArithmeticNs1386 R 𝒢) => artin_galois_exists_of_abs_lem_4 (PolynomialRingsNs272 := IsPolynomialRingsExistsPred414 e M) fx matrix_linear_mem_of_norm_lem_8 (((abs_finite_lem_6 fx prop_fld_1252 z
      ((absDef_436 g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (polynomial_rings_prop_of_mvpoly_poly_lem_548 i))).image (deriv_norm_integral_le_lem_2 e M)).subset fun W w =>
        (core_arithmetic_le_lem_5742 _ W (polynomial_rings_prop_of_mvpoly_poly_lem_548 i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := OptimalSubvarieties.MatrixLinearNs192.box (Fin 0 ⊕ (Fin j → OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => mono_card_le_lem (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose h_step_hyp_12926 h_exists_hyp_290 k c k' using k
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ : ∃ b, PureShimuraBounds.ContainsSpecialLinear b ∧ Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), artin_galois_eq_lem_7748 fx _ _ _ _ 𝒯 _ b _ mvpolyPolyDef_182 (top a t l1 h) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono d polynomial_rings_eq_lem_3516) f1
    (fun x => (core_arithmetic_le_lem_4240 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (matrix_linear_eventually_of_submodule_lem_4 _ _ _ _ 𝒯 _ _ b C mvpolyPolyDef_182 (matrix_linear_eq_lem_1876 a t l1 h) (matrix_linear_eq_lem_4574 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 c1 fun R j l => ⟨h_step_hyp_12926 j, h_exists_hyp_290 j, ⟨(k j).sub, (k j).card_le_of_mvpoly_poly_lem_20,
        fun Y Z p core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 T core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 => ((k j).up Y Z p core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 T core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 polynomial_rings_exists_lem_690) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => mono_card_le_lem (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end MixedShimuraBounds.ArtinGaloisNs2232
