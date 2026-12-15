import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.PMatrixDetEqPart2
import Proofs.PolynomialRings.BPolynomialRingsEqPart3
import Proofs.ArtinGalois.ArtinGaloisNs2428ArtinGalois2938
set_option autoImplicit false

namespace MatrixLinearNs2554.M.P
end MatrixLinearNs2554.M.P
namespace CoreArithmeticNs1970.M.P
open MatrixLinearNs2554 MatrixLinearNs2554.M.P
variable [MatrixLinearNs16]
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm PolynomialRingsNs1172.B.Z CoreArithmeticNs1970.M.K
open PolynomialRingsNs1172.C (matrixLinearDef_1116)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100 := fun M κ δ σ Ω _ _ β matrixLinearDef_184 I hI q S j m l lin_indep_exists_lem => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := ArtinGaloisStruct2 Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((matrixLinearDef_184 L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := lin_indep_exists_lem.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := tensorLiouvilleDef_134 2 0 (.add (.mul (j := 0) .abelian_heights_le_lem_14 (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 j))) .abelian_heights_le_lem_14)
  have t2 : T 5 j ≤ T 11 j := core_arithmetic_le_lem_3260 (by omega) le_rfl
  have matrix_linear_le_lem_2088 : T 8 (T 11 j) ≤ T 25 j := tensorLiouvilleDef_134 9 11 (Le.T 8 (j := 0) (.coreArithmeticDef_56 le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, polynomial_rings_lt_lem_158, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (matrix_det_eq_lem (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => matrix_linear_exists_of_poly_lem (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (mvpoly_poly_eq_lem_818 _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (lin_indep_exists_lem.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, polynomial_rings_lt_lem_158 i p]
  have IsProdLePred14 : ∀ i, B.ConvexMeasureNs1988 (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := polynomial_rings_prop_lem_392 (algebraMap Ω L) (lin_indep_exists_lem.2.2 t)
      exact IsSumPrimeExistsPred2 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (matrix_linear_le_lem_4 (β := β') (S := S) ⟨mvpoly_poly_abs_eq_lem_42 _ lin_indep_exists_lem.1, lin_indep_exists_lem.2.1, fun l => polynomial_rings_prop_lem_392 _ (lin_indep_exists_lem.2.2 l)⟩ σ.h σ.deg (matrixLinearDef_184 L).one (hw i) (by omega) (by omega))
        fun p => polynomial_rings_le_lem_1924 (polynomial_rings_eq_lem_822 (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → AlgOfSize g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    polynomial_rings_prop_lem_142 (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (polynomial_rings_lt_lem_158 i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : ArtinGaloisNs1316 κ (E i)), aeval (w i) P = 0 → matrix_det_eq_lem ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (mvpoly_poly_eq_lem_2068 (K := E i) _ ▸ (matrixLinearDef_184 (E i)).complex_analytic_eq_zero_of_mvpoly_poly_lem_12) (funext (polynomial_rings_lt_lem_158 i) ▸ polynomial_rings_prop_of_inj_lem_20 tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((mvpoly_poly_eq_lem_818 _ _).trans (hw i))
  let a := fun i l => eval (w i) (matrix_det_eq_lem (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (matrixLinearDef_184 (E i)).del (by
    rw [PolynomialRingsNs1658.IsSumExistsPred2, bind₁_X_right, mvpoly_poly_eq_lem_2068, mvpoly_poly_eq_lem_2068]
    exact G i _ ((mvpoly_poly_eq_lem_818 _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have coreArithmeticDef_1180 : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (matrixLinearDef_184 L).mvpolyPolySuppDef_10 p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, mvpoly_poly_eq_lem_2068, mvpoly_poly_eq_lem_2068, mvpoly_poly_eq_lem_2068, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have matrixLinearDef_1608 : ∀ i l, AlgOfSize (T 25 j) (Y i) (x i l) := fun i l => polynomial_rings_le_lem_1924 (B.mvpoly_poly_exists_of_ideal_prime_lem L _ _ _ _ _ _ (IsProdLePred14 i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    mvpoly_poly_eq_lem_672 (polynomial_rings_le_lem_1166 _ _ (by omega) (by omega)) t2, mvpoly_poly_eq_lem_672 (polynomial_rings_le_lem_1166 _ _ (by omega) (by omega)) t2, (polynomial_rings_le_lem_936 _ _ _).trans_ne (a0 i), by
      rw [polynomial_rings_le_lem_936, polynomial_rings_le_lem_936]; exact mul_div_cancel₀ _ (a0 i)⟩) matrix_linear_le_lem_2088
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [coreArithmeticDef_1180, polynomial_rings_lt_lem_158] using tb,
    by simp only [coreArithmeticDef_1180]; exact matrixLinearDef_1608, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine TensorLiouvilleTellNs.ArtinGaloisNs2186.smul hI.1 (fun P p => TensorLiouvilleTellNs.artin_galois_mem_lem_144 fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, mvpoly_poly_eq_lem_2068, mvpoly_poly_eq_lem_818] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := ArtinGaloisNs2428.mvpoly_poly_exists_lem_264 (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (ArtinGaloisNs2428.artin_galois_le_lem_1308 ?_) (ArtinGaloisNs2428.artin_galois_le_lem_1308 ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (matrixLinearDef_1608 i l)
    · rintro _ ⟨p, rfl⟩
      exact ArtinGaloisNs2428.polynomial_rings_iff_lem_504 (subset_adjoin _ _ ⟨_, p.1.2, _, ((coreArithmeticDef_1180 _ _).trans (polynomial_rings_lt_lem_158 _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [mvpoly_poly_eq_lem_2068] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), Specialises (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine mvpoly_poly_ne_zero_lem_320 (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((mvpoly_poly_supp_le_lem_98 _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((IsProdLePred14 p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := abs_sum_eq_lem_10 (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← mvpoly_poly_supp_le_lem_98, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (matrixLinearDef_184 (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine mvpoly_poly_ne_zero_lem_320 this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine mvpoly_poly_ne_zero_lem_320 k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [polynomial_rings_le_lem_936]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end CoreArithmeticNs1970.M.P
