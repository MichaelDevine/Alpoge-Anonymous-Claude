import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MWittSubspaceNs304Part2
import Proofs.PolynomialRings.PolynomialRingsNs1540TotDegLe
import Proofs.AbelianHeights.CAbelianHeightsEq
import Proofs.MatrixLinear.PolynomialRingsNs568MvpolyPolyCoeff
import Proofs.PolynomialRings.BMvpolyPolyEqPart2
set_option autoImplicit false

namespace MatrixLinearNs2554.PolynomialRingsNs1540
end MatrixLinearNs2554.PolynomialRingsNs1540
namespace CoreArithmeticNs1970.PolynomialRingsNs1540
open MatrixLinearNs2554 MatrixLinearNs2554.PolynomialRingsNs1540
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86 CoreArithmeticNs1970.M Sum
open MatrixLinearNs2160 (ArtinGaloisNs1316)
open PolynomialRingsNs1172.C (matrixLinearDef_1116)
open PolynomialRingsNs1172.B.Z (mvpoly_poly_supp_le_lem_98 mvpoly_poly_eq_lem_672 mvpoly_poly_eq_lem_126 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_468 witt_subspace_le_lem_1258)
open Fintype (card)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {M κ δ k G : ℕ} {D : PolynomialRingsNs2078 M κ δ}
theorem polynomial_rings_eq_lem_4226 {K B : Type} [Field K] [CommRing B] [Algebra K B] (z : Fin (κ + 2) → B) (h : z 0 = 1) (P : ArtinGaloisNs1316 (κ + 1) K) :
    aeval (fun i : Fin (κ + 1) => z i.succ) (polynomialRingsDef_188 P) = aeval z P := by
  rw [polynomialRingsDef_188, aeval_bind₁]
  exact congrArg (aeval · P) (funext (Fin.cases (by simp [h]) fun i => by simp))
theorem matrix_linear_ne_zero_lem_22 (fr : CoreArithmeticNs1970.M.MvpolyPolyCoeffStruct60) (o : D.ConvexMeasureSitesNs2 k G) {τ : Type} [Fintype τ] (i : Fin (M + 1)) (f : τ → Fin (M + 1)) : ∃ (ι : Type) (_ : Fintype ι)
    (Y : ι → MvPolynomial ((ArtinGaloisStruct462 ⊕ τ) ⊕ Fin (M + 2)) ℤ), (∀ l, Bounded2 ((k + 2) ^ (M + 3)) (Y l)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (a : τ → Ω), IsMvpolyPolyExistsPred234 Y (Sum.elim (algebraMap ArtinGaloisStruct462 Ω) a) ↔
        ∃ z : Fin (M + 1) → Ω, (∀ P ∈ D.I, aeval z P = 0) ∧ z i = 1 ∧ z ∘ f = a := by
  obtain ⟨s, s1, s2⟩ := core_arithmetic_prop_lem_2 (I := D.I) (S := {P | P ∈ D.I ∧ P.totalDegree ≤ k}) fun x h => o.cut x fun P a b => h P ⟨a, b⟩
  choose u hu using fun P : s => (fr ArtinGaloisStruct462 M k).2.2.1 P (s1 P.2).2
  choose R r1 r2 using fun P : s => PolynomialRingsNs1172.C.PolynomialRingsNs568.mvpoly_poly_coeff_ne_zero_lem.matrixLinearDef_1116 (γ := ArtinGaloisStruct462 ⊕ τ) (inl ∘ u P)
  have t : 2 ≤ (k + 2) ^ (M + 3) := le_add_self.trans (Nat.le_self_pow (by omega) _)
  refine ⟨s ⊕ Option (Option τ), inferInstance, Sum.elim (fun P => rename Sum.swap (R P)) fun o => o.elim (X (inr 0) - 1) fun o =>
    o.elim (X (inr i.succ) - 1) fun t => X (inr (f t).succ) - X (inl (inr t)), ?_, fun Ω _ _ a => ?_⟩
  · rintro (P | _ | _ | j)
    exacts [witt_subspace_le_lem_1258 (r1 P) _, mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_126 _) mvpoly_poly_eq_lem_1986) t, mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_126 _) mvpoly_poly_eq_lem_1986) t, mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_126 _) (mvpoly_poly_eq_lem_126 _)) t]
  have e : ∀ (z : Fin (M + 2) → Ω) (P : s), z 0 = 1 → aeval (Sum.elim (Sum.elim (algebraMap ArtinGaloisStruct462 Ω) a) z) (rename Sum.swap (R P)) =
      aeval (fun i : Fin (M + 1) => z i.succ) P.1 := fun z P h => by
    have := congrArg (eval z) ((((fr ArtinGaloisStruct462 (M + 1) k).1 (u P)).2 Ω (algebraMap ArtinGaloisStruct462 Ω)).trans (r2 P Ω (Sum.elim (algebraMap ArtinGaloisStruct462 Ω) a)))
    rw [eval_map, ← aeval_def, mvpoly_poly_supp_le_lem_98] at this
    rw [← hu P, polynomial_rings_eq_lem_4226 z h, this, aeval_rename]
    exact congrArg (aeval · _) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩))
  constructor
  · rintro ⟨z, h⟩
    have h0 : z 0 = 1 := by simpa [sub_eq_zero] using h (inr none)
    exact ⟨fun i => z i.succ, s2 Ω _ fun P m => (e z ⟨P, m⟩ h0).symm.trans (h (inl ⟨P, m⟩)),
      by simpa [sub_eq_zero] using h (inr (some none)), funext fun t => by simpa [sub_eq_zero] using h (inr (some (some t)))⟩
  · rintro ⟨z, h, h1, rfl⟩
    refine ⟨Fin.cons 1 z, ?_⟩
    rintro (P | _ | _ | j)
    · exact (e _ P rfl).trans (h _ (s1 P.2).1)
    all_goals simp [h1]

theorem mvpolyPolySumDef (fr : CoreArithmeticNs1970.M.MvpolyPolyCoeffStruct60) : IsPolynomialRingsIffPred := fun M κ δ D k G o => by
  obtain ⟨L, _, _, _, ξ, hξ⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem D.prime
  have m : ∀ P, aeval ξ P = 0 ↔ P ∈ D.I := fun P => hξ ▸ Iff.rfl
  obtain ⟨e, he⟩ := (MatrixLinearStruct10 (B := L) D.prime D.hom D.dim).1
  have x0 : ξ (e 0) ≠ 0 := fun z => X_ne_zero 0 (he _ ((m _).1 (by rw [rename_X, aeval_X, z])))
  obtain ⟨x, x1, hx⟩ : ∃ x : Fin (M + 1) → L, x (e 0) = 1 ∧ ∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I) :=
    ⟨(ξ (e 0))⁻¹ • ξ, inv_mul_cancel₀ x0, fun P n h => by rw [tensorLiouvilleDef_6 h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero x0)), m]⟩
  have l := o.le
  have t := D.two
  have c := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin, Fintype.card_fin] at c
  have a : ∀ {b}, b ≤ k + 3 → Le 0 (T 0 k) b := fun h => .coreArithmeticDef_56 (h.trans ((Nat.add_le_add_left (by norm_num) k).trans (core_arithmetic_le_lem_5336 0 _)))
  refine ⟨L, inferInstance, inferInstance, x, e, hx, he, x1, algebraicIndependent_iff.2 fun P h => ?_, ?_, fun i => ?_⟩
  · obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ideal_iff_lem_88 (rename Fin.succ P) 0
    have := core_arithmetic_exists_lem_182 _ (Fin.cons 1 X : Fin (κ + 1) → MvPolynomial (Fin κ) ArtinGaloisStruct462) rfl
    rw [he Q ((hx _ _ witt_subspace_eq_lem_336.rename_isHomogeneous).1 (by rw [aeval_rename, core_arithmetic_exists_lem_182 L _ x1, aeval_rename]; exact h)), map_zero, aeval_rename] at this
    exact (aeval_X_left_apply P).symm.trans this.symm
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact tensorLiouvilleDef_134 1 0 ((a (by omega)).add (a (by omega)))
  obtain ⟨ι, _, Y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_ne_zero_lem_22 fr o (e 0) fun t : Option (Fin κ) => t.elim i fun j => e j.succ
  obtain ⟨Ω, _, _, _, b, hb⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (ι := Option (Fin κ)) (k := ArtinGaloisStruct462) Ideal.isPrime_bot
  have ib : AlgebraicIndependent ArtinGaloisStruct462 b := algebraicIndependent_iff.2 fun P h => hb.le h
  have := PolynomialRingsNs1172.C.poly_iff_lem_22 Ω
  have := PolynomialRingsNs1172.C.poly_iff_lem_22 L
  obtain ⟨μ, R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := PolynomialRingsNs1172.inj_exists_of_matrix_lem _ _ ι Ω _ _ Y (Sum.elim (algebraMap ArtinGaloisStruct462 Ω) b) ((Fintype.card_fin _).trans_le
    ((show M + 2 ≤ k + 2 by omega).trans (Nat.le_self_pow (n := M + 3) (by omega) _))) core_arithmetic_le_lem_1694
  have v : ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (w : Option (Fin κ) → F) (r : MvPolynomial (ArtinGaloisStruct462 ⊕ Option (Fin κ)) ℤ),
      aeval w (aeval (Sum.elim C X) r : MvPolynomial (Option (Fin κ)) ArtinGaloisStruct462) = aeval (Sum.elim (algebraMap ArtinGaloisStruct462 F) w) r := fun F _ _ w r =>
    (mvpoly_poly_supp_le_lem_98 (aeval w : MvPolynomial (Option (Fin κ)) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] F).toRingHom _ r).trans
      (congrArg (aeval · r) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩)))
  have dg := tot_deg_le_of_mvpoly_poly_lem_332 (R := ℤ) (K := ArtinGaloisStruct462) (τ := Option (Fin κ)) (f := Sum.elim C X) (fun r => by
    rw [eq_intCast, ← map_intCast (C : ArtinGaloisStruct462 →+* MvPolynomial (Option (Fin κ)) ArtinGaloisStruct462), totalDegree_C]) (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩) μ
  refine ⟨aeval (Sum.elim C X) μ, fun z => r2 (by rw [← v, z, map_zero]), dg.trans
      ((r1.1.trans (Nat.sub_le _ _)).trans (tensorLiouvilleDef_134 7 0 (PolynomialRingsNs1172.C.abelian_heights_eq_lem_440 (((a (by omega)).pow (a (by omega))).add (.core_arithmetic_eq_lem_126 (by norm_num)))))),
    by_contra fun n => ?_⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := (y2 Ω b).1 ((matrix_linear_le_lem_1950 L _ (fun z => n ((v L _ μ).trans z)) fun r q => by
    rw [← v, ib.eq_zero_of_aeval_eq_zero _ ((v Ω b r).trans (matrix_linear_le_lem_238 r q).2), map_zero]).1 ((y2 L _).2 ⟨x, fun P h => by
      rw [← sum_homogeneousComponent P, map_sum]
      exact Finset.sum_eq_zero fun d _ => (hx _ _ (homogeneousComponent_isHomogeneous d P)).2 (D.hom P h d), x1,
        funext fun t => by cases t <;> rfl⟩))
  exact (MatrixLinearStruct10 D.prime D.hom D.dim).2 (fun t => t.elim (e 0) fun t => t.elim i fun j => e j.succ) z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 (matrix_linear_mem_lem_616 ▸ ib)

theorem rel (al : MatrixLinearNs2554.ArtinGaloisStruct436) {L σ : Type} [Field L] [Algebra ArtinGaloisStruct462 L] [Fintype σ] {x : σ → L} {y : Fin κ → L} {g : ℕ} (h : MatrixLinearNs2412 ArtinGaloisStruct462 g y x) :
    ∃ P : MvPolynomial (Option (σ ⊕ Fin κ)) ArtinGaloisStruct462, P ≠ 0 ∧ P.totalDegree ≤ T 8 (3 * g + 2) ∧
      aeval (fun o : Option (σ ⊕ Fin κ) => o.elim (∑ j, X j * C (x j)) (Sum.elim X (C ∘ y)) : _ → MvPolynomial σ L) P = 0 := by
  obtain ⟨F, _, _, φ, j⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F) (φ : MvPolynomial σ L →ₐ[ArtinGaloisStruct462] F), Function.Injective φ :=
    ⟨FractionRing (MvPolynomial σ L), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _⟩
  have c := h.2.1
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (al ArtinGaloisStruct462 F (σ ⊕ Fin κ) (σ ⊕ σ) (3 * g + 2) (φ ∘ Sum.elim X (C ∘ y)) (φ ∘ Sum.elim X (C ∘ x))
    ⟨(h.1.sumElim_comp (algebraicIndependent_X σ L)).map' j, by rw [Fintype.card_sum, Fintype.card_sum]; omega, by
      rintro (t | t)
      · exact ⟨X none - X (some (inl t)), X_injective.ne (Option.some_ne_none _).symm ∘ sub_eq_zero.1, (totalDegree_sub _ _).trans (by simp), by simp⟩
      · obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h.2.2 t
        refine ⟨rename (Option.map inr) Q, (map_ne_zero_iff _ (rename_injective _ (Option.map_injective inr_injective))).2 witt_subspace_eq_lem_336,
          (totalDegree_rename_le _ _).trans (by omega), ?_⟩
        have := congrArg (φ.comp (IsScalarTower.toAlgHom ArtinGaloisStruct462 L _)) matrix_linear_ne_zero_lem_334
        rw [← AlgHom.comp_apply, comp_aeval, map_zero] at this
        rw [aeval_rename, ← this]
        exact congrArg (aeval · Q) (funext fun o => by cases o <;> rfl)⟩).1
    (Polynomial.X - Polynomial.C (∑ t, X (inl t) * X (inr t))) (φ (∑ j, X j * C (x j))) (by rw [Polynomial.natDegree_X_sub_C]; omega)
    (fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
      any_goals simp
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by simp)))
    ((Polynomial.monic_X_sub_C _).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; simp)
  refine ⟨P, p1, p2, j ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval, map_zero, ← core_arithmetic_ne_zero_lem_70]
  exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)

theorem matrix_linear_eq_of_matrix_lem_4 (gp : IsPolynomialRingsIffPred) (al : MatrixLinearNs2554.ArtinGaloisStruct436) (mvpolyPolySuppDef_90 : CoreArithmeticNs1970.M.PolynomialRingsNs1888) (fr : CoreArithmeticNs1970.M.MvpolyPolyCoeffStruct60) : MatrixLinearNs1244 := fun M κ δ D k G o => by
  obtain ⟨L, _, _, x, e, hx, he, x1, matrix_linear_le_lem_842⟩ := gp M κ δ D k G o
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := rel al matrix_linear_le_lem_842
  replace p2 : P.totalDegree ≤ T 20 k := p2.trans (core_arithmetic_le_lem_6424 (tensorLiouvilleDef_134 2 9 (((Le.core_arithmetic_eq_lem_126 (by norm_num)).mul (.coreArithmeticDef_56 le_rfl)).add (.core_arithmetic_eq_lem_126 (by norm_num))) le_rfl))
  refine ⟨_, le_rfl, e, ?_⟩
  generalize T 20 k = d at p2
  obtain ⟨n, χ, A, c, w, ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩, n1, c1, c2, matrix_linear_eq_lem_12938, c0, hA⟩ := deriv_val_exists_of_mvpoly_poly_lem x matrix_linear_le_lem_842.1 p1 p2 rfl (fun _ => rfl) (fun _ => rfl) core_arithmetic_ne_zero_lem_70
  have IsSumEqZeroPred24 : AlgebraicIndependent ArtinGaloisStruct462 fun j : Fin κ => w j.succ := (funext abelianHeightsDef_260).symm ▸ matrix_linear_le_lem_842.1
  obtain ⟨u, rfl⟩ := (fr ArtinGaloisStruct462 κ d).2.2.1 χ c2
  choose a ha using fun i => (fr ArtinGaloisStruct462 κ d).2.2.1 (A i) (hA i).1
  obtain ⟨α, a1, a2⟩ := supp_exists_of_inj_lem (v := w) (Fin.succ_injective κ) IsSumEqZeroPred24 (s := 0) (fun t h => Fin.exists_succ_eq.2 h) c1.ne_zero matrix_linear_eq_lem_12938
  obtain ⟨μ, m1, log_sum_prod_exists_lem⟩ := ((fr ArtinGaloisStruct462 κ d).2.2.2 u).2.2 α a1
  have v : ∀ R, aeval x (idealSumDef e (fun i => (n i : ArtinGaloisStruct462)) R) = aeval w (polynomialRingsDef_188 R) := fun R => by
    rw [idealSumDef, polynomialRingsDef_188, aeval_bind₁, aeval_bind₁]
    exact congrArg (aeval · R) (funext (Fin.cases (by simp [x1]) (Fin.cases (by simp [polynomial_rings_lt_lem_158]) fun j => by simp [abelianHeightsDef_260])))
  have s : (∑ i, C (n i : ArtinGaloisStruct462) * X i : ArtinGaloisNs1316 M ArtinGaloisStruct462).IsHomogeneous 1 := .sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _
  have h : ∀ {R : ArtinGaloisNs1316 (κ + 1) ArtinGaloisStruct462} {m}, R.IsHomogeneous m → (idealSumDef e (fun i => (n i : ArtinGaloisStruct462)) R).IsHomogeneous (1 * m) := fun r =>
    r.aeval _ (Fin.cases (isHomogeneous_X _ (e 0)) (Fin.cases s fun j => isHomogeneous_X _ (e j.succ)))
  have f := fun i => h ((fr ArtinGaloisStruct462 (κ + 1) d).1 (a i)).1
  refine ⟨n, u, a, μ, n1, ⟨he, c1, fun R m r => ?_, fun i => (hx _ _ (((f i).mul (isHomogeneous_X _ _)).sub ((f _).mul (isHomogeneous_X _ _)))).1 ?_,
    fun z => c0 ?_⟩, m1, (log_sum_prod_exists_lem 0).symm.trans_ne a2, ?_⟩
  · rw [← hx _ _ (h r), v]
    exact ⟨mvpolyPolySuppDef_90 ArtinGaloisStruct462 L κ _ w c1 IsSumEqZeroPred24 matrix_linear_eq_lem_12938 _, fun ⟨q, b⟩ => by rw [b, map_mul, matrix_linear_eq_lem_12938, zero_mul]⟩
  · rw [map_sub, map_mul, map_mul, v, v, ha, ha, (hA _).2, (hA _).2, aeval_X, aeval_X]; ring
  · rwa [← hx _ _ (f _), v, ha, (hA _).2, x1, one_mul] at z
  · rw [← ((fr ArtinGaloisStruct462 κ d).2.2.2 u).2.1 μ m1, show Finsupp.equivFunOnFinite.symm _ = α from Finsupp.ext fun i => (log_sum_prod_exists_lem i).symm]
    exact mem_support_iff.1 a1
end CoreArithmeticNs1970.PolynomialRingsNs1540
