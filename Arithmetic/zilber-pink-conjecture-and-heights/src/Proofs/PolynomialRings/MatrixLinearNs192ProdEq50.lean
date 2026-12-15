import Proofs.PolynomialRings.MatrixLinearNs192PolynomialRings872

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] OptimalSubvarieties.co CoreArithmeticNs1418.E
variable (tac_step_4 : CoreArithmeticNs2920) (matrixLinearDef_936 : F.MvpolyPolyIdealStruct104) (p1 : CurveReduction.PolynomialRingsNs244) {j M M' R v : ℕ} (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R) (hM : 0 < M') (coreArithmeticDef_2492 : DetStruct g r M' (IsCoreArithmeticIffPred24 g M'))
  (eq : MatrixLinearNs2038 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → tensorLiouvilleDef_74 (g * j) (r * j) M' → tensorLiouvilleDef_74 g r M'}
  (hπ : ∀ p : Fin j → ArtinGaloisNs1088 (g + r), (∀ i, p i ∈ absDef_574 g r) →
    matrixLinearDef_486 j p ∈ absDef_574 (g * j) (r * j) ∧ ∀ k, co M' (matrixLinearDef_486 j p) k = ∏ i, co M' (p i) (π i k))
  {ι : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : tensorLiouvilleDef_74 g r M} {I : Fin v → tensorLiouvilleDef_74 g r M}
include hπ in
theorem prod_eq_lem_50 {p : Fin j → ArtinGaloisNs1088 (g + r)} {c : tensorLiouvilleDef_74 g r M'} (hp : ∀ i, p i ∈ absDef_574 g r ∧ co M' (p i) c ≠ 0) :
    co M' (matrixLinearDef_486 j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.linear_recurrence_le_lem (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem card_le_of_mvpoly_poly_lem_30 (p1 : CurveReduction.PolynomialRingsNs244) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : MatrixLinearNs1270 f Z (2 ^ Z)) : MatrixLinearNs2108 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include tac_step_4 matrixLinearDef_936 p1 h_le_hyp_9428 hM coreArithmeticDef_2492 eq c0 hπ hι
theorem matrix_linear_eq_of_matrix_lem_4 (al : ∀ T ∈ absDef_574 g r, IsComplexAnalyticEqPred292 F.AlgebraicNumbers (co M T) (co M' T)) {e w : ℕ} {f : tensorLiouvilleDef_74 g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, ArtinGaloisNs40 e (f c)) (t : tensorLiouvilleDef_74 g r M → ℂ) (hw : Fintype.card (tensorLiouvilleDef_74 g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (tensorLiouvilleDef_74 g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (matrix_linear_eq_lem_12938 : 1 + (v + 1) * e ≤ R) (combinatoricsGraphDef_634 : 1 + j ≤ R)
    {p : Fin j → ArtinGaloisNs1088 (g + r)} (hp : ∀ i, p i ∈ absDef_574 g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.linear_recurrence_le_lem (co M) c₀ (p i) c) fun l => F.linear_recurrence_le_lem (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.linear_recurrence_le_lem (co M) c₀ (p i) (I l)) ≠ 0) :
    matrixLinearDef_486 j p ∈ matrixDef_674 (g * j) (r * j) M' w (E 2 R) := by
  classical
  have IsMvpolyPolyCoeffNeZeroPred : ∀ T k, F.linear_recurrence_le_lem (co M) c₀ T k = F.linear_recurrence_le_lem (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.linear_recurrence_le_lem, hι]
  have hp' : ∀ i, p i ∈ absDef_574 g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => sum_prod_eq_of_mvpoly_poly_lem_6 (d1 c)
  simp only [d2, ha, IsMvpolyPolyCoeffNeZeroPred] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.linear_recurrence_le_lem (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have IsTensorLiouvilleLePred := artin_galois_eq_lem_8974 (K := F.AlgebraicNumbers) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : sum_eq_lem_12 F.AlgebraicNumbers (Set.range t ∪ Set.range u) = K at IsTensorLiouvilleLePred
  have h_mvpoly_poly_hyp_122 : IsAlgClosed K := hK ▸ inferInstance
  have schemesCurvesDef_850 : ∀ c, t c ∈ K := fun c => hK ▸ artin_galois_le_lem_1874 (Or.inl ⟨c, rfl⟩)
  have IsMatrixCardIffPred : ∀ c, u c ∈ K := fun c => hK ▸ artin_galois_le_lem_1874 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 IsTensorLiouvilleLePred).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases mvpoly_poly_log_height_le_lem_8 tac_step_4 matrixLinearDef_936 h_le_hyp_9428 hM coreArithmeticDef_2492 eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (tensorLiouvilleDef_74 g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (tensorLiouvilleDef_74 g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, linear_recurrence_eq_lem_228⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := mvpoly_poly_exists_lem_194 (f := rename (Sum.elim Empty.elim id) F) (fun z => linear_recurrence_eq_lem_228 (by rw [← ev, z, map_zero]))
      (card_le_of_mvpoly_poly_lem_30 p1 fun x ρ core_arithmetic_le_lem_1694 y2 => by rw [ev]; exact f1 _ ρ core_arithmetic_le_lem_1694 (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (artin_galois_mem_lem_1392 (polynomial_rings_prop_lem_872 (MatrixLinearNs1980.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (MatrixLinearNs1980.polynomialRingsDef_42 _).mul (MatrixLinearNs1980.polynomialRingsDef_42 _))
        IsMatrixCardIffPred (t := x) ((sum_prod_le_of_norm_lem _ _).trans ((ev _).trans f2)) fun y => z ((sum_prod_le_of_norm_lem _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [prod_eq_lem_50 hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : sum_eq_lem_12 K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.linear_recurrence_le_lem (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have galoisPrimeDef_2 : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ artin_galois_le_lem_1874 ⟨.inl o, rfl⟩
  have derivDef_122 : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine artin_galois_mem_lem_1392 (polynomial_rings_prop_lem_872 (MatrixLinearNs1980.core_arithmetic_prop_lem_8 Finset.univ fun m => (MatrixLinearNs1980.const (bL (some (c, m)))).mul
      (MatrixLinearNs1980.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun o => mvpoly_poly_tot_deg_exists_lem_4 (MatrixLinearNs1980.polynomialRingsDef_42 o) (m o))) (x := fun l => F.linear_recurrence_le_lem (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ artin_galois_le_lem_1874 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (SmoothHypersurfaces.core_arithmetic_prop_lem_8 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inl (some (c, m))))).mul
        (ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun o : Option (Fin v) => (ArtinGaloisNs1654.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact ArtinGaloisNs1654.polynomialRingsDef_42 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using matrix_linear_eq_lem_12938)) (by simpa using c2))
      simp only [matrix_linear_le_lem_32, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (MatrixLinearNs1980.core_arithmetic_prop_lem_8 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (MatrixLinearNs1980.polynomialRingsDef_42 (Sum.inr (Sum.inl (some (c, m))))).mul
        (MatrixLinearNs1980.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun o : Option (Fin v) => mvpoly_poly_tot_deg_exists_lem_4 (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [MatrixLinearNs1980.const (schemesCurvesDef_850 c), MatrixLinearNs1980.polynomialRingsDef_42 _]) (m o)))
      simp only [matrix_linear_le_lem_32, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (SmoothHypersurfaces.core_arithmetic_prop_lem_12 ((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inl (Sum.inr l))).mono (by omega)) (((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inl none))).mul
        (ArtinGaloisNs1654.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i => ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using combinatoricsGraphDef_634)) (by omega))
    simp only [matrix_linear_le_lem_32, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => artin_galois_mem_lem_1392 (artin_galois_le_lem_2018 (matrix_linear_ne_zero_lem_408 (artin_galois_le_lem_1376 L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (derivDef_122 i _) (derivDef_122 i _)
  rw [← hL] at mem
  have := card_le_of_matrix_lem_2 h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (tensorLiouvilleDef_74 g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end OptimalSubvarieties.MatrixLinearNs192
