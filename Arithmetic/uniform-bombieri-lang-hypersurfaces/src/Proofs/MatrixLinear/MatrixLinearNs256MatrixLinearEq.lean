import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.PolynomialRings.MatrixLinearNs256PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs256
open MvPolynomial PolynomialRingsNs
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem matrix_linear_eq_of_mvpoly_poly_lem_108 {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : UniformPoints2.Le k y g F G) (h' : UniformPoints2.Le k y g' G H) : UniformPoints2.Le k y (g + g') F H := by
  obtain ⟨φ, schemesCurvesDef_408, h⟩ := h
  obtain ⟨ψ, polynomial_rings_eq_lem_1186, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero polynomial_rings_eq_lem_1186 schemesCurvesDef_408, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (mvpolyPolySuppDef_90 O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem matrix_linear_eq_of_mvpoly_poly_lem_30 (matrix_linear_mem_lem_1406 : UniformPoints2.MvpolyPolyStruct196) {F G : MvPolynomial τ K} (h : F ∣ G) (MatrixLinearNs1222 : G ≠ 0) (g : ℕ) : UniformPoints2.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul MatrixLinearNs1222)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [matrix_linear_mem_lem_1406, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem matrix_linear_eq_lem_10438 (norm_sum_exists_of_card_lem : ArtinGaloisNs928.IsDiffContNormExistsPred) (sym : UniformPoints2.IsMvpolyPolyAbsExistsPred12) (prod_mem_of_submodule_lem_12 : UniformPoints2.IsMvpolyPolyExistsPred266) (core_arithmetic_eq_lem_22818 : UniformPoints2.IsMvpolyPolyCoeffIffPred4) (artin_galois_eq_lem_2774 : UniformPoints2.IsMvpolyPolyNePred4) (matrix_linear_mem_lem_1406 : UniformPoints2.MvpolyPolyStruct196) : UniformPoints2.IsMvpolyPolySumExistsPred18 := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', core_arithmetic_eq_lem_15176, hv', hw⟩
  have prod_mem_of_submodule_lem_12 := prod_mem_of_submodule_lem_12 k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : PolynomialRingsNs64 k y n F) : F ≠ 0 := (core_arithmetic_eq_lem_22818 k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := artin_galois_eq_lem_2774 k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := norm_sum_exists_of_card_lem k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have polynomial_rings_eq_lem_4284 (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let ArtinGaloisNs636 (w : Place k E) (T : κ → k) : Prop := MatrixLinearNs1510 w α' T ∧ PolynomialRingsNs64 k y δ (F T)
  have tac_step_4 (w) (t) (h : MatrixLinearNs1510 w α t) : ArtinGaloisNs636 w (p t) := ⟨fun l => by
    convert Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], polynomial_rings_eq_lem_4284 t ▸ hX t (hw w t h)⟩
  have schemes_curves_prop_lem_1272 : {w | ¬ ∃ T, ArtinGaloisNs636 w T}.Finite := (abs_exists_lem_534 α).subset fun w h ⟨t, ht⟩ => h ⟨_, tac_step_4 w t ht⟩
  have artinGaloisDef_144 (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have MatrixLinearNs2180 {w T} (h : ArtinGaloisNs636 w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : ArtinGaloisNs636 w T) (h' : t ≠ 0 ∧ ∃ e : E, MatrixLinearNs1510 w (e • α') t) : PolynomialRingsNs64 k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := polynomial_rings_exists_lem_824 h.1 he (MatrixLinearNs2180 h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, PolynomialRingsNs64 k y δ (G i)) : PolynomialRingsNs64 k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have abs_lt_lem_58 {G : MvPolynomial τ K} (h : PolynomialRingsNs64 k y δ G) (n : ℕ) : PolynomialRingsNs64 k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => MatrixLinearNs2180 (tac_step_4 v x core_arithmetic_eq_lem_15176) (funext fun l => polynomial_rings_eq_lem_930 ((tac_step_4 v x core_arithmetic_eq_lem_15176).1 l) (by simp [e]))
  generalize ArtinGaloisNs928.genus k E = g at r1 r2
  have det_eq_lem_278 {P S} (hP : ArtinGaloisNs636 P S) {Z : Finset (Place k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : Place k E → κ → k} (hT : ∀ w ∈ Z, ArtinGaloisNs636 w (T w)) :
      UniformPoints2.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 matrix_linear_eq_lem_9940 using hR
    have matrix_linear_eq_lem_662 (c : k) : matrix_linear_eq_of_mvpoly_poly_lem_4 (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (mvpoly_poly_eq_lem_1630 β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have matrix_linear_eq_lem_8308 (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => artinGaloisDef_144 _ (matrix_linear_eq_lem_9940 c i).1
    obtain ⟨m, B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := prod_mem_of_submodule_lem_12 _ fun c => matrix_linear_eq_lem_662 c ▸ matrix_linear_eq_lem_8308 c
    simp only [matrix_linear_eq_lem_662] at polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    have fb (c) (i) : (u c i).ArtinGaloisNs3068 (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have polynomial_rings_exists_lem_690 : ∀ᶠ c in cofinite, ∀ i, ∃ T, ArtinGaloisNs636 (u c i) T := by
      refine (schemes_curves_prop_lem_1272.biUnion (t := fun w => {c | w.ArtinGaloisNs3068 (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => polynomial_rings_eq_lem_930 h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, core_arithmetic_le_lem_4402, val_fld_2500⟩ := (polynomial_rings_eq_lem_3516.and polynomial_rings_exists_lem_690).exists
    have val_fld_2352 := ((d2 _ _ _ core_arithmetic_le_lem_4402).2 _ _ (dp Finset.univ _ fun i _ => (val_fld_2500 i).elim fun _ h => (key h (matrix_linear_eq_lem_9940 c i)).1) (matrix_linear_eq_of_mvpoly_poly_lem_30 matrix_linear_mem_lem_1406 dvd_rfl (matrix_linear_eq_lem_8308 c) 0)).1
    have linear_recurrence_eq_lem_476 (i) := key (matrix_linear_eq_lem_12938 _ (fb 0 i) ▸ hP : ArtinGaloisNs636 (u 0 i) S) (matrix_linear_eq_lem_9940 0 i)
    have h_eq_hyp_6982 := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (linear_recurrence_eq_lem_476 i).1)).2 _ _ mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406 0)).2
    rw [Nat.sub_eq_zero_of_le val_fld_2352] at h_eq_hyp_6982
    choose j hj using fun w : Z => (e2 1).ge (combinatoricsGraphDef_634 w w.2)
    have matrix_eq_lem_2552 : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : ArtinGaloisNs636 (u 1 (j w)) (T w)) (matrix_linear_eq_lem_9940 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) matrix_eq_lem_2552.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (linear_recurrence_eq_lem_476 i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact matrix_linear_eq_of_mvpoly_poly_lem_108 (g := 0) (g' := 0) (matrix_linear_eq_of_mvpoly_poly_lem_108 (g := 0) (g' := 0) (matrix_linear_eq_of_mvpoly_poly_lem_108 (g := 0) (g' := 0) (matrix_linear_eq_of_mvpoly_poly_lem_30 matrix_linear_mem_lem_1406 v1 (matrix_linear_eq_lem_8308 1) 0) (polynomial_rings_eq_lem_4406 1)) h_eq_hyp_6982) (matrix_linear_eq_of_mvpoly_poly_lem_30 matrix_linear_mem_lem_1406 v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | ConvexMeasureNs1902
  · exact matrix_linear_eq_of_mvpoly_poly_lem_30 matrix_linear_mem_lem_1406 (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => polynomial_rings_exists_lem_92 h.1.1
  obtain ⟨Z, matrix_linear_mem_lem_1776, rfl⟩ := ((schemes_curves_prop_lem_1272.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have matrix_linear_ne_zero_lem_38 (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, ArtinGaloisNs636 w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using matrix_linear_mem_lem_1776 h
  choose! T hT using fun w h => (matrix_linear_ne_zero_lem_38 w h).2.2
  have ne := Finset.card_pos.1 ConvexMeasureNs1902
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := tac_step_4 v x core_arithmetic_eq_lem_15176
  have g2 := tac_step_4 v' x' hv'
  have l {P S} (h : ArtinGaloisNs636 P S) : UniformPoints2.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := matrix_linear_eq_of_mvpoly_poly_lem_30 matrix_linear_mem_lem_1406 (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← polynomial_rings_eq_lem_4284, ← polynomial_rings_eq_lem_4284]
  exact matrix_linear_eq_of_mvpoly_poly_lem_108 (matrix_linear_eq_of_mvpoly_poly_lem_108 (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (abs_lt_lem_58 g2.2 _) (det_eq_lem_278 g2 ne (fun h => (matrix_linear_ne_zero_lem_38 _ h).1 rfl) hT)).2))
    (matrix_linear_eq_of_mvpoly_poly_lem_108 (det_eq_lem_278 g1 ne (fun h => (matrix_linear_ne_zero_lem_38 _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (abs_lt_lem_58 g1.2 _)).2 _ _ (abs_lt_lem_58 g1.2 _) (l g1)).2))

end UniformPoints2.MatrixLinearNs256
