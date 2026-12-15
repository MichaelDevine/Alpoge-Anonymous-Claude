module
public import Proofs.WittSubspace.MatrixLinearNs12MvpolyPolySupp

public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open UpperHalfPlane ModularForm EisensteinSeries ModularFormClass MvPolynomial Filter Function
  CongruenceSubgroup
open scoped MatrixGroups Manifold

namespace PolynomialRingsNs1840

private noncomputable def combinatorics_graph_exists_lem_66 (N : ℕ) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | Periodic (f ∘ ofComplex) N ∧ MDiff f ∧ IsBoundedAtImInfty f}
  mul_mem' := fun {_ _} hf hg => ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩
  add_mem' := fun {_ _} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  algebraMap_mem' c := ⟨fun _ => rfl, mdifferentiable_const, atImInfty.const_boundedAtFilter c⟩

private lemma polynomial_rings_prop_lem_4 {N : ℕ} (hN : 1 ≤ N) {f : ℍ → ℂ} (hf : f ∈ combinatorics_graph_exists_lem_66 N) :
    AnalyticAt ℂ (cuspFunction N f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hN) hf.1 hf.2.1 hf.2.2

private noncomputable def polynomialRingsDef_54 (N : ℕ) (hN : 1 ≤ N) : combinatorics_graph_exists_lem_66 N →ₐ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion N f
  map_one' := qExpansion_one _
  map_mul' f g := qExpansion_mul (polynomial_rings_prop_lem_4 hN f.2) (polynomial_rings_prop_lem_4 hN g.2)
  map_zero' := qExpansion_zero _
  map_add' f g := qExpansion_add (polynomial_rings_prop_lem_4 hN f.2) (polynomial_rings_prop_lem_4 hN g.2)
  commutes' c := by
    have h : ((algebraMap ℂ (combinatorics_graph_exists_lem_66 N) c : combinatorics_graph_exists_lem_66 N) : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
      ext; simp
    rw [h, qExpansion_smul (polynomial_rings_prop_lem_4 hN (combinatorics_graph_exists_lem_66 N).one_mem), qExpansion_one,
      Algebra.algebraMap_eq_smul_one]

private lemma mvpoly_poly_exists_lem_72 {N : ℕ} {J : Type} (G : J → combinatorics_graph_exists_lem_66 N) (R : MvPolynomial J ℂ) :
    ((aeval G R : combinatorics_graph_exists_lem_66 N) : ℍ → ℂ) = aeval (fun j => (G j : ℍ → ℂ)) R :=
  comp_aeval_apply G (combinatorics_graph_exists_lem_66 N).val R

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_702 {N : ℕ} (hN : 1 ≤ N) {J : Type} (G : J → combinatorics_graph_exists_lem_66 N)
    (R : MvPolynomial J ℂ) :
    qExpansion N ((aeval G R : combinatorics_graph_exists_lem_66 N) : ℍ → ℂ) = aeval (fun j => qExpansion N (G j : ℍ → ℂ)) R :=
  comp_aeval_apply G (polynomialRingsDef_54 N hN) R

private lemma mvpoly_poly_eq_lem_6 {J : Type} (σ : ℂ →+* ℂ) (a : J → PowerSeries ℂ) (R : MvPolynomial J ℂ) :
    PowerSeries.map σ (aeval a R) = aeval (fun j => PowerSeries.map σ (a j)) (R.map σ) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_180 {N : ℕ} (hN : 1 ≤ N) {J : Type} (G : J → combinatorics_graph_exists_lem_66 N)
    (σ : ℂ →+* ℂ) (f : J → J)
    (hG : ∀ j, qExpansion N (G (f j) : ℍ → ℂ) = PowerSeries.map σ (qExpansion N (G j : ℍ → ℂ)))
    (R : MvPolynomial J ℂ) (hR : aeval (fun j => (G j : ℍ → ℂ)) R = 0) :
    aeval (fun j => (G j : ℍ → ℂ)) (rename f (R.map σ)) = 0 := by
  have hF : qExpansion N ((aeval G (rename f (R.map σ)) : combinatorics_graph_exists_lem_66 N) : ℍ → ℂ) = 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_702 hN, aeval_rename]
    simp only [comp_def, hG]
    rw [← mvpoly_poly_eq_lem_6, ← polynomial_rings_eq_of_mvpoly_poly_lem_702 hN, mvpoly_poly_exists_lem_72, hR, qExpansion_zero, map_zero]
  rw [← mvpoly_poly_exists_lem_72]
  have hmem := (aeval G (rename f (R.map σ))).2
  exact (UpperHalfPlane.qExpansion_eq_zero_iff (by exact_mod_cast hN) hmem.1 hmem.2.1 hmem.2.2).1 hF

private lemma polynomial_rings_mem_lem_156 (N : ℕ) {w : ℤ} (f : ModularForm 𝒮ℒ w) : (f : ℍ → ℂ) ∈ combinatorics_graph_exists_lem_66 N :=
  ⟨by simpa using (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL).nat_mul N, holo f,
    bdd_at_infty f⟩

private lemma polynomial_rings_mem_lem_216 (N : ℕ) :
    (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [AddSubgroup.mem_zmultiples]

private lemma polynomial_rings_mem_lem_122 {N : ℕ} (hN : 1 ≤ N) {w : ℤ} (f : ModularForm (Gamma N) w) :
    (f : ℍ → ℂ) ∈ combinatorics_graph_exists_lem_66 N := by
  have : Fact (IsCusp OnePoint.infty (Gamma N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma N : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods (by exact_mod_cast hN)
      (polynomial_rings_mem_lem_216 N)⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f (polynomial_rings_mem_lem_216 N), holo f, bdd_at_infty f⟩

private lemma coeff_dvd_lem_6 {N : ℕ} (hN : 1 ≤ N) {w : ℤ} (f : ModularForm 𝒮ℒ w)
    (m : ℕ) : (qExpansion N f).coeff m = if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem := polynomial_rings_mem_lem_156 N f
  refine (UpperHalfPlane.qExpansion_coeff_unique (f := f) (c := fun m => if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0)
    hN' (polynomial_rings_prop_lem_4 hN hmem) (fun τ => ?_) m).symm
  have hq : Periodic.qParam N (τ : ℂ) ^ N = Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have val_fld_4070 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    field_simp
  have h1 := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL τ
  rw [← (show Injective (fun n : ℕ => N * n) from fun a b h => Nat.eq_of_mul_eq_mul_left hN h).hasSum_iff]
  · convert h1 using 1
    ext n
    simp [Nat.mul_div_cancel_left n (show 0 < N by omega), pow_mul, hq]
  · intro m hm
    have : ¬ N ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [this]

private lemma coeff_eq_lem_870 {k : ℕ} (hk : 3 ≤ k) (polynomial_rings_eq_lem_5740 : Even k) (m : ℕ) :
    ∃ r : ℚ, (qExpansion 1 (E hk)).coeff m = r := by
  rw [E_qExpansion_coeff hk polynomial_rings_eq_lem_5740 m]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m), by push_cast; ring⟩

private lemma polynomial_rings_eq_lem_2988 {N : ℕ} (hN : 1 ≤ N) (σ : ℂ →+* ℂ) {k : ℕ} (hk : 3 ≤ k) (polynomial_rings_eq_lem_5740 : Even k) :
    PowerSeries.map σ (qExpansion N (E hk)) = qExpansion N (E hk) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_dvd_lem_6 hN]
  split_ifs
  · obtain ⟨r, hr⟩ := coeff_eq_lem_870 hk polynomial_rings_eq_lem_5740 (m / N)
    rw [hr, map_ratCast]
  · exact map_zero σ

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_530 {J : Type} (w : J → ℕ) (G : J → ℍ → ℂ) (S : MvPolynomial J ℂ) (τ : ℍ)
    (μ : ℂ) : aeval (fun j (x : ℍ × ℂ) => x.2 ^ w j * G j x.1) S (τ, μ) =
      aeval G (aeval (fun j => C (μ ^ w j) * X j) S) τ := by
  induction S using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_474 {J : Type} (w : J → ℕ) (f : J → J) (hf : ∀ j, w (f j) = w j)
    (σ : ℂ ≃+* ℂ) (μ : ℂ) (S : MvPolynomial J ℂ) :
    aeval (fun j => C (μ ^ w j) * X j) (rename f (S.map (σ : ℂ →+* ℂ))) =
      rename f ((aeval (fun j => C (σ.symm μ ^ w j) * X j) S).map (σ : ℂ →+* ℂ)) := by
  induction S using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.map_C, rename_C, aeval_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp only [map_mul, map_pow, MvPolynomial.map_X, rename_X, aeval_X, MvPolynomial.map_C, rename_C,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, hf]

end PolynomialRingsNs1840

open PolynomialRingsNs1840 in
theorem polynomial_rings_eq_lem_5988 : PolynomialRingsNs1840 := by
  intro N ι _ k g σ u hN hk hσ P hP
  let w : ι ⊕ Fin 2 → ℕ := Sum.elim k ![4, 6]
  let G : ι ⊕ Fin 2 → combinatorics_graph_exists_lem_66 N := Sum.elim (fun i => ⟨g i, polynomial_rings_mem_lem_122 hN (g i)⟩)
    ![⟨E₄, polynomial_rings_mem_lem_156 N E₄⟩, ⟨E₆, polynomial_rings_mem_lem_156 N E₆⟩]
  have hgen : wittSubspaceDef_52 k (fun i => g i) = fun j x => x.2 ^ w j * (G j : ℍ → ℂ) x.1 := by
    funext j x
    rcases j with i | t
    · rfl
    · fin_cases t <;> rfl
  have hw : ∀ j, w (Sum.map u id j) = w j := by
    rintro (i | t) <;> simp [w, hk]
  have hG : ∀ j, qExpansion N (G (Sum.map u id j) : ℍ → ℂ) =
      PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N (G j : ℍ → ℂ)) := by
    rintro (i | t)
    · ext m
      simp [G, hσ]
    · fin_cases t
      · exact (polynomial_rings_eq_lem_2988 hN _ (by norm_num) (by decide)).symm
      · exact (polynomial_rings_eq_lem_2988 hN _ (by norm_num) (by decide)).symm
  rw [hgen] at hP ⊢
  funext ⟨τ, μ⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_530, polynomial_rings_eq_of_mvpoly_poly_lem_474 w _ hw]
  have hR : aeval (fun j => (G j : ℍ → ℂ)) (aeval (fun j => C (σ.symm μ ^ w j) * X j) P) = 0 := by
    funext τ'
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_530, hP]
    rfl
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_180 hN G _ _ hG _ hR]
  rfl

end Arithmetic2.Variants.MatrixLinearNs12
