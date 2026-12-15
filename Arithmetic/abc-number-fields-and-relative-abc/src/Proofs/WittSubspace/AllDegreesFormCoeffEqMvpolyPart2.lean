import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

section ConvexMeasureNs280
variable {R : Type} [CommRing R] {r : ℕ}

private lemma coeff_eq_of_mvpoly_poly_lem_254 (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma mvpoly_poly_coeff_eq_zero_lem_36 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma witt_subspace_prop_of_mvpoly_poly_lem_12 {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : MatrixLinearTaylorNs6 m p 0) :
    MatrixLinearTaylorNs6 m (aeval f p) 0 := by
  intro ν hν
  simp only [mvpoly_poly_coeff_eq_zero_lem_36]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have IsPolyCoeffNatDegLePred6 : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [mvpoly_poly_coeff_eq_zero_lem_36] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma mvpoly_poly_prop_lem_24 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma mvpoly_poly_prop_lem_190 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma witt_subspace_eq_of_mvpoly_poly_lem_44 (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def IsMvpolyPolySuppLtPred6 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma supp_coeff_lt_of_mvpoly_poly_lem_4 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (IsMvpolyPolySuppLtPred6 g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [IsMvpolyPolySuppLtPred6, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma tot_deg_lt_of_mvpoly_poly_lem_6 (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (IsMvpolyPolySuppLtPred6 g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end ConvexMeasureNs280

section WittSubspaceNs360
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma finrank_lt_lem_68 : 0 < finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma inf_place_log_le_lem (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_470 (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ finrankExpDef_4 F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_3334⟩ :=
    matrix_linear_eq_lem_11342 F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp core_arithmetic_eq_lem_15176
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := h_eq_hyp_3334 w
  rwa [he] at h

private lemma witt_subspace_prop_of_prime_lem_6 {γ : 𝓞 F} {β : ℝ} (hβ : finrankExpDef_4 F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : finrankExpDef_4 F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (inf_place_le_lem_24 w _) finrank_lt_lem_68.le).trans hβ

private lemma mvpoly_poly_submodule_exists_lem_10 (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : finrankExpDef_4 F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 γ hγ c 0
  refine ⟨t, inf_place_log_le_lem _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (witt_subspace_prop_of_prime_lem_6 hβ w)

private lemma core_arithmetic_exists_lem_1188 (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : finrankExpDef_4 F * house (γ : F) ≤ Real.exp β) (h_le_hyp_6160 : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have h_eq_hyp_3334 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((witt_subspace_prop_of_prime_lem_6 hβ w).trans (Real.exp_le_exp.mpr h_le_hyp_6160))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end WittSubspaceNs360

theorem witt_subspace_eq_lem_1294 : MvpolyPolyExpStruct12 := by
  intro F _ _ r m s i₁ i₂ γ β A hm coeff_ne_zero_of_val_lem hγ h_eq_hyp_5496 matrixLinearDef_1242 hβ h_le_hyp_6160
  choose a₀ P₀ hP₀ using matrixLinearDef_1242
  choose τ hτ using mvpoly_poly_submodule_exists_lem_10 γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := core_arithmetic_exists_lem_1188 γ hγ hβ h_le_hyp_6160 (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    mvpolyPolyMvpolyDef_258 s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else IsMvpolyPolySuppLtPred6 (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => IsMvpolyPolySuppLtPred6 (g i) m (fun c => -τ c)
  have norm_le_lem_540 : ∀ i, MatrixLinearTaylorNs6 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, mvpoly_poly_coeff_eq_zero_lem_36]
  have hg2 : ∀ i, MatrixLinearTaylorNs6 2 (g i) 0 := fun i => witt_subspace_prop_of_mvpoly_poly_lem_12 L' (mvpoly_poly_prop_lem_190 i₁ a) (norm_le_lem_540 i)
  have h_step_hyp_54720 : ∀ i, aeval L (g i) = q i := fun i => witt_subspace_eq_of_mvpoly_poly_lem_44 i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → MatrixLinearTaylorNs6 m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, supp_coeff_lt_of_mvpoly_poly_lem_4,
      mvpoly_poly_coeff_eq_zero_lem_36]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have h_eq_hyp_6100 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := h_eq_hyp_6100
            artin_galois_le_lem_954 := ?_
            inf_place_exp_le_fld := ?_
            tot_deg_lt_fld_2 := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i norm_le_lem_352
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, norm_le_lem_352, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ coeff_ne_zero_of_val_lem.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, tot_deg_lt_of_mvpoly_poly_lem_6 _ (by omega) _⟩
      rw [supp_coeff_lt_of_mvpoly_poly_lem_4]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, supp_coeff_lt_of_mvpoly_poly_lem_4]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := h_eq_hyp_5496 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := witt_subspace_prop_of_mvpoly_poly_lem_12 L (mvpoly_poly_prop_lem_24 i₁ a) (hD i hi)
    have h_eq_hyp_322 : mvpolyPolyMvpolyDef_194 i₁ a h i = mvpolyPolyMvpolyDef_258 s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : mvpolyPolyMvpolyDef_194 i₁ a h i = L i + aeval L (h i) := by
        simp [mvpolyPolyMvpolyDef_194, L]
      rw [e1, map_sub, map_sub, h_step_hyp_54720, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : mvpolyPolyMvpolyDef_258 s (P₀ i + P') = mvpolyPolyMvpolyDef_258 s (P₀ i) + mvpolyPolyMvpolyDef_258 s P' := by
      simp [mvpolyPolyMvpolyDef_258, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [mvpoly_poly_coeff_eq_zero_lem_36] at h0
    rw [e2, h_eq_hyp_322, coeff_sub, coeff_eq_of_mvpoly_poly_lem_254, coeff_eq_of_mvpoly_poly_lem_254, hP' ν hν, h0, sub_zero]

theorem witt_subspace_eq_lem_1316 : MvpolyPolyExpStruct12 := witt_subspace_eq_lem_1294

end Arithmetic2.AllDegreesForm

end

noncomputable section
namespace Arithmetic2.AllDegreesForm
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def polynomial_rings_eq_lem_76 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma coeff_deg_eq_zero_of_mvpoly_poly_lem_4 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ polynomial_rings_eq_lem_76 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma matrix_linear_iff_of_mvpoly_poly_lem_24 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    MatrixLinearTaylorNs6 m p q ↔ p - q ∈ polynomial_rings_eq_lem_76 R r m := by
  simp only [MatrixLinearTaylorNs6, coeff_deg_eq_zero_of_mvpoly_poly_lem_4, coeff_sub, sub_eq_zero]

private lemma mvpoly_poly_le_lem_254 {k l : ℕ} (artin_galois_exists_lem_838 : k ≤ l) : polynomial_rings_eq_lem_76 R r l ≤ polynomial_rings_eq_lem_76 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ artin_galois_exists_lem_838)

private lemma mvpoly_poly_mem_lem_42 (p : MvPolynomial (Fin r) R) : p ∈ polynomial_rings_eq_lem_76 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_94 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ polynomial_rings_eq_lem_76 R r k) (hq : q ∈ polynomial_rings_eq_lem_76 R r l) : p * q ∈ polynomial_rings_eq_lem_76 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma mvpoly_poly_eq_zero_lem_192 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ polynomial_rings_eq_lem_76 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma artin_galois_eq_zero_of_mvpoly_poly_lem_104 {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_248 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r k)
    (n : ℕ) : p ^ n ∈ polynomial_rings_eq_lem_76 R r (n * k) := by
  induction n with
  | zero => simpa using mvpoly_poly_mem_lem_42 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_mem_of_mvpoly_poly_lem_94 ih hp

private lemma sum_prod_mem_of_mvpoly_poly_lem_34 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ polynomial_rings_eq_lem_76 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_mem_lem_42 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := polynomial_rings_mem_of_mvpoly_poly_lem_248 (hA j) (d j)
    rw [mul_one] at h
    exact polynomial_rings_mem_of_mvpoly_poly_lem_94 h ih

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_152 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ polynomial_rings_eq_lem_76 R r k) : bind₁ A p ∈ polynomial_rings_eq_lem_76 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (mvpoly_poly_le_lem_254 ?_ (sum_prod_mem_of_mvpoly_poly_lem_34 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_166 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ polynomial_rings_eq_lem_76 R r 1) (hx : x ∈ polynomial_rings_eq_lem_76 R r 1) (hax : a - x ∈ polynomial_rings_eq_lem_76 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ polynomial_rings_eq_lem_76 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 hax (polynomial_rings_mem_of_mvpoly_poly_lem_248 ha n)))
      (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 hx ih)) <;> omega

private lemma sum_prod_mem_of_mvpoly_poly_lem_26 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ polynomial_rings_eq_lem_76 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := polynomial_rings_mem_of_mvpoly_poly_lem_166 (hA j) (mvpoly_poly_eq_zero_lem_192 j) (h_log_hyp_334 j) (d j)
    have h2 := polynomial_rings_mem_of_mvpoly_poly_lem_248 (mvpoly_poly_eq_zero_lem_192 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 h1 (sum_prod_mem_of_mvpoly_poly_lem_34 hA s d)))
      (mvpoly_poly_le_lem_254 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_94 h2 ih)) <;> omega

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_246 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r k) :
    bind₁ A p - p ∈ polynomial_rings_eq_lem_76 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (mvpoly_poly_le_lem_254 ?_ (sum_prod_mem_of_mvpoly_poly_lem_26 hA h_log_hyp_334 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_70 {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def defect (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_442 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    defect A p = p - bind₁ A p := rfl

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_92 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ polynomial_rings_eq_lem_76 R r k) (n : ℕ) :
    (defect A ^ n) p ∈ polynomial_rings_eq_lem_76 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, polynomial_rings_eq_of_mvpoly_poly_lem_442, ← neg_sub, ← add_assoc]
    exact neg_mem (polynomial_rings_mem_of_mvpoly_poly_lem_246 hA h_log_hyp_334 ih)

private def wittSubspaceDef_926 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, defect A ^ n) (X i)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_22 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (i : Fin r) : wittSubspaceDef_926 A m i ∈ polynomial_rings_eq_lem_76 R r 1 := by
  rw [wittSubspaceDef_926, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    mvpoly_poly_le_lem_254 (by omega) (polynomial_rings_mem_of_mvpoly_poly_lem_92 hA h_log_hyp_334 (mvpoly_poly_eq_zero_lem_192 i) n)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_46 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (wittSubspaceDef_926 A m i) - X i ∈ polynomial_rings_eq_lem_76 R r m := by
  have key := mul_neg_geom_sum (defect A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - defect A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [wittSubspaceDef_926, h, sub_sub_cancel_left]
  simpa using neg_mem (polynomial_rings_mem_of_mvpoly_poly_lem_92 hA h_log_hyp_334 (mvpoly_poly_mem_lem_42 (X i)) m)

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_134 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (wittSubspaceDef_926 A m) y) - y ∈ polynomial_rings_eq_lem_76 R r m := by
  have h := polynomial_rings_mem_of_mvpoly_poly_lem_70 (A := fun i => bind₁ A (wittSubspaceDef_926 A m i)) (B := X)
    (polynomial_rings_mem_of_mvpoly_poly_lem_46 hA h_log_hyp_334 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_74 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ polynomial_rings_eq_lem_76 R r m) : x ∈ polynomial_rings_eq_lem_76 R r m := by
  suffices ∀ k ≤ m, x ∈ polynomial_rings_eq_lem_76 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mvpoly_poly_mem_lem_42 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (mvpoly_poly_le_lem_254 hk hx)
      (polynomial_rings_mem_of_mvpoly_poly_lem_246 hA h_log_hyp_334 (ih (by omega)))

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_218 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ polynomial_rings_eq_lem_76 R r 1) (h_log_hyp_334 : ∀ j, A j - X j ∈ polynomial_rings_eq_lem_76 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (wittSubspaceDef_926 A m) (bind₁ A y) - y ∈ polynomial_rings_eq_lem_76 R r m := by
  refine polynomial_rings_mem_of_mvpoly_poly_lem_74 hA h_log_hyp_334 ?_
  rw [map_sub]
  exact polynomial_rings_mem_of_mvpoly_poly_lem_134 hA h_log_hyp_334 m (bind₁ A y)

private def wittSubspaceDef_454 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_480 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (wittSubspaceDef_454 i₁ a) (bind₁ (wittSubspaceDef_454 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (wittSubspaceDef_454 i₁ a) (wittSubspaceDef_454 i₁ (-a) i)) = X := by
    funext i
    simp only [wittSubspaceDef_454, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma polynomial_rings_mem_lem_518 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    wittSubspaceDef_454 i₁ a j ∈ polynomial_rings_eq_lem_76 R r 1 :=
  Ideal.sub_mem _ (mvpoly_poly_eq_zero_lem_192 j) (Ideal.mul_mem_left _ _ (mvpoly_poly_eq_zero_lem_192 i₁))

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1184 (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvpolyPolyMvpolyDef_194 i₁ a h) η = bind₁ (wittSubspaceDef_454 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem mvpoly_poly_eq_lem_498 : MvpolyPolyStruct324 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ polynomial_rings_eq_lem_76 R r 2 := fun i => by simpa using matrix_linear_iff_of_mvpoly_poly_lem_24.1 (hh i)
  have h_mem_hyp_3392 : ∀ i, F i - X i ∈ polynomial_rings_eq_lem_76 R r 2 := fun i => by simpa [hF] using h2 i
  have val_fld_1424 : ∀ i, F i ∈ polynomial_rings_eq_lem_76 R r 1 := fun i =>
    Ideal.add_mem _ (mvpoly_poly_eq_zero_lem_192 i) (mvpoly_poly_le_lem_254 (by omega) (h2 i))
  have hΨ := polynomial_rings_mem_of_mvpoly_poly_lem_22 val_fld_1424 h_mem_hyp_3392 m
  refine ⟨fun i => bind₁ (wittSubspaceDef_926 F m) (wittSubspaceDef_454 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact artin_galois_eq_zero_of_mvpoly_poly_lem_104 (polynomial_rings_mem_of_mvpoly_poly_lem_152 hΨ (polynomial_rings_mem_lem_518 i₁ (-a) i))
  · exact artin_galois_eq_zero_of_mvpoly_poly_lem_104 (polynomial_rings_mem_of_mvpoly_poly_lem_152 (polynomial_rings_mem_lem_518 i₁ a) (val_fld_1424 i))
  · have e := polynomial_rings_eq_of_mvpoly_poly_lem_480 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [matrix_linear_iff_of_mvpoly_poly_lem_24, polynomial_rings_eq_of_mvpoly_poly_lem_1184, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_218 val_fld_1424 h_mem_hyp_3392 m η
  · have key := polynomial_rings_mem_of_mvpoly_poly_lem_152 (polynomial_rings_mem_lem_518 i₁ a)
      (polynomial_rings_mem_of_mvpoly_poly_lem_134 val_fld_1424 h_mem_hyp_3392 m (bind₁ (wittSubspaceDef_454 i₁ (-a)) η))
    rw [map_sub, polynomial_rings_eq_of_mvpoly_poly_lem_480 ha] at key
    rw [matrix_linear_iff_of_mvpoly_poly_lem_24, polynomial_rings_eq_of_mvpoly_poly_lem_1184, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end Arithmetic2.AllDegreesForm

end
