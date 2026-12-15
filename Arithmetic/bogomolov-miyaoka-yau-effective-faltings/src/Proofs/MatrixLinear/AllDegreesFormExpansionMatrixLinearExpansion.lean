import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField MvPolynomial

private def MatrixLinearExpansionNs {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem MatrixLinearExpansionNs.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : MatrixLinearExpansionNs m d x y) (h' : MatrixLinearExpansionNs m e x' y') : MatrixLinearExpansionNs m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem MatrixLinearExpansionNs.mvpoly_poly_eq_lem {R : Type} [CommRing R] (m : Ideal R) : MatrixLinearExpansionNs m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem MatrixLinearExpansionNs.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : MatrixLinearExpansionNs m d x y) (k : ℕ) : MatrixLinearExpansionNs m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using MatrixLinearExpansionNs.mvpoly_poly_eq_lem m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem MatrixLinearExpansionNs.sum_prod_mem_of_mvpoly_poly_lem {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, MatrixLinearExpansionNs m (d i) (x i) (y i)) :
    MatrixLinearExpansionNs m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using MatrixLinearExpansionNs.mvpoly_poly_eq_lem m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem matrix_linear_exists_of_deg_lem_4 {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have schemes_curves_mem_lem_272 : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [schemes_curves_mem_lem_272]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra coeff_ne_zero_of_val_lem
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeff_eq_of_mvpoly_poly_lem_6 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def mvpolyPolyDef_136 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def mvpolyPolyDef_256 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def mvpolyPolyCoeffDef_8 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvpolyPolyDef_136 s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem matrix_linear_eq_of_mvpoly_poly_lem_36 (P : MvPolynomial (Fin r) ℤ) :
    mvpolyPolyDef_136 s P = map (algebraMap (𝓞 F) F) (mvpolyPolyMvpolyDef_258 s P) := by
  rw [mvpolyPolyMvpolyDef_258, polynomial_rings_eq_of_mvpoly_poly_lem_142 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvpolyPolyDef_136, Function.comp_def]

omit [NumberField F] in
private theorem coeff_eq_of_mvpoly_poly_lem_142 (P : MvPolynomial (Fin r) ℤ) :
    (mvpolyPolyDef_136 s P).coeff 0 = mvpolyPolyDef_256 s P := by
  rw [← constantCoeff_eq]
  simp only [mvpolyPolyDef_136, mvpolyPolyDef_256, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from polynomial_rings_eq_of_mvpoly_poly_lem_142 _ _ P]
  simp [Function.comp_def]

private theorem matrix_linear_iff_of_mvpoly_poly_lem_6 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ primePrimeDef s ↔ mvpolyPolyDef_256 s P = 0 := by
  rw [primePrimeDef, RingHom.mem_ker]
  simp only [mvpolyPolyDef_256, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem matrix_linear_mem_of_mvpoly_poly_lem_82 {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s P) 0) : mvpolyPolyDef_136 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [matrix_linear_eq_of_mvpoly_poly_lem_36, coeff_map, hP x hx]
  simp

private theorem matrix_linear_mem_of_mvpoly_poly_lem_106 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ primePrimeDef s ^ k) :
    mvpolyPolyDef_136 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvpolyPolyDef_136 s) (primePrimeDef s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, coeff_eq_of_mvpoly_poly_lem_142, ← matrix_linear_iff_of_mvpoly_poly_lem_6]
    exact hQ
  have := Ideal.mem_map_of_mem (mvpolyPolyDef_136 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem matrix_linear_prop_of_mvpoly_poly_lem_194 {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ primePrimeDef s) :
    MatrixLinearExpansionNs (idealOfVars (Fin r) F) 1 (mvpolyPolyDef_136 s g) (mvpolyPolyCoeffDef_8 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases matrix_linear_exists_of_deg_lem_4 x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, coeff_eq_of_mvpoly_poly_lem_142, (matrix_linear_iff_of_mvpoly_poly_lem_6 s g).1 hg]
      simp [mvpolyPolyCoeffDef_8, coeff_C_mul, coeff_X]
    · simp [mvpolyPolyCoeffDef_8, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem matrix_linear_prop_of_mvpoly_poly_lem_462 (c : MvPolynomial (Fin r) ℤ) :
    MatrixLinearExpansionNs (idealOfVars (Fin r) F) 0 (mvpolyPolyDef_136 s c) (C (mvpolyPolyDef_256 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, coeff_eq_of_mvpoly_poly_lem_142, coeff_zero_C, sub_self]


private theorem inj_exists_lem_2 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ primePrimeDef s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ primePrimeDef s)
    (htf : ∀ P ∈ primePrimeDef s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvpolyPolyCoeffDef_8 s (f j)) = X j := by
  classical
  set c : F := mvpolyPolyDef_256 s t * ((δ : 𝓞 F) : F) with h_step_hyp_13634
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((matrix_linear_iff_of_mvpoly_poly_lem_6 s t).2 h)) (by simpa using hδ)
  have artin_galois_le_lem_3434 : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, mvpolyPolyDef_256 s (g j) * (mvpolyPolyDef_136 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (mvpolyPolyDef_136 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [matrix_linear_eq_of_mvpoly_poly_lem_36, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have h_mem_hyp_3946 : P ∈ primePrimeDef s := by
      rw [matrix_linear_iff_of_mvpoly_poly_lem_6, ← coeff_eq_of_mvpoly_poly_lem_142, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P h_mem_hyp_3946)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvpolyPolyDef_136 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeff_eq_of_mvpoly_poly_lem_6, coeff_eq_of_mvpoly_poly_lem_142,
      (matrix_linear_iff_of_mvpoly_poly_lem_6 s _).1 (hf _), (matrix_linear_iff_of_mvpoly_poly_lem_6 s P).1 h_mem_hyp_3946, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [h_step_hyp_13634, mul_comm]
    · have coeff_ne_zero_of_val_lem : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, coeff_ne_zero_of_val_lem]
  choose g hg using artin_galois_le_lem_3434
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (mvpolyPolyDef_136 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvpolyPolyDef_256 s (g i j)
  have h_le_hyp_3870 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have h_lt_hyp_1598 : B * H = 1 := mul_eq_one_comm.1 h_le_hyp_3870
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have h_sum_hyp_292 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun h_lt_hyp_1598 j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvpolyPolyCoeffDef_8, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [h_sum_hyp_292]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_178 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ primePrimeDef s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ primePrimeDef s)
    (htf : ∀ P ∈ primePrimeDef s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (h_prod_eq_hyp_8 : mvpolyPolyDef_136 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ primePrimeDef s ^ (n + 1) := by
  classical
  obtain ⟨σ, h_step_hyp_59742, h_step_hyp_33240⟩ := inj_exists_lem_2 s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvpolyPolyDef_256 s) W with h_step_hyp_50572
  have h_step_hyp_47996 : mvpolyPolyDef_136 s (aeval f W) - aeval (mvpolyPolyCoeffDef_8 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvpolyPolyDef_136 s (aeval f W) =
        ∑ d ∈ W.support, mvpolyPolyDef_136 s (W.coeff d) * ∏ i, mvpolyPolyDef_136 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvpolyPolyCoeffDef_8 s ∘ f) V =
        ∑ d ∈ W.support, C (mvpolyPolyDef_256 s (W.coeff d)) * ∏ i, mvpolyPolyCoeffDef_8 s (f i) ^ d i := by
      rw [h_step_hyp_50572, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have IsPolyCoeffNatDegLePred6 := hW d (mem_support_iff.1 hd)
    have h := (matrix_linear_prop_of_mvpoly_poly_lem_462 s (W.coeff d)).mul (MatrixLinearExpansionNs.sum_prod_mem_of_mvpoly_poly_lem Finset.univ d
      (fun i => mvpolyPolyDef_136 s (f i) ^ d i) (fun i => mvpolyPolyCoeffDef_8 s (f i) ^ d i)
      fun i _ => by simpa using (matrix_linear_prop_of_mvpoly_poly_lem_194 s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, IsPolyCoeffNatDegLePred6] at h
    exact h.2
  have hV : aeval (mvpolyPolyCoeffDef_8 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ h_prod_eq_hyp_8 h_step_hyp_47996
    rwa [sub_sub_cancel] at this
  have h_le_hyp_2960 : σ (aeval (mvpolyPolyCoeffDef_8 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, h_step_hyp_33240]
    exact aeval_X_left_apply V
  have h_step_hyp_47972 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_step_hyp_59742 i
  have h_mem_hyp_500 : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, h_le_hyp_2960] at this
    exact Ideal.pow_right_mono h_step_hyp_47972 _ this
  have hcoeff : ∀ d, W.coeff d ∈ primePrimeDef s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [matrix_linear_iff_of_mvpoly_poly_lem_6]
    have := (mem_pow_idealOfVars_iff' _ _).1 h_mem_hyp_500 d (by rw [hW d h0]; omega)
    rwa [h_step_hyp_50572, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem matrix_linear_prop_of_mvpoly_poly_lem_176 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ primePrimeDef s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ primePrimeDef s)
    (htf : ∀ P ∈ primePrimeDef s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ primePrimeDef s ^ n)
    (h_step_hyp_29500 : mvpolyPolyDef_136 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ primePrimeDef s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ primePrimeDef s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have core_arithmetic_eq_lem_4152 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * primePrimeDef s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * primePrimeDef s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at core_arithmetic_eq_lem_4152
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, h_step_hyp_20602⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 core_arithmetic_eq_lem_4152
  set W' := homogeneousComponent n W with h_step_hyp_18400
  have h_prod_mem_hyp_4 : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, h_step_hyp_18400, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have h_step_hyp_62806 : ψ (W - W') ∈ primePrimeDef s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ h_prod_mem_hyp_4
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have h_coeff_deg_ne_zero_hyp : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [h_step_hyp_18400, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have h_step_hyp_36914 : mvpolyPolyDef_136 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← h_step_hyp_20602, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h_step_hyp_29500) (matrix_linear_mem_of_mvpoly_poly_lem_106 s h_step_hyp_62806)
  rw [← h_step_hyp_20602, hsplit]
  exact Ideal.add_mem _ (matrix_linear_prop_of_mvpoly_poly_lem_178 s hδ hdiff hf ht htf n W' h_coeff_deg_ne_zero_hyp h_step_hyp_36914) h_step_hyp_62806

end Expansion

theorem abs_mem_lem_218 : IsWittSubspaceEqPred1040 := by
  intro h_eq_hyp_4060 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have h_mem_hyp_3346 : P ∈ primePrimeDef s ^ n := ih P fun μ hμ => hP μ (by omega)
    have h_step_hyp_29500 := matrix_linear_mem_of_mvpoly_poly_lem_82 s hP
    by_contra hnot
    have matrix_eq_zero_lem_168 : (primePrimeDef s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (primePrimeDef s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, h_step_hyp_7114⟩ := Ideal.exists_le_maximal _ matrix_eq_zero_lem_168
    by_cases hIM : primePrimeDef s ≤ M
    · obtain ⟨f, hf, t, h_le_hyp_4090, htf⟩ := h_eq_hyp_4060 F r s M hsurj hM hIM
      have hmem := matrix_linear_prop_of_mvpoly_poly_lem_176 s hδ hdiff hf (fun h => h_le_hyp_4090 (hIM h)) htf n h_mem_hyp_3346 h_step_hyp_29500
      have : t ^ n ∈ M := h_step_hyp_7114 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact h_le_hyp_4090 (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, h_mem_hyp_1978⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (primePrimeDef s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact h_mem_hyp_1978 (hM.isPrime.mem_of_pow_mem _ (h_step_hyp_7114 this))

end Arithmetic2.AllDegreesForm
