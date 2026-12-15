module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.MatrixLinearNs798
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

private theorem matrix_linear_eq_lem_226 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hx]

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [matrix_linear_eq_lem_226 z hx, matrix_linear_eq_lem_226 z hy, matrix_linear_eq_lem_226 z (add_mem hx hy), ← map_add]
  rfl

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [matrix_linear_eq_lem_226 z hx, matrix_linear_eq_lem_226 z hy, matrix_linear_eq_lem_226 z (mul_mem hx hy), ← map_mul]
  rfl

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [matrix_linear_eq_lem_226 z z.A.zero_mem]
  exact map_zero z.φ

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [matrix_linear_eq_lem_226 z z.A.one_mem]
  exact map_one z.φ

theorem sum_mem_lem_4 {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using artin_galois_eq_zero_lem_6 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      artin_galois_mem_lem_22 z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem abs_ne_zero_lem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (artin_galois_eq_zero_lem_6 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← artin_galois_mem_lem_24 z hx hx', mul_inv_cancel₀ hx0, tensor_liouville_eq_zero_lem_2 z]
end Values

private theorem polynomial_rings_mem_lem_6 (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [artin_galois_mem_lem_24 _ hx hy', abs_ne_zero_lem _ hy hy' h]⟩

private theorem sum_mem_lem_2000 {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.ArtinGaloisDefsNs 𝒢')

theorem matrix_linear_mem_lem_1822 {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩

variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)

private theorem matrix_linear_mem_lem_926 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v) (hf : 𝒢.WittSubspaceNs36 a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  polynomial_rings_mem_lem_6 𝒢 ((h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (core_arithmetic_eq_lem_15176.2 k)).1 (hf.2 l).1.1 (hf.2 l).2

omit [Fintype ι] in
private theorem matrix_eq_lem_178 (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]

private theorem matrix_det_ne_zero_lem_80 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v)
    (hf : 𝒢.WittSubspaceNs36 a X L f) (diff_det_eq_of_matrix_lem_6 : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => matrix_linear_mem_lem_926 f v h_step_hyp_21180 hR core_arithmetic_eq_lem_15176 hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [abelianHeightsDef_496, Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← matrix_linear_eq_lem_226 _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply diff_det_eq_of_matrix_lem_6
  rw [h₂, ← RingHom.map_det, hN, map_zero]

theorem matrix_det_ne_zero_lem_76 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v) (hf : 𝒢.WittSubspaceNs36 a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (diff_det_eq_of_matrix_lem_6 : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [matrix_eq_lem_178 ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (matrix_det_ne_zero_lem_80 f I v h_step_hyp_21180 hR core_arithmetic_eq_lem_15176 hf diff_det_eq_of_matrix_lem_6)

omit [Fintype ι] in
private theorem matrix_eq_lem_418 (g : Fin r → 𝒢'.K) (k : Fin r) :
    sumDef_378 (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [sumDef_378, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem matrix_linear_mem_lem_1308 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v) (hf : 𝒢.WittSubspaceNs36 a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    sumDef_378 (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (sumDef_378 (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => matrix_linear_mem_lem_926 f v h_step_hyp_21180 hR core_arithmetic_eq_lem_15176 hf a (I b)
  have heq : sumDef_378 (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [sumDef_378, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (matrix_linear_mem_lem_1822 ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [sum_mem_lem_4 _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, abelianHeightsDef_496, Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [artin_galois_mem_lem_24 _ (hg b) (matrix_linear_mem_lem_1822 ε (hm b).1).1, (matrix_linear_mem_lem_1822 ε (hm b).1).2, (hm b).2, mul_comm]

theorem submodule_exists_of_det_lem_2 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v)
    (hf : 𝒢.WittSubspaceNs36 a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (diff_det_eq_of_matrix_lem_6 : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have h_det_prod_eq_hyp : IsUnit M.det := isUnit_iff_ne_zero.2 (matrix_det_ne_zero_lem_76 ε f I v v' h_step_hyp_21180 hR core_arithmetic_eq_lem_15176 hf hlift diff_det_eq_of_matrix_lem_6)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M h_det_prod_eq_hyp, Matrix.vecMul_one]
  rw [← hc, sum_mem_lem_2000, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]

theorem matrix_linear_eq_of_det_lem_44 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v)
    (hf : 𝒢.WittSubspaceNs36 a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (diff_det_eq_of_matrix_lem_6 : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, sumDef_378 (ε.j ∘ f ∘ I) γ (v' (.inl a)) = sumDef_378 (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have h_det_prod_eq_hyp : IsUnit M.det := isUnit_iff_ne_zero.2 (matrix_det_ne_zero_lem_76 ε f I v v' h_step_hyp_21180 hR core_arithmetic_eq_lem_15176 hf hlift diff_det_eq_of_matrix_lem_6)
  have h_step_hyp_61964 : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← matrix_eq_lem_418 ε f I v', ← matrix_eq_lem_418 ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h_det_prod_eq_hyp, Matrix.one_mulVec]
    _ = g := by rw [h_step_hyp_61964, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h_det_prod_eq_hyp, Matrix.one_mulVec]

theorem matrix_linear_eq_zero_of_submodule_det_lem (h_step_hyp_21180 : MvpolyPolySumStruct8) (hR : 𝒢.SchemesCurvesNs180 a X L 2) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v)
    (hf : 𝒢.WittSubspaceNs36 a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (diff_det_eq_of_matrix_lem_6 : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (artin_galois_eq_lem_6832 : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have h_det_prod_eq_hyp : IsUnit M.det := isUnit_iff_ne_zero.2 (matrix_det_ne_zero_lem_76 ε f I v v' h_step_hyp_21180 hR core_arithmetic_eq_lem_15176 hf hlift diff_det_eq_of_matrix_lem_6)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [sum_mem_lem_2000, Fintype.sum_sum_type]
    simp [hnew]
  have witt_subspace_eq_zero_lem_174 : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, artin_galois_eq_lem_6832 i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M h_det_prod_eq_hyp, ← Matrix.vecMul_vecMul, witt_subspace_eq_zero_lem_174,
      Matrix.zero_vecMul]
  have h_step_hyp_14332 : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine PolynomialRingsSizedNs.polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 h_step_hyp_21180 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact h_step_hyp_14332 _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t

section WittSubspaceWeightsNs4
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)

private theorem matrix_linear_eq_lem_13190 (x y : Derivation ℚ K K) : sumDef_378 t g (x + y) = sumDef_378 t g x + sumDef_378 t g y := by
  simp only [sumDef_378, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

private theorem matrix_linear_eq_zero_lem_382 (c : K) (x : Derivation ℚ K K) : sumDef_378 t g (c • x) = c * sumDef_378 t g x := by
  simp only [sumDef_378, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem submodule_eq_zero_lem_36 : sumDef_378 t g 0 = 0 := by
  simp [sumDef_378]
end WittSubspaceWeightsNs4

theorem matrix_linear_eq_of_submodule_lem_120 {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, sumDef_378 t g (e m) = sumDef_378 t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : sumDef_378 t g d = sumDef_378 t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [submodule_eq_zero_lem_36, submodule_eq_zero_lem_36]
  | add x y _ _ hx hy => rw [matrix_linear_eq_lem_13190, matrix_linear_eq_lem_13190, hx, hy]
  | smul c x _ hx => rw [matrix_linear_eq_zero_lem_382, matrix_linear_eq_zero_lem_382, hx]

theorem matrix_linear_mem_lem_782 {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : IsAbsSumEqZeroPred6 R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁

end Arithmetic2.V.SharpForm.MatrixLinearNs798
