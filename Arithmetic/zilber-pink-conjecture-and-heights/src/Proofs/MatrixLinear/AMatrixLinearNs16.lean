import Proofs.CoreArithmetic.ACoreArithmeticMemPart2
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.A
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796
open W (IsMvpolyPolyIdealMemPred8 IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
variable {D₀ D : PolynomialRingsNs280} {e e' f ω : CoreArithmeticNs1920 D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def MatrixLinearNs16 (e : CoreArithmeticNs1920 D.n ℝ) : Prop := LinearRecurrenceNs142 D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, LinearRecurrenceNs142 D ω → ∃ c : ℝ, ω * e = c • e
lemma IsMatrixLinearLePred76 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma matrix_linear_eq_lem_8172 (a : LinearRecurrenceNs142 D e) (b : LinearRecurrenceNs142 D f) : LinearRecurrenceNs142 D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma matrix_linear_eq_lem_1342 (a : LinearRecurrenceNs142 D ω) : ωᵀ * matrixMatrixDef_250 D.L D.y₀ = matrixMatrixDef_250 D.L D.y₀ * ω := by
  have : Commute (matrixDef_210 D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [matrixMatrixDef_250, mul_neg, neg_mul, ← mul_assoc, a.matrix_linear_mem_lem_2370, mul_assoc, mul_assoc, this.eq]
lemma submodule_mem_lem_362 (a : LinearRecurrenceNs142 D ω) : ω ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • artin_galois_iff_lem_86 (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (matrix_linear_prop_of_prime_lem_26 z)) i) j)
  simp only [matrix_eq_lem_2154, mul_apply, submoduleMatrixMatrixDef_2, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma MatrixLinearNs16.matrix_linear_eq_lem_5210 (a : MatrixLinearNs16 D e) (b : MatrixLinearNs16 D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : CoreArithmeticNs1920 D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.matrix_linear_mem_lem_14 b.1 ▸ z)).symm.trans ((b.1.matrix_linear_mem_lem_14 a.1).trans (k a.2.1 h z)))
lemma MatrixLinearNs16.card_le_of_mvpoly_poly_lem_20 {r : ℕ} {f : Fin r → CoreArithmeticNs1920 D.n ℝ} (a : ∀ i, MatrixLinearNs16 D (f i)) (b : MatrixLinearNs16 D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).matrix_linear_eq_lem_5210 b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma matrix_linear_exists_lem_22 : ∀ k (f : CoreArithmeticNs1920 D.n ℝ), f.rank = k → LinearRecurrenceNs142 D f → f * f = f → f ∈ AddSubmonoid.closure {e | MatrixLinearNs16 D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, LinearRecurrenceNs142 D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 D.mem) (matrix_linear_eq_lem_1342 w)
  have m : ∀ t, LinearRecurrenceNs142 D (c.E t) := fun t x => (c.absDef_436 c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => IsMatrixLinearLePred76 fun v => by rw [← mulVec_mulVec, c.matrix_linear_eq_zero_lem_1474 (c.matrix_linear_lt_lem_158 t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from IsMatrixLinearLePred76 fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.sum_mem_lem_230]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (IsMatrixLinearLePred76 fun v => ?_))) _ rfl
    (matrix_linear_eq_lem_8172 (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.matrix_linear_mem_lem_14 (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).matrix_linear_mem_lem_14 a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.matrix_linear_lt_lem_158]
lemma sum_exists_lem_242 (D : PolynomialRingsNs280) : ∃ (r : ℕ) (e : Fin r → CoreArithmeticNs1920 D.n ℝ), (∀ i, MatrixLinearNs16 D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (matrix_linear_exists_lem_22 (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, MatrixLinearNs16 D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).matrix_linear_eq_lem_5210 (a j) fun h => n ?_⟩
  have := MatrixLinearNs16.card_le_of_mvpoly_poly_lem_20 a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : PolynomialRingsNs280) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : CoreArithmeticNs1920 D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  mvpolyPolyIdealDef_138 : π * s = e
  tensor_liouville_eq_lem : e * π = π
  polynomial_rings_eq_lem_2330 : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : MatrixLinearNs16 D₀ (s * π)
lemma surj_eq_lem {N X : ℕ} (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) (a : MatrixLinearNs16 D e) (v : IsPolynomialRingsEqPred490 D.n ℝ) : ∃ u, (e * submoduleMatrixMatrixDef_2 ι) *ᵥ u = e *ᵥ v :=
  (submodule_iff_lem_198 (W := (LinearMap.range (e * submoduleMatrixMatrixDef_2 ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : LinearRecurrenceNs142 D (submoduleMatrixMatrixDef_2 ω) := LinearRecurrenceNs142.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • matrix_linear_prop_of_prime_lem_26 x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← matrix_eq_lem_1592, ← matrix_eq_lem_1592, mulVec_mulVec _ e, a.1.matrix_linear_mem_lem_14 w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show matrix_linear_prop_of_prime_lem_26 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact matrix_linear_eq_lem_13676 x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show matrix_linear_prop_of_prime_lem_26 (c • x) = (c : ℝ) • matrix_linear_prop_of_prime_lem_26 x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) matrix_linear_mem_lem_2534
lemma matrix_linear_exists_of_matrix_lem_14 {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : MatrixLinearNs16 D e) (mvpoly_poly_ideal_mem_lem_34 : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (tensor_liouville_eq_lem : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (core_arithmetic_le_lem_1694 : κ *ᵥ D₀.y₀ ∈ matrix_linear_nonempty_lem_12 D.L) (mvpolyPolyDef_720 : π * matrixDef_210 D₀.L D₀.y₀ = matrixDef_210 D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (det_ne_zero_lem_14 (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, matrix_linear_mem_lem_2370 D₀.L ℝ * A = matrix_linear_mem_lem_2370 D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((matrix_linear_mem_lem_2370 D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, matrix_linear_mem_lem_2370 D₀.L ℝ * s = πᵀ * matrix_linear_mem_lem_2370 D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← matrix_linear_eq_lem_290, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, matrix_linear_eq_lem_290, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.matrix_linear_mem_lem_2370, ← Matrix.mul_assoc, ← transpose_mul, tensor_liouville_eq_lem])
  have ce : ∀ ω : CoreArithmeticNs1920 D₀.n ℝ, LinearRecurrenceNs142 D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := mvpoly_poly_ideal_mem_lem_34 v
      have linear_recurrence_eq_lem_486 : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have linear_recurrence_eq_lem_500 : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← tensor_liouville_eq_lem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, linear_recurrence_eq_lem_486]
      have linear_recurrence_eq_lem_320 : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, linear_recurrence_eq_lem_486]
      rw [← Matrix.mul_assoc, linear_recurrence_eq_lem_500, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, linear_recurrence_eq_lem_320, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (IsMatrixLinearLePred76 fun v => by
    have q : matrixMatrixDef_250 D₀.L D₀.y₀ * s = πᵀ * matrixMatrixDef_250 D.L (κ *ᵥ D₀.y₀) := by
      rw [matrixMatrixDef_250, matrixMatrixDef_250, ← matrix_linear_eq_lem_3284 D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← matrix_linear_eq_lem_3284 core_arithmetic_le_lem_1694,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, mvpolyPolyDef_720]
    have k : ∀ u w, u ⬝ᵥ matrixMatrixDef_250 D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ matrixMatrixDef_250 D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have matrix_linear_mem_lem_1776 : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((matrix_linear_eq_lem_5762 D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := mvpoly_poly_ideal_mem_lem_34 v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((matrix_linear_eq_lem_5762 core_arithmetic_le_lem_1694).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [matrix_linear_mem_lem_1776, mulVec_zero, dotProduct_zero])))
  have mvpolyPolyIdealDef_138 : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : LinearRecurrenceNs142 D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, mvpolyPolyIdealDef_138, tensor_liouville_eq_lem]
  refine ⟨c⁻¹ • s, mvpolyPolyIdealDef_138, tensor_liouville_eq_lem, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← mvpolyPolyIdealDef_138, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← mvpolyPolyIdealDef_138, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.matrix_linear_mem_lem_14 c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, tensor_liouville_eq_lem, Matrix.mul_smul]
lemma SchemesCurvesStruct118 {N X : ℕ} (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) (a : MatrixLinearNs16 D e) : ∃ s, Sc D₀ D (e * submoduleMatrixMatrixDef_2 ι) e s := by
  have h := submodule_abs_mem_lem_16 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have tensor_liouville_eq_lem : e * (e * submoduleMatrixMatrixDef_2 ι) = e * submoduleMatrixMatrixDef_2 ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * submoduleMatrixMatrixDef_2 ι * ad D₀.L ℝ u = ad D.L ℝ (submoduleMatrixMatrixDef_2 ι *ᵥ u) * (e * submoduleMatrixMatrixDef_2 ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * submoduleMatrixMatrixDef_2 ι) *ᵥ u) = e * ad D.L ℝ (submoduleMatrixMatrixDef_2 ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have core_arithmetic_le_lem_1694 := matrix_linear_mem_lem_2604 (b.2.2.2.1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  have mvpolyPolyDef_720 : e * submoduleMatrixMatrixDef_2 ι * matrixDef_210 D₀.L D₀.y₀ = matrixDef_210 D.L (submoduleMatrixMatrixDef_2 ι *ᵥ D₀.y₀) * (e * submoduleMatrixMatrixDef_2 ι) := by
    simp only [matrixDef_210, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact matrix_linear_exists_of_matrix_lem_14 a (surj_eq_lem b a) tensor_liouville_eq_lem p1 p2 core_arithmetic_le_lem_1694 mvpolyPolyDef_720
lemma convexMeasureDef_26 {N X : ℕ} (s₀ : IsPolynomialRingsNeZeroPred D₀) (s₁ : IsPolynomialRingsNeZeroPred D) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → CoreArithmeticNs1920 D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, MatrixLinearNs16 D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * submoduleMatrixMatrixDef_2 ι) (e i) (s i)) ∧ ∀ f, MatrixLinearNs16 D₀ f → Nat.card {i // s i * (e i * submoduleMatrixMatrixDef_2 ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := sum_exists_lem_242 D
  choose s hs using fun i => SchemesCurvesStruct118 b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : matrix_linear_mem_lem_2370 D₀.L ℝ * ∑ i, s i * (e i * submoduleMatrixMatrixDef_2 ι) = (submoduleMatrixMatrixDef_2 ι)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 ι := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, sum_mulVec,
      sum_mem_lem_2116, ← one_mul (ad D.L ℝ (submoduleMatrixMatrixDef_2 ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← submodule_abs_mem_lem_16 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have matrix_linear_eq_lem_6312 : ∀ D : PolynomialRingsNs280, submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : CoreArithmeticNs1920 D₀.n ℚ, submoduleMatrixMatrixDef_2 w = ∑ i, s i * (e i * submoduleMatrixMatrixDef_2 ι) := ⟨(matrix_linear_mem_lem_2370 D₀.L ℚ)⁻¹ * (ιᵀ * matrix_linear_mem_lem_2370 D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← matrix_linear_eq_lem_6312, ← matrix_eq_lem_2850, mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_14 D₀.mem).isUnit, matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_linear_eq_lem_6312]; rfl)⟩
  have c := MatrixLinearNs16.card_le_of_mvpoly_poly_lem_20 (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * submoduleMatrixMatrixDef_2 ι) = f} = m at c
  have abelianHeightsDef_260 : submoduleMatrixMatrixDef_2 (w - (m : ℚ) • 1) = ∑ i, s i * (e i * submoduleMatrixMatrixDef_2 ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [submoduleMatrixMatrixDef_2, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have complexAnalyticDef_38 : LinearRecurrenceNs142 D₀ (submoduleMatrixMatrixDef_2 (w - (m : ℚ) • 1)) := fun x => by
    simp only [abelianHeightsDef_260, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : IsPolynomialRingsEqPred490 D₀.n ℚ}, matrix_linear_prop_of_prime_lem_26 x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← matrix_eq_lem_1592, ← matrix_linear_eq_lem_6016, mulVec_mulVec, ← complexAnalyticDef_38, ← mulVec_mulVec, matrix_eq_lem_1592, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) abelianHeightsDef_260).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at abelianHeightsDef_260
  have t := congrArg trace (sub_eq_zero.1 (abelianHeightsDef_260.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).mvpolyPolyIdealDef_138), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem polynomial_rings_ne_zero_lem_88 : IsArtinGaloisExistsPred328 := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := convexMeasureDef_26 s₀ s₁ b
  obtain ⟨r', e', s', p', h_step_hyp_50370, o', h', c'⟩ := convexMeasureDef_26 s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * submoduleMatrixMatrixDef_2 ι)) (g := fun i => s' i * (e' i * submoduleMatrixMatrixDef_2 ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : MatrixLinearNs16 D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * submoduleMatrixMatrixDef_2 ι') = s i * (e i * submoduleMatrixMatrixDef_2 ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * submoduleMatrixMatrixDef_2 ι)) (g := fun i => s' i * (e' i * submoduleMatrixMatrixDef_2 ι')) _
  obtain ⟨g, hg⟩ : ∃ g : CoreArithmeticNs1920 n ℝ, g = ∑ i, e' (τ i) * submoduleMatrixMatrixDef_2 ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * submoduleMatrixMatrixDef_2 ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).polynomial_rings_eq_lem_2330, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).polynomial_rings_eq_lem_2330]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * submoduleMatrixMatrixDef_2 ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).tensor_liouville_eq_lem]
  have coreArithmeticDef_2204 : ∀ i, g * (e i * submoduleMatrixMatrixDef_2 ι) = e' (τ i) * submoduleMatrixMatrixDef_2 ι' := fun i => by
    rw [← (h i).tensor_liouville_eq_lem, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).mvpolyPolyIdealDef_138, (h' _).tensor_liouville_eq_lem]
  have artin_galois_eq_lem_10278 : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).polynomial_rings_eq_lem_2330, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).mvpolyPolyIdealDef_138, (h i).polynomial_rings_eq_lem_2330]
  have gi : g * submoduleMatrixMatrixDef_2 ι = submoduleMatrixMatrixDef_2 ι' := by
    rw [← Matrix.one_mul (submoduleMatrixMatrixDef_2 ι), ← Matrix.one_mul (submoduleMatrixMatrixDef_2 ι'), ← h_step_hyp_50370, ← τ.sum_comp, τ.sum_comp, h_step_hyp_50370.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans h_step_hyp_50370.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => coreArithmeticDef_2204 i
  have i : Is L L' g (∑ i, e i * submoduleMatrixMatrixDef_2 ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← h_step_hyp_50370, ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, coreArithmeticDef_2204, (h' _).mvpolyPolyIdealDef_138], fun x => by
    rw [show x = ∑ i, (e i * submoduleMatrixMatrixDef_2 ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).mvpolyPolyIdealDef_138, ← sum_mulVec, e1, one_mulVec], mulVec_sum, sum_mem_lem_2116,
      sum_mem_lem_2116, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, coreArithmeticDef_2204, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), artin_galois_eq_lem_10278, ← Matrix.mul_assoc, ← Matrix.mul_assoc, coreArithmeticDef_2204]⟩
  have core_arithmetic_le_lem_1694 := b.2.2.2.1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.matrix_linear_prop_of_mvpoly_poly_lem_2 (a := submoduleMatrixMatrixDef_2 ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62) (matrix_linear_mem_lem_2604 core_arithmetic_le_lem_1694) ((matrix_linear_iff_lem_1008 core_arithmetic_le_lem_1694).ge CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)⟩, gi, fun ω w => ?_⟩
  have w' : LinearRecurrenceNs142 ⟨n, L, a, m⟩ (artin_galois_iff_lem_86 ω) := LinearRecurrenceNs142.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * submoduleMatrixMatrixDef_2 ι * s' (τ i) = g' at i
  refine ⟨g * artin_galois_iff_lem_86 ω * g', submodule_mem_lem_362 fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have linear_recurrence_eq_lem_486 := i.h (g' *ᵥ x)
  have linear_recurrence_eq_lem_500 : ad L ℝ (g' *ᵥ x) * artin_galois_iff_lem_86 ω = artin_galois_iff_lem_86 ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.core_arithmetic_mem_lem_6] at linear_recurrence_eq_lem_486
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← linear_recurrence_eq_lem_486, mul_assoc g, linear_recurrence_eq_lem_500, mul_assoc (g * artin_galois_iff_lem_86 ω), i.symm.h]
  simp only [mul_assoc]

end PureShimura.CoreArithmeticNs3740.A
