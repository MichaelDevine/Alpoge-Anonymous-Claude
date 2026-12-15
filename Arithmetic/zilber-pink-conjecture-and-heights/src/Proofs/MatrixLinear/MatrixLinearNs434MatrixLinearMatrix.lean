import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs1486FinrankExistsCard

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs434
open Matrix MvPolynomial PureShimura PureShimuraBounds.PolynomialRingsNs274 Filter
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920)
open PureShimura.H.CoreArithmeticNs1486 (AlgebraicNumbers ideal_exists_of_mvpoly_poly_lem_12)
variable {R : ℕ}

theorem matrix_linear_prop_of_matrix_card_lem_2 {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {u : ι → ℂ} {μ : ℂ} (l : Fintype.card ι ≤ R) (h : ∀ i j, PolynomialRingsNs410 R (J i j))
    (e : J *ᵥ u = μ • u) (z : u ≠ 0) : PolynomialRingsNs410 (tensorPower^[5] R) μ := by
  classical
  obtain ⟨i₀, z⟩ := Function.ne_iff.1 z
  have l' := (l.trans (matrix_linear_exists_lem_1464 R)).trans (matrix_linear_exists_lem_1464 _)
  let w : (ι × ι → Fin (tensorPower R + 1)) × ι → ℂ := fun a => u a.2 / u i₀ * artinGaloisDef_1574 (tensorPower R) (fun p : ι × ι => J p.1 p.2) a.1
  refine CoreArithmeticNs112.matrix_linear_le_lem_2338 (B := tensorPower (tensorPower (tensorPower R))) (v := w) (i₀ := (0, i₀)) (fun ⟨a, i⟩ => ?_) (by simp only [w, card_le_lem_822, div_self z, mul_one])
    (tensorPower R).factorial_pos ((polynomial_rings_le_lem_838 _).trans (matrix_linear_exists_lem_1464 _)) ((Fintype.card_prod _ _).trans_le
      (tensor_liouville_le_lem_8 (card_sum_le_lem_10 ((Fintype.card_prod _ _).trans_le (tensor_liouville_le_lem_8 l l))) l'))
  convert (PolynomialRingsNs274.L.core_arithmetic_prop_lem_8 fun j (_ : j ∈ Finset.univ) => (coreArithmeticDef_2378 (c := fun p : ι × ι => J p.1 p.2) (k := (i, j)) (polynomial_rings_le_lem_1476 (h i j) (matrix_linear_exists_lem_1464 R)) a).matrix_linear_exists_lem_20
    (z := u j / u i₀) fun b => PolynomialRingsNs274.L.ArtinGaloisStruct12 (v := w) (b, j)).mono (B' := tensorPower (tensorPower (tensorPower R))) (by simpa using tensor_liouville_le_lem_8 l' le_rfl) using 1
  have : μ * u i = ∑ j, J i j * u j := (congrFun e i).symm
  simp only [w]
  rw [mul_assoc, ← mul_assoc μ, ← mul_div_assoc, this, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem matrix_linear_eq_of_matrix_card_lem {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {μ : ℂ} (b : ContainsSpecialLinear R) (l : Fintype.card ι ≤ R) (h : ∀ i j, PolynomialRingsNs410 R (J i j))
    (m : PolynomialRingsNs410 R μ) : IsArtinGaloisEqPred1512 (A 1 R) fun u : ι → ℂ => J *ᵥ u = μ • u := fun _ u _ u' q k => funext fun i => by
  have r : 2 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have p : ∀ c j, PolynomialRingsNs410 R c → PolynomialRingsNs8 (tensorPower^[8] R) (C c * X (j, ()) : MvPolynomial (ι × Unit) ℂ) := fun c j a =>
    polynomial_rings_eq_lem_1784 (by simpa using l) (mvpoly_poly_le_lem_318 a) (mvpoly_poly_eq_lem_2430 (by omega) _) r
  have e : ∀ u : ι → ℂ, (J *ᵥ u) i = (μ • u) i ↔ eval (fun j : ι × Unit => u j.1) (∑ j, C (J i j) * X (j, ())) =
      eval (fun j : ι × Unit => u j.1) (C μ * X (i, ())) := fun u => by simp [mulVec, dotProduct]
  exact (e u').2 ((q _ _ (polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (R := tensorPower^[8] R) (l.trans (polynomial_rings_le_lem_384 _ _)) fun j _ => p _ j (h i j)) (mvpoly_poly_le_lem_174 (k := 12) b))
    (polynomial_rings_eq_lem_1320 (p μ i m) (mvpoly_poly_le_lem_174 b))).1 ((e u).1 (congrFun k i)))
theorem det_exists_lem_56 {N : ℕ} (T : CoreArithmeticNs1920 N ℂ) (s : ℂ) (v : Fin N → ℂ) : core_arithmetic_eq_lem_17920 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [core_arithmetic_eq_lem_17920, mulVec, dotProduct, Fin.sum_univ_succ]
theorem norm_le_of_matrix_abs_lem_2 (mvpoly_poly_eq_lem_1066 : K.SubmoduleCardAbsStruct6) (R N : ℕ) (J W : CoreArithmeticNs1920 (N + 1) ℂ) (T : CoreArithmeticNs1920 N ℂ) (b : ContainsSpecialLinear R) (n : N < R) (matrix_eq_zero_lem_168 : ∀ i j, PolynomialRingsNs410 R (J i j))
    (h0 : ∀ i, PolynomialRingsNs410 R (W i 0)) (hW : W.det ≠ 0) (e : J * W = W * core_arithmetic_eq_lem_17920 1 0 T) (top : ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤)
    (h1 : (T - 1).det ≠ 0) : ∃ (P : CoreArithmeticNs1920 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, PolynomialRingsNs410 (A 30 R) (Λ a)) ∧
      ∀ i j, PolynomialRingsNs410 (A 30 R) ((W * core_arithmetic_eq_lem_17920 1 0 P) i j) := by
  have mvpolyPolyAbsDef_78 := mulVec_injective_of_det_ne_zero hW
  have n : Fintype.card (Fin (N + 1)) ≤ R := (Fintype.card_fin _).trans_le n
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ : ℂ, PolynomialRingsNs410 (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, PolynomialRingsNs410 (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v core_arithmetic_eq_lem_15176 => ?_)
    replace core_arithmetic_eq_lem_15176 : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 core_arithmetic_eq_lem_15176
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, core_arithmetic_eq_lem_15176, c, one_smul, one_mulVec, sub_self]))
    have k : J *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, det_exists_lem_56, core_arithmetic_eq_lem_15176, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : PolynomialRingsNs410 (A 1 R) μ := polynomial_rings_le_lem_1476 (matrix_linear_prop_of_matrix_card_lem_2 n matrix_eq_zero_lem_168 k fun c => z (funext fun i => congrFun (eq_zero_of_mulVec_eq_zero hW c) i.succ)) (mvpoly_poly_le_lem_174 b)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    have r := matrix_linear_le_lem_576 1 R
    have r' := r.trans (matrix_linear_le_lem_576 1 _)
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((mvpoly_poly_eq_lem_1066 _ _ (Module.End.eigenspace J.mulVecLin μ) (le_trans b r')
      (n.trans r') fun w a w' a' q h => Module.End.mem_eigenspace_iff.2 (matrix_linear_eq_of_matrix_card_lem (le_trans b r) (n.trans r) (fun i j => polynomial_rings_le_lem_1476 (matrix_eq_zero_lem_168 i j) r) al
        w a w' a' q (Module.End.mem_eigenspace_iff.1 h))).le (Module.End.mem_eigenspace_iff.2 k)))
    rintro u ⟨k', a⟩
    replace k' : J *ᵥ u = μ • u := Module.End.mem_eigenspace_iff.1 k'
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) u
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, det_exists_lem_56, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (mvpolyPolyAbsDef_78 k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, polynomial_rings_le_lem_1476 al (mono_eq_lem_126 (by omega) R), funext fun i => congrFun (mvpolyPolyAbsDef_78 k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860] at a
    exact polynomial_rings_le_lem_1476 (a (i, ())) (mono_eq_lem_126 (by omega) R)
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ : ℂ, PolynomialRingsNs410 (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, PolynomialRingsNs410 (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (sqrtNormIntegralDef k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, core_arithmetic_eq_lem_17920] using polynomial_rings_le_lem_1476 (h0 i) (matrix_linear_le_lem_576 30 R)
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, core_arithmetic_eq_lem_17920, mulVec, dotProduct] using core_arithmetic_le_lem_1308 k i

section
variable {V : ValuationSubring ℂ} {p N : ℕ}
theorem coeffDef_70 (c : ℤ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V c)
theorem normDef_18 (c : ℕ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (natCast_mem V c)
theorem matrix_det_le_of_prod_lem_2 (h : p ∣ N) (e : V.valuation N = 1) : V.valuation p = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at e
  exact (normDef_18 p).antisymm (e.ge.trans (mul_le_of_le_one_right' (normDef_18 q)))
theorem polynomialRingsDef_562 (h : p.Coprime N) (l : V.valuation p < 1) : V.valuation N = 1 := (normDef_18 N).eq_of_not_lt fun k => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a * p + b * N : ℂ) = 1 := by exact_mod_cast e
  have := V.valuation.map_add_lt (x := a * p) (y := b * N) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (coeffDef_70 a)).trans_lt l))
    ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (coeffDef_70 b)).trans_lt k))
  simp [e] at this
theorem val_le_of_mvpoly_poly_lem (h : ∀ p : ℕ, p.Prime → V.valuation p = 1) (z : 0 < N) : V.valuation N = 1 := by
  induction N using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a k ih => rw [Nat.cast_mul, map_mul, h p k, ih (Nat.pos_of_mul_pos_left z), mul_one]
theorem valDef_38 (h : p.Prime) : ∃ V : ValuationSubring ℂ, V.valuation p < 1 := by
  obtain ⟨V, -, k⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top fun u => by
    obtain ⟨⟨_, m⟩, e⟩ := u.exists_right_inv
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 m
    have e : (p * n : ℂ) = 1 := congrArg Subtype.val e
    exact h.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro n (by exact_mod_cast e))))
  exact ⟨V, V.mem_nonunits_iff.1 (k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
end
def IsMatrixLinearLePred {Ω : Type} (O : Ω → ValuationSubring ℂ) : Filter Ω :=
  ⟨{s | ∃ N : ℕ, 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → ω ∈ s}, ⟨1, one_pos, fun _ _ => trivial⟩,
    fun ⟨N, p, k⟩ l => ⟨N, p, fun ω e => l (k ω e)⟩, fun ⟨N, p, k⟩ ⟨N', p', k'⟩ => ⟨N * N', Nat.mul_pos p p', fun ω e =>
      ⟨k ω (matrix_det_le_of_prod_lem_2 (dvd_mul_right N N') e), k' ω (matrix_det_le_of_prod_lem_2 (dvd_mul_left N' N) e)⟩⟩⟩
variable {σ : Type} [Fintype σ] {𝓕 : Set ((σ → ℂ) → ℂ)} {f g : (σ → ℂ) → ℂ}
theorem mvpoly_poly_le_of_submodule_lem (h : MatrixLinearNs2040 ℂ R f) : ∃ P : MvPolynomial σ AlgebraicNumbers, ∀ x, f x = aeval x P := by
  obtain ⟨P, p, e⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ) (x := P)).2 fun c k => by
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 k
    obtain ⟨Q, q, -, -, z⟩ := p.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨Q, q, z⟩)⟩, rfl⟩
  exact ⟨rename (Prod.fst : σ × Unit → σ) P, fun x => ((e x).trans (eval_map _ _ _)).trans (aeval_rename _ x P).symm⟩
theorem matrix_linear_exists_lem_14 (hP : ∀ f ∈ insert g 𝓕, MatrixLinearNs2040 ℂ R f) (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ V : ValuationSubring ℂ, V.valuation N = 1 →
      ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := by
  obtain ⟨G, hG⟩ := mvpoly_poly_le_of_submodule_lem (hP g (.inl rfl))
  obtain ⟨N, MatrixLinearNs996, k⟩ := ideal_exists_of_mvpoly_poly_lem_12 (Ω := {ω : ValuationSubring ℂ × (σ → ℂ) // (∀ i, ω.2 i ∈ ω.1) ∧ ∀ f ∈ 𝓕, ω.1.valuation (f ω.2) < 1})
    (IsMatrixLinearLePred (·.1.1)) (·.1.1) (·.1.2) (fun N p => ⟨N, p, fun _ e => e⟩) (·.2.1) G fun x k => by
      rw [← map_eq_zero (algebraMap AlgebraicNumbers ℂ), ← aeval_algebraMap_apply, ← hG]
      refine h _ (fun i => mem_algebraicClosure_iff.1 (x i).2) fun f m => ?_
      obtain ⟨P, e⟩ := mvpoly_poly_le_of_submodule_lem (hP f (.inr m))
      rw [e, aeval_algebraMap_apply, k P (.of_forall fun ω => e _ ▸ ω.2.2 f m), map_zero]
  exact ⟨N, MatrixLinearNs996, fun V e x a c => (congrArg V.valuation (hG x)).trans_lt (k ⟨(V, x), a, c⟩ e)⟩
theorem val_iff_lem_160 (matrixMatrixDef_114 : K.IsPolynomialRingsEqPred970) (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, MatrixLinearNs2040 ℂ R f) : IsArtinGaloisEqPred1122 (A 1 R) fun V (_ : Unit) =>
    ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := fun V _ V' _ q s x' a c => by
  have r : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have one : PolynomialRingsNs8 R (C 1 : MvPolynomial (MatrixLinearNs44.ι ℂ (σ → ℂ)) ℂ) := mvpoly_poly_le_lem_318 (by simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := 1) (by simpa using r) r)
  have e1 : ∀ x : σ → ℂ, ev (K := ℂ) x (C 1) = 1 := fun x => eval_C 1
  obtain ⟨x, q⟩ := matrixMatrixDef_114 Unit (σ → ℂ) R b ((Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R))
    ((Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n) V' () V () (fun P Q p p' => (q P Q p p').symm) x'
  replace q : ∀ P Q, PolynomialRingsNs8 R P → PolynomialRingsNs8 R Q → (V'.1.valuation (ev x' P) ≤ V'.1.valuation (ev x' Q) ↔
    V.1.valuation (ev x P) ≤ V.1.valuation (ev x Q)) := matrix_linear_prop_lem_2128 q
  have t : ∀ f ∈ insert g 𝓕, V'.1.valuation (f x') < 1 ↔ V.1.valuation (f x) < 1 := fun f m => by
    obtain ⟨P, p, e⟩ := hP f m ()
    replace e : ∀ x, ev x P = f x := fun x => (e x).symm
    simpa only [e, e1, Valuation.map_one, not_le] using (q _ _ one p).not
  refine (t g (.inl rfl)).2 (s x (fun i => ?_) fun f m => (t f (.inr m)).1 (c f m))
  obtain ⟨P, p, e⟩ : ∃ P, PolynomialRingsNs8 R P ∧ ∀ x : σ → ℂ, ev (K := ℂ) x P = x i :=
    ⟨X (i, ()), mvpoly_poly_eq_lem_2430 r _, fun x => eval_X (f := MatrixLinearNs44.e (K := ℂ) x) (i, ())⟩
  have := q _ _ p one
  simp only [e, e1, Valuation.map_one, ValuationSubring.valuation_le_one_iff] at this
  exact this.1 (a i)
theorem val_lt_of_card_lem (matrixMatrixDef_114 : K.IsPolynomialRingsEqPred970) (v1 : K.PolynomialRingsNs1990) (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, MatrixLinearNs2040 ℂ R f)
    (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) (O : ValuationSubring ℂ)
    (o : O.valuation ((A 9 R).factorial : ℂ) = 1) :
    ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) → O.valuation (g x) < 1 := by
  obtain ⟨N, MatrixLinearNs996, hN⟩ := matrix_linear_exists_lem_14 hP h
  have matrixLinearDef_184 := v1 _ _ (le_trans b (matrix_linear_le_lem_576 1 R)) (val_iff_lem_160 matrixMatrixDef_114 b n hP) fun c => by
    obtain ⟨p, l, k⟩ := Nat.exists_infinite_primes (c + N + 1)
    obtain ⟨V, v⟩ := valDef_38 k
    exact ⟨p, k, by omega, V, v, hN V (polynomialRingsDef_562 (k.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt MatrixLinearNs996 (by omega))) v)⟩
  have l := mono_eq_lem_126 (show 1 ≤ 9 by omega) R
  generalize A 1 R = a at matrixLinearDef_184 l
  generalize A 9 R = a' at o l
  by_cases c : ∀ p : ℕ, p.Prime → O.valuation p = 1
  · exact hN O (val_le_of_mvpoly_poly_lem c MatrixLinearNs996)
  obtain ⟨p, c⟩ := not_forall.1 c
  obtain ⟨k, c⟩ := Classical.not_imp.1 c
  exact matrixLinearDef_184 p k (not_le.1 fun u => c (matrix_det_le_of_prod_lem_2 (Nat.dvd_factorial k.pos (u.trans l)) o)) O ((normDef_18 p).lt_of_ne c)

end PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs434
