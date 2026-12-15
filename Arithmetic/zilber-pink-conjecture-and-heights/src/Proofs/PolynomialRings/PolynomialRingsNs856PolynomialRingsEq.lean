import Proofs.PolynomialRings.PolynomialRingsNs856SumNeZero
import Proofs.ArtinGalois.HMatrixLinearExists
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs720CombinatoricsGraphEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs856
open MvPolynomial MatrixLinearNs2372.CurveReduction PureShimura.N
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {O V : ValuationSubring L}

theorem polynomial_rings_eq_lem_4182 : ArtinGaloisStruct128 := by
  intro σ L F _ _ _ _ _ T E φ ψ hT h
  have := hT.isAlgebraic_field
  have m : ∀ g : L ≃ₐ[E] L, ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, g a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun g a => abs_lt_lem_536 (g : L →+* L) (artin_galois_eq_lem_5568 (g.restrictScalars (CoreArithmeticNs98 T)))
  obtain ⟨g, hg⟩ := artin_galois_exists_lem_626 (K := E) m φ ψ fun b ⟨c, e⟩ => h b (e ▸ c.2)
  exact ⟨g.restrictScalars _, fun a ha => g.commutes ⟨a, ha⟩, fun a ha =>
    (artin_galois_eq_lem_2930 φ (m g a ha)).trans ((hg ⟨a, ha⟩).symm.trans (artin_galois_eq_lem_2930 ψ ha).symm)⟩

theorem ideal_mem_of_mvpoly_poly_lem [Nonempty σ] (π : MvPolynomial σ ℤ) (hπ : Prime π) : ∃ x : ℕ → MvPolynomial σ ℤ, ∀ m n, π ∣ x m - x n → m = n := by
  classical
  by_cases h : ∃ c, π = C c
  · obtain ⟨c, rfl⟩ := h
    obtain ⟨i⟩ := ‹Nonempty σ›
    refine ⟨fun m => X i ^ m, fun m n d => by_contra fun ne => hπ.not_dvd_one ?_⟩
    have := (C_dvd_iff_dvd_coeff _ _).1 d (Finsupp.single i m)
    rw [coeff_sub, coeff_X_pow, coeff_X_pow, if_pos rfl, if_neg fun e => ne (Finsupp.single_injective i e).symm, sub_zero] at this
    exact C_1 (σ := σ) (R := ℤ) ▸ map_dvd C this
  · refine ⟨fun m => C m, fun m n d => by_contra fun ne => h ?_⟩
    rw [← map_sub, dvd_C_iff_exists (sub_ne_zero.2 (Nat.cast_injective.ne ne))] at d
    exact d.imp fun _ h => h.2

theorem matrix_eq_lem_36 [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (i : σ) :
    ∃ δ : Derivation ℤ L L, ∀ x, δ (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 T (pderiv i x) := by
  obtain ⟨δ, h⟩ := CombinatoricsGraphNs720.combinatorics_graph_eq_lem_444 σ L T hT fun k => mvpolyPolyDef_146 T (pderiv i (X k))
  refine ⟨δ, fun x => ?_⟩
  induction x using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, eq_intCast, map_intCast, δ.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, δ.leibniz, hp, pderiv_mul, map_add, map_mul, map_mul, show mvpolyPolyDef_146 T (X k) = T k from aeval_X _ _, h,
      smul_eq_mul, smul_eq_mul]
    ring

theorem top [Fintype σ] (𝔟 : Ideal (MvPolynomial σ ℤ)) (h : ∀ i, ∀ x ∈ 𝔟, pderiv i x ∈ 𝔟) (d : ℕ) : ∀ (ν : σ →₀ ℕ), ∀ P ∈ 𝔟,
    ν.degree = d → (∀ μ, P.coeff μ ≠ 0 → μ.degree ≤ d) → C ((∏ i, (ν i).factorial : ℕ) * P.coeff ν) ∈ 𝔟 := by
  classical
  induction d with
  | zero =>
    intro ν P m e H
    obtain rfl := (Finsupp.degree_eq_zero_iff ν).1 e
    convert m
    ext μ
    rw [coeff_C]
    split_ifs with c
    · simp [← c]
    · exact (by_contra fun n => c ((Finsupp.degree_eq_zero_iff μ).1 (Nat.le_zero.1 (H μ n))).symm : P.coeff μ = 0).symm
  | succ d ih =>
    intro ν P m e H
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show ν ≠ 0 by rintro rfl; simp at e)
    obtain ⟨ν, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
      ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have dg : ∀ μ : σ →₀ ℕ, (μ + Finsupp.single i 1).degree = μ.degree + 1 := fun μ => by simp
    have := ih ν _ (h i P m) (Nat.succ_injective ((dg ν).symm.trans e)) fun μ n => Nat.le_of_succ_le_succ
      ((dg μ).ge.trans (H _ (left_ne_zero_of_mul (coeff_pderiv P μ ▸ n))))
    convert this using 2
    rw [coeff_pderiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun k hk => show ((ν + Finsupp.single i 1 : σ →₀ ℕ) k).factorial = (ν k).factorial by
        simp [Finset.ne_of_mem_erase hk], Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    push_cast
    ring

theorem polynomial_rings_eq_lem_4470 : IsMvpolyPolyCoeffEqZeroPred8 := by
  intro σ L _ _ _ _ _ T hT V g η Q ν hV hg u e dg
  have := hT.isAlgebraic_field
  obtain ⟨𝔟, h1, h2, h3⟩ := artin_galois_mem_lem_1100 (mvpoly_poly_val_eq_lem hT.1) ideal_mem_of_mvpoly_poly_lem (artin_galois_mem_of_mvpoly_poly_lem_90 V hV) hg
  have := h1 _ (top 𝔟 (fun i x m => (matrix_eq_lem_36 hT i).elim fun δ h => h2 δ (fun x => ⟨_, h x⟩) x m _ (h x)) _ ν _
    (h3 η (val_iff_lem_378.2 u) Q e) dg fun μ n => le_totalDegree (mem_support_iff.2 n))
  rwa [eq_intCast, map_intCast] at this

omit [CharZero L] in
theorem CoreArithmeticNs1748.over {i : σ} (h : CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O) (l : O.valuation (T i) < 1) : Over (mvpolyPolyDef_146 T) (X i) O := by
  obtain ⟨π, hπ, o⟩ := h.1
  exact fun x => ⟨(o x).1, (o x).2.trans (hπ.associated_of_dvd X_prime ((o (X i)).2.1 (by simpa using l))).dvd_iff_dvd_left⟩
omit [CharZero L] in
theorem CoreArithmeticNs1748.matrixLinearDef_44 (h : CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O) {a : L} (ha : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : a ∈ O := let ⟨_, _, o⟩ := h.1
  (artin_galois_iff_lem_806 _).1 (poly_coeff_iff_lem_4.1 ha) O fun x => (o x).1

theorem val_exists_of_deriv_lem [Fintype σ] [Nonempty σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {i : σ} {δ : Derivation ℤ L L}
    (hδ : ∀ x, δ (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 T (pderiv i x)) (h : Over (mvpolyPolyDef_146 T) (X i) O) {φ : L} (p0 : φ ≠ 0) {A : ℕ} (m : φ ∈ O)
    (u : IsArtinGaloisEqPred526 (CoreArithmeticNs98 T) (mvpolyPolyDef_146 T) O φ) (m' : T i ^ A / φ ∈ O) :
    ∃ a ≤ A, O.valuation φ = O.valuation (T i) ^ a ∧ O.valuation (T i * δ φ / φ - a) < 1 := by
  classical
  have := hT.isAlgebraic_field
  have d := val_prop_of_mvpoly_poly_lem hT.1 h
  have t0 : T i ≠ 0 := hT.1.ne_zero i
  have l : O.valuation (T i) < 1 := d.lt
  have d1 : δ (T i) = 1 := by simpa using hδ (X i)
  have D : ∀ b ∈ O, IsArtinGaloisEqPred526 (CoreArithmeticNs98 T) (mvpolyPolyDef_146 T) O b → O.valuation (T i * δ b) ≤ O.valuation (T i) := fun b hb u => by
    rw [map_mul]
    exact mul_le_of_le_one_right' (val_le_lem_4 (deriv_sum_eq_of_coeff_lem (mvpoly_poly_val_eq_lem hT.1) X_prime h (ideal_mem_of_mvpoly_poly_lem _ X_prime).choose_spec δ
      (fun x => hδ x ▸ (h _).1) hb u))
  have key : ∀ b, b ≠ 0 → IsArtinGaloisEqPred526 (CoreArithmeticNs98 T) (mvpolyPolyDef_146 T) O b → ∀ (e : ℕ) (k : ℤ), O.valuation b ^ e = O.valuation (T i) ^ k →
      O.valuation (e * (T i * δ b / b) - k) < 1 := fun b matrix_linear_eq_lem_4104 u e k he => by
    have v := artin_galois_le_lem_2382 t0 he
    have := (D _ (O.mem_of_valuation_le_one _ v.le) fun g hg => by
      rw [map_mul, map_pow, map_zpow₀, u g hg, artin_galois_eq_lem_5568]).trans_lt l
    rwa [eq_div_of_mul_eq matrix_linear_eq_lem_4104 (artin_galois_eq_lem_5474 δ matrix_linear_eq_lem_4104 t0 e k), d1, show T i * (b ^ e * T i ^ (-k) * (e * δ b - k * (1 / T i) * b) / b) =
      b ^ e * T i ^ (-k) * (e * (T i * δ b / b) - k) by field_simp, map_mul, v, one_mul] at this
  have n1 : φ / T i ^ (A + 1) ∉ O := fun n => l.ne (polynomial_rings_eq_lem_2546 (O.mem_of_valuation_le_one _ l.le) (by
    convert mul_mem m' n using 1
    rw [pow_succ]
    field_simp) t0)
  have ex : ∃ a, φ / T i ^ (a + 1) ∉ O := ⟨A, n1⟩
  have m1 : φ / T i ^ Nat.find ex ∈ O := by
    obtain e | ⟨a, e⟩ := (Nat.find ex).eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ a, Nat.find ex = a + 1)
    · rwa [e, pow_zero, div_one]
    · exact e ▸ not_not.1 (Nat.find_min ex (e ▸ a.lt_succ_self))
  have polynomial_rings_not_lem_24 := Nat.find_spec ex
  have matrix_linear_eq_lem_4104 := div_ne_zero p0 (pow_ne_zero (Nat.find ex) t0)
  have ub : IsArtinGaloisEqPred526 (CoreArithmeticNs98 T) (mvpolyPolyDef_146 T) O (φ / T i ^ Nat.find ex) := fun g hg => by rw [map_div₀, map_pow, u g hg, artin_galois_eq_lem_5568]
  have v0 := O.valuation.ne_zero_iff.2 t0
  have e : O.valuation φ = O.valuation (T i) ^ Nat.find ex := by
    rw [← div_eq_one_iff_eq (pow_ne_zero _ v0), ← map_pow, ← map_div₀]
    rw [pow_succ, ← div_div] at polynomial_rings_not_lem_24
    generalize φ / T i ^ Nat.find ex = b at m1 polynomial_rings_not_lem_24 matrix_linear_eq_lem_4104 ub
    obtain ⟨e, k, e1, -, he⟩ := d.nat_deg_exists_lem (Algebra.IsIntegral.isIntegral b) matrix_linear_eq_lem_4104
    have l1 : O.valuation (e * (T i * δ b / b)) < 1 := by
      rw [← O.valuation_le_one_iff, not_le, map_div₀, one_lt_div₀ (zero_lt_iff.2 v0)] at polynomial_rings_not_lem_24
      rw [map_mul, map_div₀]
      exact combinatorics_graph_lt_lem_574 (artin_galois_ne_zero_lem_780 _ e) ((div_lt_one₀ (zero_le.trans_lt polynomial_rings_not_lem_24)).2 ((D b m1 ub).trans_lt polynomial_rings_not_lem_24))
    have := O.valuation.map_sub_lt l1 (key b matrix_linear_eq_lem_4104 ub e k he)
    rw [sub_sub_cancel] at this
    rw [show k = 0 from by_contra fun n => this.ne (artin_galois_eq_lem_5236 d.nat n), zpow_zero] at he
    exact (pow_eq_one_iff_of_nonneg zero_le (Nat.one_le_iff_ne_zero.1 e1)).1 he
  exact ⟨_, Nat.find_min' ex n1, e, by simpa using key φ p0 u 1 (Nat.find ex) (by rw [pow_one, zpow_natCast, e])⟩

theorem polynomial_rings_eq_lem_4744 : IsValExistsPred98 := by
  intro σ L _ _ _ _ _ T hT i V φ A hV p0 hA u m
  have := hT.isAlgebraic_field
  obtain ⟨δ, hδ⟩ := matrix_eq_lem_36 hT i
  have c : ∀ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation (T i) = 1 → O.valuation φ = 1 := fun O t e => polynomial_rings_eq_lem_2546 (u O t).1
    (val_ne_zero_lem_78 (w := T i ^ A) (by rw [map_pow, e, one_pow]) (div_eq_mul_inv _ φ ▸ m O t)) p0
  have F := fun O t l => val_exists_of_deriv_lem hT hδ (CoreArithmeticNs1748.over t l) p0 (u O t).1 (u O t).2 (m O t)
  obtain ⟨w, core_arithmetic_le_lem_4728, abelianHeightsDef_260, core_arithmetic_le_lem_2850⟩ := matrix_linear_exists_of_mvpoly_poly_lem_62 (mvpoly_poly_val_eq_lem hT.1) (artin_galois_mem_of_mvpoly_poly_lem_90 V hV) (f := T i * δ φ / φ) fun O t => by
    obtain e | l := (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t (artin_galois_mem_lem_346 T i))).eq_or_lt
    · refine val_ne_zero_lem_78 (c O t e) ?_
      rw [mul_div_cancel₀ _ p0]
      exact mul_mem (CoreArithmeticNs1748.matrixLinearDef_44 t (artin_galois_mem_lem_346 T i)) (val_iff_lem_378.1 (schemes_curves_exists_lem_60 (mvpoly_poly_val_eq_lem hT.1) ideal_mem_of_mvpoly_poly_lem (fun x => ⟨_, hδ x⟩) (val_iff_lem_378.2 u)) O t).1
    · obtain ⟨a, -, -, h⟩ := F O t l
      exact sum_ne_zero_of_abs_lem h (natCast_mem O a)
  have G : ∀ O (a : ℕ), CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O → O.valuation (T i * δ φ / φ - a) < 1 → V.valuation (T i * δ φ / φ - a) < 1 :=
    fun O a t l => by
      have := t.2 (w * (T i * δ φ / φ - a)) (mul_sub w _ _ ▸ core_arithmetic_le_lem_2850.sub _ (core_arithmetic_le_lem_4728.mul _ (poly_coeff_iff_lem_4.1 (natCast_mem _ a))))
        (map_mul O.valuation _ _ ▸ combinatorics_graph_lt_lem_574 (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t (poly_coeff_iff_lem_4.2 core_arithmetic_le_lem_4728))) l)
      rwa [map_mul, abelianHeightsDef_260, one_mul] at this
  have U : ∀ (x : L) (a b : ℕ), b ≤ A → V.valuation (x - a) < 1 → V.valuation (x - b) < 1 → b ≤ a := fun x a b hb h h' =>
    not_lt.1 fun l => by
      obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans hb)
      have := V.valuation.map_sub_lt h h'
      rw [sub_sub_sub_cancel_left, ← Nat.cast_sub l.le] at this
      rw [hq, mul_comm, Nat.cast_mul, map_mul] at hA
      exact (combinatorics_graph_lt_lem_574 (artin_galois_ne_zero_lem_780 _ q) this).ne hA
  by_cases ex : ∃ O, CoreArithmeticNs1748 (mvpolyPolyDef_146 T) V O ∧ O.valuation (T i) < 1
  · obtain ⟨O, t, l⟩ := ex
    obtain ⟨a, ha, -, h⟩ := F O t l
    refine ⟨a, ha, fun O' t' => ?_⟩
    obtain e | l := (val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t' (artin_galois_mem_lem_346 T i))).eq_or_lt
    · rw [c O' t' e, e, one_pow]
    · obtain ⟨b, hb, e, h'⟩ := F O' t' l
      rwa [(U _ b a ha (G _ _ t' h') (G _ _ t h)).antisymm (U _ a b hb (G _ _ t h) (G _ _ t' h'))]
  · exact ⟨0, A.zero_le, fun O t => (c O t ((val_le_lem_4 (CoreArithmeticNs1748.matrixLinearDef_44 t (artin_galois_mem_lem_346 T i))).eq_or_lt.resolve_right fun l => ex ⟨O, t, l⟩)).trans
      (pow_zero _).symm⟩

end PureShimura.H.PolynomialRingsNs856
