import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsMem
import Proofs.CoreArithmetic.CoreArithmeticInjNsValAbsNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs1790
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H.PolynomialRingsNs2178 PureShimura.H.PolynomialRingsNs296
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260
variable {σ κ K L F R : Type} [Field K] [Field L] [Field F] [CommRing R]

def complexAnalyticDef_130 (α : R →+* L) (β : R →+* F) : Subring (L × F) where
  carrier := {z | ∃ d f, β d ≠ 0 ∧ α d * z.1 = α f ∧ β d * z.2 = β f}
  mul_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', f * f', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', d' * f + d * f', by rw [map_mul]; exact mul_ne_zero a a',
    by simp only [map_mul, map_add, ← b, ← b', Prod.fst_add]; ring, by simp only [map_mul, map_add, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨1, 0, by simp⟩
  neg_mem' := fun ⟨d, f, a, b, c⟩ => ⟨d, -f, a, by simp [b], by simp [c]⟩
theorem artin_galois_eq_lem_96 [IsAlgClosed F] (α : R →+* L) (β : R →+* F) (h : ∀ f, α f = 0 → β f = 0) {w : κ → L} {w' : κ → F}
    (m : ∀ k, (w k, w' k) ∈ complexAnalyticDef_130 α β) : ∃ φ : polynomial_rings_mem_of_mvpoly_poly_lem_112 w →+* F, ∀ k, val φ (w k) = w' k := by
  have key : ∀ f : MvPolynomial κ ℤ, (aeval w f, aeval w' f) ∈ complexAnalyticDef_130 α β := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨1, a, by simp⟩
    | add f g a b => simpa using add_mem a b
    | mul_X f k a => simpa using mul_mem a (m k)
  obtain ⟨φ, e⟩ := CombinatoricsGraphNs720.ext _ (polynomial_rings_mem_of_mvpoly_poly_lem_112 w) F ((mvpolyPolyDef_146 w).codRestrict _ (artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_346 w))) (mvpolyPolyDef_146 w') (fun a =>
    MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260.polynomial_rings_prop_of_inj_lem_30 (i := (polynomial_rings_mem_of_mvpoly_poly_lem_112 w).subtype) Subtype.val_injective (poly_coeff_iff_lem_4.1 a.2)) fun f hf => by
      obtain ⟨d, g, a, b, c⟩ := key f
      rw [show aeval w f = 0 from congrArg Subtype.val hf, mul_zero] at b
      exact (mul_eq_zero.1 (c.trans (h g b.symm))).resolve_left a
  exact ⟨φ, fun k => by
    rw [artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_346 w k), ← aeval_X (R := ℤ) w' k]
    exact (congrArg φ (Subtype.ext (aeval_X (R := ℤ) w k).symm)).trans (RingHom.congr_fun e (X k))⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (j : R →+* L) (hj : Function.Injective j) (q : R →+* F) (W : ValuationSubring F) (hq : ∀ x, q x ∈ W) :
    ∃ O : ValuationSubring L, ∀ x, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ W.valuation (q x) < 1) := by
  let β := (IsLocalRing.residue W).comp (q.codRestrict W hq)
  have hβ : ∀ x, β x = 0 ↔ W.valuation (q x) < 1 := fun x => (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let A := (complexAnalyticDef_130 j β).map (RingHom.fst _ _)
  have hA : ∀ x, j x ∈ A := fun x => ⟨(j x, β x), ⟨1, x, by simp⟩, rfl⟩
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) ⟨⟨⟨{a | (a.1, 0) ∈ complexAnalyticDef_130 j β}, fun a b => by
    simpa using (complexAnalyticDef_130 j β).add_mem a b⟩, zero_mem (complexAnalyticDef_130 j β)⟩, fun ⟨_, z, a, rfl⟩ _ b => by simpa [Prod.mul_def] using (complexAnalyticDef_130 j β).mul_mem a b⟩ (by
      rw [Ne, Ideal.eq_top_iff_one]
      rintro ⟨d, f, a, b, c⟩
      exact a (hj ((mul_one _).symm.trans b) ▸ c.symm.trans (mul_zero _)))
  refine ⟨O, fun x => ⟨h1 (hA x), fun h => ?_, fun h => O.mem_nonunits_iff.1 (h2 ⟨⟨_, hA x⟩, ⟨1, x, by simp [(hβ x).2 h]⟩, rfl⟩)⟩⟩
  by_contra hn
  rw [← hβ] at hn
  have h0 : j x ≠ 0 := fun e => hn (by rw [hj (e.trans (map_zero j).symm), map_zero])
  rcases O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 h) with e | e
  exacts [h0 e, e (h1 ⟨((j x)⁻¹, (β x)⁻¹), ⟨x, 1, hn, by simp [h0], by simp [hn]⟩, rfl⟩)]
theorem polynomial_rings_lt_lem_250 (i : K →+* L) {t : κ → K} {T : σ → L} (h : ∀ r, i (t r) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) {a : K} (ha : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t) : i a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T :=
  artin_galois_iff_lem_48.2 fun O hO => artin_galois_iff_lem_48.1 ha (O.comap i) fun r => artin_galois_iff_lem_48.1 (h r) O hO
theorem val_mem_lem_74 {T : σ → L} {a : L} {E : ℕ} (PolynomialRingsNs1206 : 0 < E) (h : a ^ E ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := artin_galois_iff_lem_48.2 fun O hO =>
  (O.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' PolynomialRingsNs1206.ne').1
    (map_pow O.valuation a E ▸ (O.valuation_le_one_iff _).2 (artin_galois_iff_lem_48.1 h O hO)))
theorem polynomial_rings_exists_lem_440 [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : κ → L) : IsLocallyConstant fun (g : L ≃ₐ[K] L) k => g (x k) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (Filter.eventually_all.2 fun k => (PureShimura.N.artin_galois_eventually_lem_20 (x k)).eventually_eq g).mono fun _ => _root_.funext

variable [CharZero K] [IsAlgClosed K]
theorem artin_galois_eq_lem_7100 {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (j : K →+* ℂ) (k : Fin n → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L),
      IsTranscendenceBasis ℚ T ∧ (∀ a, J (i a) = j a) ∧ (∀ r, i (t r) = T (.inl 0) ^ k r * T (.inr r)) ∧
      ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0 := by
  obtain ⟨L, _, _, _, τ, hτ⟩ := PolynomialRingsStruct212 K 1
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  have tr := transcendental_iff.1 (hτ.1.transcendental 0)
  have e : ∀ r, algebraMap K L (t r) = τ 0 ^ k r * (algebraMap K L (t r) / τ 0 ^ k r) := fun r =>
    (mul_div_cancel₀ _ (pow_ne_zero _ (hτ.1.ne_zero 0))).symm
  have b := ht.sumElim_comp hτ
  obtain ⟨z, hz⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 (1 + n)
  obtain ⟨J, -⟩ := IsCoreArithmeticEqPred10 b ((hz.restrictScalars (R := ℚ) (algebraMap ℚ _).injective).comp _ finSumFinEquiv.injective)
  have := ht.isAlgebraic_field
  have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 t) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range t).le_aleph0) le_rfl))
  have artinGaloisDef_1328 : Countable K := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 t) K).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  let f := J.comp (algebraMap K L)
  obtain ⟨s, hs⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 f.fieldRange f.rangeRestrictFieldEquiv.symm.injective.countable).1
    (j.comp f.rangeRestrictFieldEquiv.symm.toRingHom)
  refine ⟨L, _, ‹_›, ‹_›, algebraMap K L, s.toRingHom.comp J, Sum.elim τ fun r => algebraMap K L (t r) / τ 0 ^ k r, core_arithmetic_prop_lem_1400 b ?_,
    fun a => (hs (f.rangeRestrictFieldEquiv a)).trans (congrArg j (f.rangeRestrictFieldEquiv.symm_apply_apply a)), e, tr⟩
  rintro (r | r)
  exacts [artin_galois_mem_lem_198 _ (Sum.inl r), Set.mem_of_eq_of_mem (e r) (mul_mem (pow_mem (artin_galois_mem_lem_198 _ (Sum.inl 0)) _) (artin_galois_mem_lem_198 _ (Sum.inr r)))]
theorem mvpoly_poly_coeff_exists_lem_20 [Fintype σ] {T : σ → K} (hT : IsTranscendenceBasis ℚ T) {x : K} {Z : ℕ} (x0 : x ≠ 0) (h : CombinatoricsGraphNs186 T x Z) (d : deg_ne_lem T x ≤ Z) :
    ∃ (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ) (N : ℕ), Q.eval₂ (mvpolyPolyDef_146 T) x = 0 ∧ ν.degree = (Q.coeff 0).totalDegree ∧
      N = ((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν).natAbs ∧ 0 < N ∧ N ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) := by
  have := hT.isAlgebraic_field
  obtain ⟨Q, -, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := CoreArithmeticNs186.core_arithmetic_eq_lem_106 σ K T hT x h.1
  obtain ⟨a, b⟩ := ArtinGaloisNs678.submoduleAbsDef_2 σ _ _ _ (core_arithmetic_exists_lem_1208 _ _ (polynomial_rings_le_lem_1470 Z) h 0)
  have ne : Q.coeff 0 ≠ 0 := fun e => minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := CoreArithmeticNs98 T) x) x0
    ((algebraMap (CoreArithmeticNs98 T) K).injective (by rw [← Polynomial.coeff_map, ← matrix_linear_ne_zero_lem_334, Polynomial.coeff_map, e, map_zero, map_zero]))
  obtain ⟨ν, n1, polynomial_rings_not_lem_24⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 ne) fun s : σ →₀ ℕ => s.sum fun _ e => e
  have dg : ν.degree = (Q.coeff 0).totalDegree := polynomial_rings_not_lem_24.symm
  refine ⟨Q, ν, _, by rw [← Polynomial.eval_map, matrix_linear_ne_zero_lem_334, Polynomial.eval_map_algebraMap, minpoly.aeval], dg, rfl,
    Int.natAbs_pos.2 (mul_ne_zero (Int.natCast_ne_zero.2 (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne')
      (mem_support_iff.1 n1)), ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have le : ∑ i, ν i ≤ Z * Z := (Finsupp.degree_eq_sum ν).symm.trans_le (dg.trans_le (a.trans (Nat.mul_le_mul_right _ d)))
  refine abs_le_of_matrix_lem_44 ((Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)).trans ((Nat.factorial_le le).trans
    ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)))) ?_
  have := (b ν).trans (show _ ≤ (2 : ℝ) ^ ((Z + 1) * Z) by rw [← pow_succ', ← pow_mul]; exact polynomial_rings_le_lem_14 (Nat.mul_le_mul_left _ d))
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

end PureShimura.H.PolynomialRingsNs1790
