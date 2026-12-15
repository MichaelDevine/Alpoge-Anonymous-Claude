import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem SchemesCurvesNs6)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {M L L' : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}

theorem polynomial_rings_mem_lem_62 {a : CoreArithmeticNs3552 e L} {ξ E i f} (c : SchemesCurvesNs6 a i f) (u : a.ArtinGaloisNs2186 ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem polynomial_rings_eq_lem_7116 {a : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {ξ val_fld_48 E E' i f i' f'} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (c : SchemesCurvesNs6 a i f) (c' : SchemesCurvesNs6 b i' f')
    (u : a.ArtinGaloisNs2186 ξ y E) (u' : b.ArtinGaloisNs2186 val_fld_48 (arithmeticAction γ y) E') (l l') : ξ (f l) * val_fld_48 (f' l') = ξ (f l') * val_fld_48 (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 u)) _ (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * val_fld_48 (f' l') = ξ (f l') * val_fld_48 (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem norm_le_lem_1102 (h3 : 3 < p) (l : 3 ∣ L) {a b : CoreArithmeticNs3552 e L} {ξ val_fld_48 Γ} (k : κ ∈ matrix_linear_exists_lem_1216 D p 3) (t : CoreArithmeticNs1322 e 0 a b κ α y ξ val_fld_48 Γ) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 γ :=
  artin_galois_le_lem_2804 t.1 (Nat.coprime_one_left p) three_pos (matrix_linear_eq_lem_12938 h3) (coprime_lt_lem_4 t.1 (polynomial_rings_prop_of_abs_lem_30 three_pos (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_3248 l t.2.1) (by
    rw [convex_measure_eq_lem_3208]; exact k.2.1))))
theorem sum_ne_zero_of_abs_lem (h3 : 3 < p) (c : M.Coprime p) {a : CoreArithmeticNs3552 e (3 * M)} {ξ val_fld_48 E E'} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (u : a.ArtinGaloisNs2186 ξ y E)
    (u' : a.ArtinGaloisNs2186 val_fld_48 (arithmeticAction γ y) E') (n : MatrixLinearNs814 ξ val_fld_48) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * M) ∧ ξ = val_fld_48 ∧ E' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = E := by
  have g' := (((e.prod_mem_of_submodule_lem_12.tower M 0 c).1 y y (matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 u))).2 γ g (matrix_linear_eq_lem_13726 (coprime_exists_of_ideal_lem u u' n))).1
  have v := matrix_mem_lem_166 g' u'
  obtain rfl := ((a.matrix_linear_eq_lem_10600 ξ y E u y).1 (matrix_linear_eq_lem_13062 (matrix_linear_eq_lem_3546 u))).unique ⟨⟨E, u⟩, MatrixLinearNs814.core_arithmetic_eq_lem_114⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, matrix_linear_eq_lem_11686 h3 (dvd_mul_right _ _) v u⟩
theorem polynomial_rings_eq_lem_908 {R : Type} [CommRing R] {ξ val_fld_48 : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - val_fld_48 s) : MatrixLinearNs814 ξ val_fld_48 := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - val_fld_48 s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem sum_exists_lem_208 (tensor_liouville_eq_lem : SumStruct6) {a : CoreArithmeticNs3552 e L} (m : a ∈ e.𝒜 L) {i f} (c : SchemesCurvesNs6 a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, measurableDef_2⟩ := e.val_fld_2590.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := tensor_liouville_eq_lem _ _ _ measurableDef_2
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (polynomial_rings_eq_lem_4420 p T) x (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem x)
  have r : (Set.range fun j => Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem sum_dvd_lem_10 {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((schemes_curves_dvd_lem_12 x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem separable_mem_lem_6 (tensor_liouville_eq_lem : SumStruct6) (h3 : 3 < p) (c : M.Coprime p) {a : CoreArithmeticNs3552 e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ ξ val_fld_48 y E E', a.ArtinGaloisNs2186 ξ y E → a.ArtinGaloisNs2186 val_fld_48 (arithmeticAction γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * val_fld_48 (u' l) ∨ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * M) ∧ ξ = val_fld_48 ∧ E' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.val_fld_2590.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := sum_exists_lem_208 tensor_liouville_eq_lem m o
  refine ⟨n, u, u', h, fun γ g ξ val_fld_48 y E E' v v' => (sum_dvd_lem_10 h (k _ ξ val_fld_48 fun j => ?_)).imp_right fun w => sum_ne_zero_of_abs_lem h3 c g v v' (polynomial_rings_eq_lem_908 w)⟩
  have := polynomial_rings_eq_lem_7116 g o o v v' j i
  rw [polynomial_rings_mem_lem_62 o v, polynomial_rings_mem_lem_62 o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem sum_exists_lem_6 (tensor_liouville_eq_lem : SumStruct6) : IsPolyCoeffNatDegNeZeroPred8 := abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ val_fld_48 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := norm_le_lem_1102 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, polynomial_rings_eq_lem_7116 g o o' u (core_arithmetic_eq_lem_4192 γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := separable_mem_lem_6 tensor_liouville_eq_lem h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, IsNormLePred52 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => witt_subspace_eq_zero_lem_8 pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ val_fld_48 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := norm_le_lem_1102 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ val_fld_48 y E E' o (core_arithmetic_eq_lem_4192 γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (matrix_linear_mem_lem_1272 o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 t) (matrix_eq_of_prime_lem_30 g' combinatorics_graph_prop_lem_2)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end PureShimura.ArtinGaloisNs1838
