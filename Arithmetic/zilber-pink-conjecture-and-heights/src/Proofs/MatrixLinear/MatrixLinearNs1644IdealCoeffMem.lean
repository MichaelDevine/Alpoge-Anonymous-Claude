import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.SchemesCurves.TSchemesCurvesEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644
open Polynomial PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem ideal_coeff_mem_of_val_lem {c : AlgebraicNumbers} (h : V.valuation (c : ℂ) < 1) (a : m.A V K) (e : a.1 = algebraMap AlgebraicNumbers T.R c) : a ∈ m.coreArithmeticDef_62 V K :=
  Ideal.subset_span ⟨c, h, e⟩
theorem coeff_mem_lem_16 (h : f ∈ m.B V A) (j : ℕ) : (T.artinGaloisDef_1432 f).coeff j ∈ m.B V A := by
  refine m.val_exists_lem_148.2 ⟨coeff_mem_lem_214 (m.val_exists_lem_148.1 h).1 j, ?_⟩
  letI := Polynomial.algebra (m.A V ⊤) T.R
  refine isIntegral_iff_isIntegral_coeff.1 (isIntegral_trans (A := integralClosure (m.A V ⊤)[X] T.R[X]) _
    ((m.val_exists_lem_148.1 h).2.map_of_comp_eq (((T.artinGaloisDef_1432 : T.R →+* T.R[X]).comp (m.A V ⊤).subtype).codRestrict _ fun a => ?_) (T.artinGaloisDef_1432 : T.R →+* T.R[X]) rfl)) j
  exact isIntegral_iff_isIntegral_coeff.2 fun n => isIntegral_algebraMap (x := (⟨_, m.coeff_mem_lem_6 a.2 n⟩ : m.A V ⊤))
theorem ideal_prime_val_iff_lem_4 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∃ y : Ideal (m.B V A), y.IsPrime ∧ ∀ b, b ∈ y ↔ V.valuation (T.ev x b.1) < 1 :=
  polynomial_rings_prop_lem_22 ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype) V fun b => m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 h) (m.val_exists_lem_148.1 b.2).2
namespace PolynomialRingsNs106
variable (u : m.PolynomialRingsNs106 V w)
include u
theorem int (i : IsIntegral (m.A V ⊤) f) : T.ι f ∈ w := m.matrix_linear_mem_lem_264 T.ι w (fun a h => (u ⟨a, h⟩).1) i
theorem tensor_liouville_prop_lem_2 {a : m.A V ⊤} (h : a ∉ m.coreArithmeticDef_62 V ⊤) : w.valuation (T.ι a.1) = 1 := (mvpoly_poly_tot_deg_iff_lem_10 w (u a).1).2 (mt (u a).2.1 h)
theorem IsAbelianHeightsLePred24 (c : AlgebraicNumbers) : T.ι (algebraMap AlgebraicNumbers T.R c) ∈ w ↔ (c : ℂ) ∈ V := by
  refine ⟨fun h => by_contra fun n => ?_, fun h => (u ⟨_, m.matrix_linear_mem_lem_932 h⟩).1⟩
  have l : V.valuation ((c⁻¹ : AlgebraicNumbers) : ℂ) < 1 := (combinatorics_graph_iff_lem_6 V).2 (.inr (by simpa using n))
  have := (combinatorics_graph_iff_lem_6 w).1 ((u ⟨_, m.matrix_linear_mem_lem_932 ((V.valuation_le_one_iff _).1 l.le)⟩).2.2 (ideal_coeff_mem_of_val_lem l _ rfl))
  rw [← RingHom.comp_apply, map_eq_zero, map_inv₀, inv_inv, inv_eq_zero] at this
  exact this.elim (fun z => n (by simp [z])) fun z => z h
theorem val_iff_lem_138 (c : AlgebraicNumbers) : w.valuation (T.ι (algebraMap AlgebraicNumbers T.R c)) < 1 ↔ V.valuation (c : ℂ) < 1 := by
  rw [combinatorics_graph_iff_lem_6, combinatorics_graph_iff_lem_6, ← RingHom.comp_apply, map_eq_zero, ← map_inv₀, RingHom.comp_apply, u.IsAbelianHeightsLePred24]; simp
theorem tensorLiouvilleDef_10 (a : g ∈ m.Γ) : m.PolynomialRingsNs106 V (w.comap (T.ext (T.ρ g).toRingEquiv).toRingHom) := fun b => by
  rw [val_iff_lem_178, ValuationSubring.mem_comap, show (T.ext (T.ρ g).toRingEquiv).toRingHom (T.ι b.1) = T.ι b.1 from
    (matrix_linear_eq_lem_8470 _ _).trans (congrArg T.ι (m.artin_galois_mem_lem_1256 b.2 g a))]
  exact u b
theorem cen (A : Subgroup T.G) : ∃ q : Ideal (m.B V A), q.IsPrime ∧ ∀ b, b ∈ q ↔ w.valuation (T.ι b.1) < 1 :=
  polynomial_rings_prop_lem_22 (T.ι.comp (m.B V A).subtype) w fun b => u.int (m.val_exists_lem_148.1 b.2).2
end PolynomialRingsNs106

namespace CoreArithmeticNs3170
variable (h : m.CoreArithmeticNs3170 V K π s p)
include h
theorem cont_eq_lem (a : f ∈ T.polynomial_rings_exists_lem m.Γ) : ∃ (c : AlgebraicNumbers) (b : m.A V ⊤), b ∉ m.coreArithmeticDef_62 V ⊤ ∧ f = c • b.1 := by
  obtain ⟨S, li, e⟩ := h.deriv_eq_of_has_deriv_lem
  replace e := e ⊤ le_top
  have k : ∀ b ∈ m.A V ⊤, b ∈ Submodule.span AlgebraicNumbers S := fun b r => Submodule.span_induction (p := fun b _ => b ∈ Submodule.span AlgebraicNumbers S)
    (fun _ => (Submodule.subset_span ·)) (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact (Algebra.smul_def c x).subst (motive := (· ∈ _)) (Submodule.smul_mem _ c r)) ((e b).1 r)
  have f1 : f ∈ Submodule.span AlgebraicNumbers S := Submodule.span_le.2 (fun b r => k b ((Submonoid.closure_le (S := (m.A V ⊤).toSubmonoid)).2
    (Set.range_subset_iff.2 (m.core_arithmetic_mem_lem_880 V)) r)) ((Algebra.adjoin_eq_span AlgebraicNumbers _).le ((m.full f).1 a))
  obtain ⟨r, hr⟩ := (LinearIndependent.repr li).exists_extend
  have r1 : ∀ x ∈ Submodule.span AlgebraicNumbers S, Finsupp.linearCombination AlgebraicNumbers (fun i : S => i.1) (r x) = x := fun x q =>
    (congrArg _ (LinearMap.congr_fun hr ⟨x, by simpa using q⟩)).trans (LinearIndependent.linearCombination_repr li _)
  have r2 : ∀ b ∈ m.A V ⊤, ∀ i, (r b i : ℂ) ∈ V := fun b q => Submodule.span_induction (p := fun b _ => ∀ i, (r b i : ℂ) ∈ V)
    (fun x q i => by
      classical
      rw [show r x = Finsupp.single ⟨x, q⟩ 1 from li ((r1 x (Submodule.subset_span q)).trans (by simp)), Finsupp.single_apply]
      split_ifs; exacts [V.one_mem, V.zero_mem]) (by simp) (fun _ _ _ _ a b i => by simpa using add_mem (a i) (b i)) (by
      rintro ⟨_, c, q, rfl⟩ x _ a i
      rw [Subring.smul_def, smul_eq_mul, ← Algebra.smul_def, map_smul]; exact mul_mem q.1 (a i)) ((e b).1 q)
  have matrix_linear_le_lem_238 : ∀ b ∈ m.coreArithmeticDef_62 V ⊤, ∀ (t : m.A V ⊤) i, V.valuation (r (b.1 * t.1) i : ℂ) < 1 := fun b q => by
    induction q using Submodule.span_induction with
    | mem b q =>
      obtain ⟨c, q, e⟩ := q
      intro t i
      rw [e, ← Algebra.smul_def, map_smul]
      exact (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le q ((V.valuation_le_one_iff _).2 (r2 _ t.2 i)))
    | zero => simp
    | add a b _ _ i j => exact fun t n => by simpa [add_mul] using Valuation.map_add_lt _ (i t n) (j t n)
    | smul a b _ i => exact fun t n => by simpa [mul_assoc, mul_left_comm] using i (a * t) n
  by_cases z : r f = 0
  · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 h.mvpoly_poly_ideal_eq_zero_lem_18.ne_top, by rw [← r1 f f1, z, map_zero, zero_smul]⟩
  obtain ⟨i, hi, IsMatrixLinearLePred76⟩ := (r f).support.exists_max_image (fun i => V.valuation (r f i : ℂ)) (Finsupp.support_nonempty_iff.2 z)
  have n := Finsupp.mem_support_iff.1 hi
  refine ⟨r f i, ⟨(r f i)⁻¹ • f, ?_⟩, fun q => ?_, (smul_inv_smul₀ n f).symm⟩
  · rw [← congrArg ((r f i)⁻¹ • ·) (r1 f f1), Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    refine sum_mem fun j q => ?_
    rw [smul_smul, Algebra.smul_def]
    refine mul_mem (m.matrix_linear_mem_lem_932 ((V.valuation_le_one_iff _).1 ?_)) ((e _).2 (Submodule.subset_span j.2))
    simpa using inv_mul_le_one_of_le₀ (IsMatrixLinearLePred76 j q) zero_le
  · simpa [n] using matrix_linear_le_lem_238 _ q 1 i
theorem matrix_linear_dvd_of_ideal_prime_lem : ∃ w, m.PolynomialRingsNs106 V w := haveI := h.mvpoly_poly_ideal_eq_zero_lem_18; norm_iff_lem (f := T.ι.comp (m.A V ⊤).subtype) (inj_eq_lem_352.comp Subtype.val_injective) (m.coreArithmeticDef_62 V ⊤)
theorem mvpoly_poly_iff_lem_60 (u : m.PolynomialRingsNs106 V w) (a : f ∈ T.polynomial_rings_exists_lem m.Γ) : ∃ c : AlgebraicNumbers, w.valuation (T.ι f) = w.valuation (T.ι (algebraMap AlgebraicNumbers T.R c)) ∧
    ((c : ℂ) ∈ V → f ∈ m.A V ⊤) := by
  obtain ⟨c, b, n, rfl⟩ := h.cont_eq_lem a
  rw [Algebra.smul_def]
  exact ⟨c, by rw [map_mul, map_mul, u.tensor_liouville_prop_lem_2 n, mul_one], fun k => mul_mem (m.matrix_linear_mem_lem_932 k) b.2⟩
theorem convex_measure_mem_lem_12 (u : m.PolynomialRingsNs106 V w) (a : f ∈ T.polynomial_rings_exists_lem m.Γ) (i : T.ι f ∈ w) : f ∈ m.A V ⊤ :=
  let ⟨c, e, k⟩ := h.mvpoly_poly_iff_lem_60 u a; k ((u.IsAbelianHeightsLePred24 c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 i)))
theorem matrixDef_726 (k : ∀ w, m.PolynomialRingsNs106 V w → T.ι f ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨w, u⟩ := h.matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  exact schemes_curves_prop_of_poly_coeff_lem _ a (fun n => h.convex_measure_mem_lem_12 u (c n).1 ((c n).2 (w.toSubring.comap T.ι) fun g r =>
    (matrix_linear_eq_lem_8470 (T.ρ g).toRingEquiv f).subst (motive := (· ∈ w)) (k _ (u.tensorLiouvilleDef_10 r)))) b
theorem val (u : m.PolynomialRingsNs106 V w) (y : T.Ω) : ∃ c : AlgebraicNumbers, w.valuation y = w.valuation (T.ι (algebraMap AlgebraicNumbers T.R c)) := by
  let κ := T.ι.comp (algebraMap AlgebraicNumbers T.R)
  suffices k : ∀ f, ∃ c, w.valuation (T.ι f) = w.valuation (κ c) by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    obtain ⟨c, e⟩ := k a
    obtain ⟨d, e'⟩ := k b
    exact ⟨c / d, by rw [map_div₀, e, e', ← map_div₀, ← map_div₀]; rfl⟩
  intro f
  by_cases z : f = 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  obtain ⟨i, j, l, n, e⟩ := val_exists_of_sum_lem_8 w (fun i => T.ι (P.coeff i * f ^ i)) (by rw [← map_sum, ← eval_eq_sum_range, b, map_zero])
    ⟨_, Nat.lt_succ_self _, by simpa [a] using fun q => absurd q z⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨d, e1, -⟩ := h.mvpoly_poly_iff_lem_60 u (c i).1
  obtain ⟨d', e2, -⟩ := h.mvpoly_poly_iff_lem_60 u (c (i + (r + 1))).1
  obtain ⟨t, matrix_linear_eq_lem_9940⟩ := IsAlgClosed.exists_pow_nat_eq (d / d') r.succ_pos
  have n' := e ▸ (map_ne_zero w.valuation).2 n
  simp only [map_mul, map_pow, e1, e2, add_assoc, pow_add _ i, mul_left_comm _ (_ ^ i), mul_comm _ (_ ^ i)] at e n'
  refine ⟨t, (pow_left_inj₀ zero_le zero_le r.succ_ne_zero).1 ?_⟩
  rw [← map_pow _ (κ t), ← map_pow κ, matrix_linear_eq_lem_9940, map_div₀, map_div₀, 
    eq_div_iff (show w.valuation (κ d') ≠ 0 from left_ne_zero_of_mul (right_ne_zero_of_mul n')), mul_comm]
  exact (mul_left_cancel₀ (left_ne_zero_of_mul n') e).symm
theorem core_arithmetic_eq_lem_236 (le : A ≤ m.Γ) (u : m.PolynomialRingsNs106 V w) {a b : T.R} (ha : a ∈ T.polynomial_rings_exists_lem A) (hb : b ∈ T.polynomial_rings_exists_lem A) (matrix_linear_eq_lem_4104 : b ≠ 0)
    (t : T.ι a / T.ι b ∈ w) : ∃ s ∈ m.B V A, ∃ r ∈ m.B V A, w.valuation (T.ι s) = 1 ∧ s * a = r * b := by
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (C b * Polynomial.X - C a)
  have ne : ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    (Polynomial.map_ne_zero_iff (T.ρ (g i)).injective).2 fun z => matrix_linear_eq_lem_4104 (by simpa using congrArg (coeff · 1) z)
  have mvpoly_poly_eq_lem_1986 := (map_ne_zero_iff _ inj_eq_lem_352).2 matrix_linear_eq_lem_4104
  have IsMvpolyPolyCoeffNeZeroPred : (∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R)).eval₂ T.ι (T.ι a / T.ι b) = 0 := by
    rw [eval₂_finset_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e, mul_div_cancel₀ _ mvpoly_poly_eq_lem_1986])]
  generalize ∏ i, (C b * Polynomial.X - C a).map (T.ρ (g i) : T.R →+* T.R) = P at k ne IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨j, hj, IsMatrixLinearLePred76⟩ := P.support.exists_max_image (fun n => w.valuation (T.ι (P.coeff n))) (support_nonempty.2 ne)
  obtain ⟨c, e1, -⟩ := h.mvpoly_poly_iff_lem_60 u (k j)
  have c0 := e1 ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ inj_eq_lem_352).2 (mem_support_iff.1 hj))
  have v : ∀ n, w.valuation (T.ι (c⁻¹ • P.coeff n)) = (w.valuation (T.ι (algebraMap AlgebraicNumbers T.R c)))⁻¹ * w.valuation (T.ι (P.coeff n)) :=
    fun n => by rw [Algebra.smul_def, map_mul, map_mul, ← RingHom.comp_apply, map_inv₀, map_inv₀]; rfl
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := TensorLiouvilleNs16.T.core_arithmetic_eq_lem_236 w ((m.A V ⊤).map T.ι) (by rintro _ ⟨x, q, rfl⟩; exact (u ⟨x, q⟩).1) t (P.natDegree + 1)
    (fun n => T.ι (c⁻¹ • P.coeff n)) (fun n => ⟨_, h.convex_measure_mem_lem_12 u ((SchemesCurvesNs450 m.Γ).smul_mem (k n) _) ((w.valuation_le_one_iff _).1 (by
      by_cases q : n ∈ P.support
      · rw [v]; exact inv_mul_le_one_of_le₀ (e1 ▸ IsMatrixLinearLePred76 n q) zero_le
      · simp [notMem_support_iff.1 q])), rfl⟩) (by
      simp only [Algebra.smul_def, map_mul, mul_assoc, ← Finset.mul_sum]; rw [← eval₂_eq_sum_range, IsMvpolyPolyCoeffNeZeroPred, mul_zero])
    ⟨j, Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj), by rw [v, e1, inv_mul_cancel₀ c0]⟩
  have key : ∀ y ∈ Subring.closure (insert (T.ι a / T.ι b) ((m.A V ⊤).map T.ι : Set T.Ω)), IsIntegral ((m.A V ⊤).map T.ι) y →
      ∃ r ∈ m.B V A, T.ι r = y := fun y q i => by
    have i' : IsIntegral (m.A V ⊤) y := polynomial_rings_prop_lem_1192 fun O o => core_arithmetic_mem_lem_168 i O (by rintro ⟨_, x, q, rfl⟩; exact o ⟨x, q⟩)
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := T.R) i'.tower_top
    refine ⟨r, m.val_exists_lem_148.2 ⟨fun g o => inj_eq_lem_352 ((matrix_linear_eq_lem_8470 (T.ρ g).toRingEquiv r).symm.trans ((Subring.closure_le
      (t := (T.ext (T.ρ g).toRingEquiv).toRingHom.eqLocus (.id _))).2 ?_ q)), isIntegral_algebraMap_iff.1 i'⟩, rfl⟩
    rintro _ (rfl | ⟨x, q, rfl⟩)
    · exact (map_div₀ _ _ _).trans (congrArg₂ _ ((matrix_linear_eq_lem_8470 _ _).trans (congrArg _ (ha g o))) ((matrix_linear_eq_lem_8470 _ _).trans (congrArg _ (hb g o))))
    · exact (matrix_linear_eq_lem_8470 _ _).trans (congrArg _ (m.artin_galois_mem_lem_1256 q g (le o)))
  obtain ⟨s, witt_subspace_le_lem_560, rfl⟩ := key s s1 witt_subspace_eq_lem_2272
  obtain ⟨r, r1, r2⟩ := key _ (mul_mem s1 (Subring.subset_closure (.inl rfl))) witt_subspace_eq_lem_3180
  exact ⟨s, witt_subspace_le_lem_560, r, r1, s2, inj_eq_lem_352 (by rw [map_mul, map_mul, r2, mul_assoc, div_mul_cancel₀ _ mvpoly_poly_eq_lem_1986])⟩
theorem core_arithmetic_eq_lem_90 (a : f ∈ T.polynomial_rings_exists_lem m.Γ) (i : IsIntegral (m.A V ⊤) f) : f ∈ m.A V ⊤ := let ⟨_, u⟩ := h.matrix_linear_dvd_of_ideal_prime_lem; h.convex_measure_mem_lem_12 u a (u.int i)
theorem den (hp : p.Prime) (f : T.R) : ∃ n : ℕ, IsIntegral (m.A V ⊤) (p ^ n * f) := by
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  choose N k using fun n => show ∃ N : ℕ, (p : T.R) ^ N * P.coeff n ∈ m.A V ⊤ by
    obtain ⟨d, t, -, e⟩ := h.cont_eq_lem (c n).1
    obtain ⟨N, q⟩ := schemes_curves_mem_of_prime_val_lem V hp h.polynomial_rings_eq_zero_of_inj_lem_4.1 (mem_algebraicClosure_iff.1 d.2)
    exact ⟨N, by simpa [e, Algebra.smul_def, mul_assoc] using mul_mem (m.matrix_linear_mem_lem_932 (c := p ^ N * d) (by simpa using q)) t.2⟩
  refine ⟨∑ n ∈ Finset.range P.natDegree, N n, schemes_curves_prop_of_poly_coeff_lem _ ((monic_scaleRoots_iff _).2 a) (fun n => ?_) (by
    rw [scaleRoots_eval_mul, b, mul_zero])⟩
  rw [coeff_scaleRoots]
  rcases lt_trichotomy n P.natDegree with l | rfl | l
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 l)).trans
      (Nat.le_mul_of_pos_right (∑ n ∈ Finset.range P.natDegree, N n) (Nat.sub_pos_of_lt l)))
    rw [← pow_mul, e, pow_add, ← mul_assoc, mul_comm (P.coeff n)]
    exact mul_mem (k n) (pow_mem (natCast_mem _ p) r)
  · simp [a]
  · simp [coeff_eq_zero_of_natDegree_lt l]
end CoreArithmeticNs3170

end PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644
