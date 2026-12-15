module
public import Proofs.PolynomialRings.PolynomialRingsNs1762LocAbelianHeights36
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped Nat

theorem poly_eq_zero_of_mvpoly_lem_6 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (abs_le_lem_6 w u ω).IsPrime) (ω : ℂ)
    (hω : Polynomial.aeval ω Φ = 0) (r : Polynomial ℤ) (hr : Polynomial.aeval (aeval w u) r = 0) :
    Polynomial.aeval ω r = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hmem : mvpolyPolyIdealDef_42 ℂ (Polynomial.aeval u r) ∈ abs_le_lem_6 w u ω := by
    refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_algHom_apply]
    exact hr
  have h_mem_hyp_2456 : mvpolyPolyIdealDef_42 ℂ (Polynomial.aeval u r) = Polynomial.aeval (mvpolyPolyIdealDef_42 ℂ u) r :=
    (Polynomial.aeval_algHom_apply (mvpolyPolyIdealDef_42 ℂ (σ := ι)).toIntAlgHom u r).symm
  have hconst : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) = Polynomial.aeval (C ω : MvPolynomial ι ℂ) r :=
    (Polynomial.aeval_algHom_apply (C : ℂ →+* MvPolynomial ι ℂ).toIntAlgHom ω r).symm
  have hsub : mvpolyPolyIdealDef_42 ℂ (Polynomial.aeval u r) - C (Polynomial.aeval ω r) ∈ abs_le_lem_6 w u ω := by
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ?_)
    rw [h_mem_hyp_2456, hconst, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have hunit : IsUnit (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) := (Ne.isUnit coeff_ne_zero_of_val_lem).map C
  have h_mvpoly_poly_mem_hyp : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) ∈ abs_le_lem_6 w u ω := by
    simpa using (abs_le_lem_6 w u ω).sub_mem hmem hsub
  exact (hC ω hω).ne_top (Ideal.eq_top_of_isUnit_mem _ h_mvpoly_poly_mem_hyp hunit)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_120 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hΦ : Φ.Monic) (h_poly_mem_hyp_4 : Polynomial.aeval u Φ ∈ primePrimeDef w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (abs_le_lem_6 w u ω).IsPrime) (k : Type) [Field k] (ω : k)
    (hω : Polynomial.aeval ω Φ = 0) : IsMvpolyPolyEqZeroPred44 (aeval w u) ω := by
  intro r hr
  set f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hsplit := (IsAlgClosed.splits (Φ.map f)).eq_prod_roots_of_monic (hΦ.map f)
  have hdvd : Φ ∣ r ^ (Φ.map f).roots.card := by
    rw [← Polynomial.map_dvd_map f f.injective_int hΦ]
    have h1 : ((Φ.map f).roots.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        ((Φ.map f).roots.map fun _ => r.map f).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      refine poly_eq_zero_of_mvpoly_lem_6 w u Φ hC a ?_ r hr
      rw [Polynomial.mem_roots (hΦ.map f).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ha
      exact ha
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit] at h1
    rwa [Polynomial.map_pow]
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hω
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

def mvpolyPolyCoeffDef_54 (p : Polynomial ℤ) : MvPolynomial Unit ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X () ^ i

theorem poly_eq_lem_134 {S : Type} [CommRing S] (p : Polynomial ℤ) (x : Unit → S) :
    aeval x (mvpolyPolyCoeffDef_54 p) = Polynomial.aeval (x ()) p := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [mvpolyPolyCoeffDef_54, map_sum, zsmul_eq_mul]

theorem combinatorics_graph_prop_of_poly_coeff_lem_2 (p : Polynomial ℤ) (n : ℕ) (IsPolyCoeffNatDegLePred6 : p.natDegree ≤ n)
    (hc : ∀ i, (p.coeff i).natAbs ≤ 2 ^ n) : Bounded2 (3 * n + 1) (mvpolyPolyCoeffDef_54 p) := by
  have hX : Bounded2 1 (X () : MvPolynomial Unit ℤ) := (combinatorics_graph_eq_lem_6106 Unit Unit 0 0 0 0).2.2.1 ()
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (p.natDegree + 1),
      Bounded2 (2 * n) ((fun j => C (p.coeff j) * X () ^ j : ℕ → MvPolynomial Unit ℤ) i) := by
    intro i hi
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have h_step_hyp_9860 : Bounded2 n (C (p.coeff i) : MvPolynomial Unit ℤ) :=
      (combinatorics_graph_eq_lem_6106 Unit Unit n 0 0 0).2.2.2.1 _ (hc i)
    have deriv_coeff_nat_deg_le_lem_6 : Bounded2 (i * 1) ((X () : MvPolynomial Unit ℤ) ^ i) :=
      (combinatorics_graph_eq_lem_6106 Unit Unit 1 0 (X ()) 0).2.2.2.2.2.2.2.1 hX i
    have mvpoly_poly_tot_deg_le_lem_206 := (combinatorics_graph_eq_lem_6106 Unit Unit n (i * 1) (C (p.coeff i)) (X () ^ i)).2.2.2.2.2.2.1 h_step_hyp_9860 deriv_coeff_nat_deg_le_lem_6
    exact (combinatorics_graph_eq_lem_6106 Unit Unit (n + i * 1) (2 * n) _ 0).1 (by omega) mvpoly_poly_tot_deg_le_lem_206
  have hsum := ((combinatorics_graph_eq_lem_6106 Unit ℕ (2 * n) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.range (p.natDegree + 1)) _ h_abs_hyp_36).1
  rw [Finset.card_range] at hsum
  exact (combinatorics_graph_eq_lem_6106 Unit Unit _ (3 * n + 1) (mvpolyPolyCoeffDef_54 p) 0).1 (by omega) hsum

theorem poly_deriv_coeff_le_lem_2 (Φ : Polynomial ℤ) (g m i : ℕ) (IsPolyCoeffNatDegLePred6 : Φ.natDegree ≤ g)
    (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) :
    ((Polynomial.derivative^[m] Φ).coeff i).natAbs ≤ 2 ^ (g * g + g) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases h : i + m ≤ Φ.natDegree
  · have hg : g < 2 ^ g := Nat.lt_two_pow_self
    have h1 : (i + m).descFactorial m ≤ 2 ^ (g * g) :=
      calc (i + m).descFactorial m ≤ (i + m) ^ m := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ m := Nat.pow_le_pow_left (by omega) m
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    calc (i + m).descFactorial m * (Φ.coeff (i + m)).natAbs ≤ 2 ^ (g * g) * 2 ^ g :=
          Nat.mul_le_mul h1 (hcoeff _)
      _ = 2 ^ (g * g + g) := (pow_add 2 _ _).symm
  · rw [not_le] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

theorem poly_deriv_nat_deg_ne_zero_lem {K : Type} [Field K] [CharZero K] (Φ : Polynomial ℤ)
    (hΦ : Φ.Monic) (x : K) : Polynomial.aeval x (Polynomial.derivative^[Φ.natDegree] Φ) ≠ 0 := by
  have IsPolyCoeffNatDegLePred6 : (Polynomial.derivative^[Φ.natDegree] Φ).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative _ _).trans (by simp)
  rw [Polynomial.eq_C_of_natDegree_le_zero IsPolyCoeffNatDegLePred6, Polynomial.coeff_iterate_derivative, zero_add,
    hΦ.coeff_natDegree, Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

theorem poly_ne_zero_lem_8 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {ζ : K} {ω : L}
    (hζ : IsIntegral ℤ ζ) (witt_subspace_prop_of_mvpoly_poly_lem_138 : IsMvpolyPolyEqZeroPred44 ζ ω) (q : Polynomial ℤ) (hq : Polynomial.aeval ζ q ≠ 0) :
    Polynomial.aeval ω q ≠ 0 := by
  intro h_step_hyp_61806
  have h_step_hyp_25500 : IsIntegral ℚ ζ := hζ.tower_top
  have artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ
  have h_step_hyp_2520 : Polynomial.aeval ω (minpoly ℚ ζ) = 0 := by
    rw [artin_galois_exists_of_submodule_matrix_lem, Polynomial.aeval_map_algebraMap]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ (minpoly.aeval ℤ ζ)
  have heq : minpoly ℚ ζ = minpoly ℚ ω :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_step_hyp_25500) h_step_hyp_2520 (minpoly.monic h_step_hyp_25500)
  have hdvd : minpoly ℚ ω ∣ q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ ω (by rw [Polynomial.aeval_map_algebraMap]; exact h_step_hyp_61806)
  apply hq
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (heq ▸ hdvd) (minpoly.aeval ℚ ζ)

theorem combinatorics_graph_le_lem_2306 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : 3 * (g * g + g) + 3 ≤ G^[9] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g * g ≤ G^[1] g := hG.tensor_liouville_le_lem_8 h0 h0
  have h2 : g * g + g ≤ G^[2] g := hG.log_le_lem_14 (hG.up h1 (by norm_num)) (hG.up h0 (by norm_num))
  have h_step_hyp_19020 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have h3 : 3 * (g * g + g) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 h_step_hyp_19020 h2
  have h4 : 3 * (g * g + g) + 3 ≤ G^[4] g := hG.log_le_lem_14 h3 (hG.up h_step_hyp_19020 (by norm_num))
  exact h4.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)

theorem poly_eq_zero_of_mvpoly_lem_4 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hS : ConvexMeasureNs2232 G) (hL : PolynomialRingsNs100 G) (E : ArtinGaloisNs758) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (Φ : Polynomial ℤ) (hw : E.ConvexMeasureNs1988 g w) (hu : Bounded2 g u)
    (hΦ : Φ.Monic) (IsPolyCoeffNatDegLePred6 : Φ.natDegree ≤ g) (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g)
    (h_poly_mem_hyp_4 : Polynomial.aeval u Φ ∈ primePrimeDef w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (abs_le_lem_6 w u ω).IsPrime) :
    ∃ c : Polynomial ℤ, Polynomial.aeval (aeval w u) c = 0 ∧ ∀ (k : Type) [Field k] (ω : k),
      ((G^[10] g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → Polynomial.aeval ω (Polynomial.derivative c) ≠ 0 := by
  classical
  have h_poly_hyp_72 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact h_poly_mem_hyp_4
  have hint : IsIntegral ℤ (aeval w u) := ⟨Φ, hΦ, h_poly_hyp_72⟩
  have hex : ∃ m, Polynomial.aeval (aeval w u) (Polynomial.derivative^[m] Φ) ≠ 0 :=
    ⟨Φ.natDegree, poly_deriv_nat_deg_ne_zero_lem Φ hΦ _⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    exact hspec h_poly_hyp_72
  refine ⟨Polynomial.derivative^[Nat.find hex - 1] Φ, ?_, ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    have := Nat.find_min' hex coeff_ne_zero_of_val_lem
    omega
  have diff_deriv_eq_lem_12 : Polynomial.derivative (Polynomial.derivative^[Nat.find hex - 1] Φ) =
      Polynomial.derivative^[Nat.find hex] Φ := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  rw [diff_deriv_eq_lem_12]
  set D := Polynomial.derivative^[Nat.find hex] Φ with hD
  have h_step_hyp_47382 : Polynomial.aeval (aeval w u) D ≠ 0 := Nat.find_spec hex
  have h_step_hyp_54926 : ∀ x : Unit → ℂ, ∃ j, aeval x (![mvpolyPolyCoeffDef_54 Φ, mvpolyPolyCoeffDef_54 D] j) ≠ 0 := by
    intro x
    by_cases hx : Polynomial.aeval (x ()) Φ = 0
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, poly_eq_lem_134]
      exact poly_ne_zero_lem_8 hint (combinatorics_graph_prop_of_mvpoly_poly_lem_120 w u Φ hΦ h_poly_mem_hyp_4 hC ℂ (x ()) hx) D h_step_hyp_47382
    · exact ⟨0, by simpa [poly_eq_lem_134] using hx⟩
  have h_step_hyp_59980 : Bounded2 (3 * (g * g + g) + 3) (mvpolyPolyCoeffDef_54 Φ) :=
    (combinatorics_graph_eq_lem_6106 Unit Unit _ _ (mvpolyPolyCoeffDef_54 Φ) 0).1 (by omega)
      (combinatorics_graph_prop_of_poly_coeff_lem_2 Φ (g * g + g) (by omega)
        fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_step_hyp_39484 : Bounded2 (3 * (g * g + g) + 3) (mvpolyPolyCoeffDef_54 D) :=
    (combinatorics_graph_eq_lem_6106 Unit Unit _ _ (mvpolyPolyCoeffDef_54 D) 0).1 (by omega)
      (combinatorics_graph_prop_of_poly_coeff_lem_2 D (g * g + g) ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
        fun i => poly_deriv_coeff_le_lem_2 Φ g _ i IsPolyCoeffNatDegLePred6 hcoeff)
  have hmem := hL.2.2.2.1 (3 * (g * g + g) + 3) Unit (Fin 2) ![mvpolyPolyCoeffDef_54 Φ, mvpolyPolyCoeffDef_54 D]
    (by simp) (by intro j; fin_cases j; exacts [h_step_hyp_59980, h_step_hyp_39484]) h_step_hyp_54926
  intro k _ ω h_le_hyp_9768 h_step_hyp_6502 hz
  have hle : Ideal.span (Set.range ![mvpolyPolyCoeffDef_54 Φ, mvpolyPolyCoeffDef_54 D]) ≤
      RingHom.ker (aeval (fun _ : Unit => ω) : MvPolynomial Unit ℤ →ₐ[ℤ] k) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    fin_cases j <;> simp [poly_eq_lem_134, h_step_hyp_6502, hz]
  have h0 : (((G (3 * (g * g + g) + 3))! : ℕ) : k) = 0 := by
    have := (RingHom.mem_ker).1 (hle hmem)
    simpa using this
  apply h_le_hyp_9768
  have hs : G (3 * (g * g + g) + 3) ≤ G^[10] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 (combinatorics_graph_le_lem_2306 hG g)
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hs
  rw [hq, Nat.cast_mul, h0, zero_mul]

end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
