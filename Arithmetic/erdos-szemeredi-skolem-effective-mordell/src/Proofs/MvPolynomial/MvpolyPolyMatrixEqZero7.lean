module
public import Proofs.MvPolynomial.MvpolyPolyIdeal5
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.AuxNs5268
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped Nat

theorem poly_aeval_eq_zero_of_mvpoly_lem_3 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (aux_sym_124 w u ω).IsPrime) (ω : ℂ)
    (hω : Polynomial.aeval ω Φ = 0) (r : Polynomial ℤ) (hr : Polynomial.aeval (aeval w u) r = 0) :
    Polynomial.aeval ω r = 0 := by
  by_contra aux_sym_8036
  have hmem : aux_sym_1546 ℂ (Polynomial.aeval u r) ∈ aux_sym_124 w u ω := by
    refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_algHom_apply]
    exact hr
  have h_step_31698 : aux_sym_1546 ℂ (Polynomial.aeval u r) = Polynomial.aeval (aux_sym_1546 ℂ u) r :=
    (Polynomial.aeval_algHom_apply (aux_sym_1546 ℂ (σ := ι)).toIntAlgHom u r).symm
  have hconst : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) = Polynomial.aeval (C ω : MvPolynomial ι ℂ) r :=
    (Polynomial.aeval_algHom_apply (C : ℂ →+* MvPolynomial ι ℂ).toIntAlgHom ω r).symm
  have hsub : aux_sym_1546 ℂ (Polynomial.aeval u r) - C (Polynomial.aeval ω r) ∈ aux_sym_124 w u ω := by
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ?_)
    rw [h_step_31698, hconst, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have hunit : IsUnit (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) := (Ne.isUnit aux_sym_8036).map C
  have h_step_4132 : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) ∈ aux_sym_124 w u ω := by
    simpa using (aux_sym_124 w u ω).sub_mem hmem hsub
  exact (hC ω hω).ne_top (Ideal.eq_top_of_isUnit_mem _ h_step_4132 hunit)

theorem aeval_of_mvpoly_poly_lem_5 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hΦ : Φ.Monic) (h_step_30616 : Polynomial.aeval u Φ ∈ aux_decl_31 w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (aux_sym_124 w u ω).IsPrime) (k : Type) [Field k] (ω : k)
    (hω : Polynomial.aeval ω Φ = 0) : auxDef_10650 (aeval w u) ω := by
  intro r hr
  set f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hsplit := (IsAlgClosed.splits (Φ.map f)).eq_prod_roots_of_monic (hΦ.map f)
  have hdvd : Φ ∣ r ^ (Φ.map f).roots.card := by
    rw [← Polynomial.map_dvd_map f f.injective_int hΦ]
    have h1 : ((Φ.map f).roots.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        ((Φ.map f).roots.map fun _ => r.map f).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      refine poly_aeval_eq_zero_of_mvpoly_lem_3 w u Φ hC a ?_ r hr
      rw [Polynomial.mem_roots (hΦ.map f).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ha
      exact ha
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit] at h1
    rwa [Polynomial.map_pow]
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hω
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

def mvpolyPolyFinsetDef_23 (p : Polynomial ℤ) : MvPolynomial Unit ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X () ^ i

theorem poly_aeval_eq_lem_15 {S : Type} [CommRing S] (p : Polynomial ℤ) (x : Unit → S) :
    aeval x (mvpolyPolyFinsetDef_23 p) = Polynomial.aeval (x ()) p := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [mvpolyPolyFinsetDef_23, map_sum, zsmul_eq_mul]

theorem of_poly_coeff_lem_2 (p : Polynomial ℤ) (n : ℕ) (aux_sym_8921 : p.natDegree ≤ n)
    (hc : ∀ i, (p.coeff i).natAbs ≤ 2 ^ n) : aux_sym_388 (3 * n + 1) (mvpolyPolyFinsetDef_23 p) := by
  have hX : aux_sym_388 1 (X () : MvPolynomial Unit ℤ) := (aux_lem_31905 Unit Unit 0 0 0 0).2.2.1 ()
  have h_step_12338 : ∀ i ∈ Finset.range (p.natDegree + 1),
      aux_sym_388 (2 * n) ((fun j => C (p.coeff j) * X () ^ j : ℕ → MvPolynomial Unit ℤ) i) := by
    intro i hi
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have h_step_8670 : aux_sym_388 n (C (p.coeff i) : MvPolynomial Unit ℤ) :=
      (aux_lem_31905 Unit Unit n 0 0 0).2.2.2.1 _ (hc i)
    have aux_sym_5406 : aux_sym_388 (i * 1) ((X () : MvPolynomial Unit ℤ) ^ i) :=
      (aux_lem_31905 Unit Unit 1 0 (X ()) 0).2.2.2.2.2.2.2.1 hX i
    have aux_sym_8200 := (aux_lem_31905 Unit Unit n (i * 1) (C (p.coeff i)) (X () ^ i)).2.2.2.2.2.2.1 h_step_8670 aux_sym_5406
    exact (aux_lem_31905 Unit Unit (n + i * 1) (2 * n) _ 0).1 (by omega) aux_sym_8200
  have hsum := ((aux_lem_31905 Unit ℕ (2 * n) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.range (p.natDegree + 1)) _ h_step_12338).1
  rw [Finset.card_range] at hsum
  exact (aux_lem_31905 Unit Unit _ (3 * n + 1) (mvpolyPolyFinsetDef_23 p) 0).1 (by omega) hsum

theorem poly_coeff_le_lem_35 (Φ : Polynomial ℤ) (g m i : ℕ) (aux_sym_8921 : Φ.natDegree ≤ g)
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

theorem poly_aeval_ne_zero_lem_8 {K : Type} [Field K] [CharZero K] (Φ : Polynomial ℤ)
    (hΦ : Φ.Monic) (x : K) : Polynomial.aeval x (Polynomial.derivative^[Φ.natDegree] Φ) ≠ 0 := by
  have aux_sym_8921 : (Polynomial.derivative^[Φ.natDegree] Φ).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative _ _).trans (by simp)
  rw [Polynomial.eq_C_of_natDegree_le_zero aux_sym_8921, Polynomial.coeff_iterate_derivative, zero_add,
    hΦ.coeff_natDegree, Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

theorem poly_aeval_ne_zero_lem_5 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {ζ : K} {ω : L}
    (hζ : IsIntegral ℤ ζ) (aux_sym_5102 : auxDef_10650 ζ ω) (q : Polynomial ℤ) (hq : Polynomial.aeval ζ q ≠ 0) :
    Polynomial.aeval ω q ≠ 0 := by
  intro h_step_54697
  have h_step_22549 : IsIntegral ℚ ζ := hζ.tower_top
  have aux_sym_2099 : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ
  have h_step_2164 : Polynomial.aeval ω (minpoly ℚ ζ) = 0 := by
    rw [aux_sym_2099, Polynomial.aeval_map_algebraMap]
    exact aux_sym_5102 _ (minpoly.aeval ℤ ζ)
  have heq : minpoly ℚ ζ = minpoly ℚ ω :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_step_22549) h_step_2164 (minpoly.monic h_step_22549)
  have hdvd : minpoly ℚ ω ∣ q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ ω (by rw [Polynomial.aeval_map_algebraMap]; exact h_step_54697)
  apply hq
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (heq ▸ hdvd) (minpoly.aeval ℚ ζ)

theorem aux_le_lem_7816 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : 3 * (g * g + g) + 3 ≤ G^[9] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g * g ≤ G^[1] g := hG.aux_sym_351 h0 h0
  have h2 : g * g + g ≤ G^[2] g := hG.aux_sym_266 (hG.up h1 (by norm_num)) (hG.up h0 (by norm_num))
  have h_step_16821 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have h3 : 3 * (g * g + g) ≤ G^[3] g := hG.aux_sym_351 h_step_16821 h2
  have h4 : 3 * (g * g + g) + 3 ≤ G^[4] g := hG.aux_sym_266 h3 (hG.up h_step_16821 (by norm_num))
  exact h4.trans (hG.aux_sym_3857 (by norm_num) le_rfl)

theorem aux_ne_zero_lem_754 (G : ℕ → ℕ) (hG : aux_sym_8606 G) (hS : AuxNs6858 G) (hL : AuxNs403 G) (E : AuxNs1828) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (Φ : Polynomial ℤ) (hw : E.AuxStruct302 g w) (hu : aux_sym_388 g u)
    (hΦ : Φ.Monic) (aux_sym_8921 : Φ.natDegree ≤ g) (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g)
    (h_step_30616 : Polynomial.aeval u Φ ∈ aux_decl_31 w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (aux_sym_124 w u ω).IsPrime) :
    ∃ c : Polynomial ℤ, Polynomial.aeval (aeval w u) c = 0 ∧ ∀ (k : Type) [Field k] (ω : k),
      ((G^[10] g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → Polynomial.aeval ω (Polynomial.derivative c) ≠ 0 := by
  classical
  have h_step_38049 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact h_step_30616
  have hint : IsIntegral ℤ (aeval w u) := ⟨Φ, hΦ, h_step_38049⟩
  have hex : ∃ m, Polynomial.aeval (aeval w u) (Polynomial.derivative^[m] Φ) ≠ 0 :=
    ⟨Φ.natDegree, poly_aeval_ne_zero_lem_8 Φ hΦ _⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    exact hspec h_step_38049
  refine ⟨Polynomial.derivative^[Nat.find hex - 1] Φ, ?_, ?_⟩
  · by_contra aux_sym_8036
    have := Nat.find_min' hex aux_sym_8036
    omega
  have aux_sym_2511 : Polynomial.derivative (Polynomial.derivative^[Nat.find hex - 1] Φ) =
      Polynomial.derivative^[Nat.find hex] Φ := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  rw [aux_sym_2511]
  set D := Polynomial.derivative^[Nat.find hex] Φ with hD
  have h_step_41879 : Polynomial.aeval (aeval w u) D ≠ 0 := Nat.find_spec hex
  have h_step_48632 : ∀ x : Unit → ℂ, ∃ j, aeval x (![mvpolyPolyFinsetDef_23 Φ, mvpolyPolyFinsetDef_23 D] j) ≠ 0 := by
    intro x
    by_cases hx : Polynomial.aeval (x ()) Φ = 0
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, poly_aeval_eq_lem_15]
      exact poly_aeval_ne_zero_lem_5 hint (aeval_of_mvpoly_poly_lem_5 w u Φ hΦ h_step_30616 hC ℂ (x ()) hx) D h_step_41879
    · exact ⟨0, by simpa [poly_aeval_eq_lem_15] using hx⟩
  have h_step_53089 : aux_sym_388 (3 * (g * g + g) + 3) (mvpolyPolyFinsetDef_23 Φ) :=
    (aux_lem_31905 Unit Unit _ _ (mvpolyPolyFinsetDef_23 Φ) 0).1 (by omega)
      (of_poly_coeff_lem_2 Φ (g * g + g) (by omega)
        fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_step_34884 : aux_sym_388 (3 * (g * g + g) + 3) (mvpolyPolyFinsetDef_23 D) :=
    (aux_lem_31905 Unit Unit _ _ (mvpolyPolyFinsetDef_23 D) 0).1 (by omega)
      (of_poly_coeff_lem_2 D (g * g + g) ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
        fun i => poly_coeff_le_lem_35 Φ g _ i aux_sym_8921 hcoeff)
  have hmem := hL.2.2.2.1 (3 * (g * g + g) + 3) Unit (Fin 2) ![mvpolyPolyFinsetDef_23 Φ, mvpolyPolyFinsetDef_23 D]
    (by simp) (by intro j; fin_cases j; exacts [h_step_53089, h_step_34884]) h_step_48632
  intro k _ ω h_step_34820 h_step_5679 hz
  have hle : Ideal.span (Set.range ![mvpolyPolyFinsetDef_23 Φ, mvpolyPolyFinsetDef_23 D]) ≤
      RingHom.ker (aeval (fun _ : Unit => ω) : MvPolynomial Unit ℤ →ₐ[ℤ] k) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    fin_cases j <;> simp [poly_aeval_eq_lem_15, h_step_5679, hz]
  have h0 : (((G (3 * (g * g + g) + 3))! : ℕ) : k) = 0 := by
    have := (RingHom.mem_ker).1 (hle hmem)
    simpa using this
  apply h_step_34820
  have hs : G (3 * (g * g + g) + 3) ≤ G^[10] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 (aux_le_lem_7816 hG g)
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hs
  rw [hq, Nat.cast_mul, h0, zero_mul]

end aux_sym_5167.AuxNs2876.AuxNs5268
