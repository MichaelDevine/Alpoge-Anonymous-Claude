import Proofs.PolynomialRings.CurvesCombinatoricsGraphNs552

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem deriv_coeff_eq_lem_82 (u : K[X][X]) (n : ℕ) :
    (derivDef_132 u).coeff n = derivative (u.coeff n) := by
  rw [derivDef_132, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem deriv_coeff_eq_lem_14 (u v : K[X][X]) : derivDef_132 (u * v) = derivDef_132 u * v + u * derivDef_132 v := by
  ext1 n
  simp only [deriv_coeff_eq_lem_82, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private theorem deriv_coeff_lt_lem_6 (f : K[X]) : derivDef_132 (C f) = C (derivative f) := by
  ext1 n
  rw [deriv_coeff_eq_lem_82, coeff_C, coeff_C]
  split_ifs <;> simp

private def polynomialRingsDef_422 (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (derivDef_106 G) fun u v => by
    have : derivDef_132 (u + v) = derivDef_132 u + derivDef_132 v := by
      ext1 n; simp only [deriv_coeff_eq_lem_82, coeff_add, derivative_add]
    simp only [derivDef_106, this, derivative_add]
    ring

private theorem polynomial_rings_eq_lem_7128 (G u v : K[X][X]) :
    derivDef_106 G (u * v) = derivDef_106 G u * v + u * derivDef_106 G v := by
  simp only [derivDef_106, deriv_coeff_eq_lem_14, derivative_mul]
  ring

private theorem deriv_eq_zero_lem_80 (G : K[X][X]) : derivDef_106 G G = 0 := by
  rw [derivDef_106]
  ring

private theorem deriv_eq_lem_796 (G : K[X][X]) (f : K[X]) :
    derivDef_106 G (C f) = derivative G * C (derivative f) := by
  simp only [derivDef_106, deriv_coeff_lt_lem_6, derivative_C, mul_zero, sub_zero]

private theorem polynomial_rings_eq_lem_658 (G u : K[X][X]) (k : ℕ) :
    derivDef_106 G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * derivDef_106 G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, polynomial_rings_eq_lem_7128, ih]; push_cast; ring

private theorem polynomial_rings_eq_zero_of_prime_lem_2 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) :
    derivDef_106 G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, polynomial_rings_eq_lem_658, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem polynomial_rings_dvd_lem_40 {G w : K[X][X]} (h : G ∣ w) :
    G ∣ derivDef_106 G w := by
  obtain ⟨v, rfl⟩ := h
  rw [polynomial_rings_eq_lem_7128, deriv_eq_zero_lem_80, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem deriv_eq_of_prime_lem_12 (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    derivDef_106 G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [polynomial_rings_eq_lem_7128, deriv_eq_lem_796, pow_mul', polynomial_rings_eq_zero_of_prime_lem_2 p]
  ring

end Derivation

private theorem deriv_ne_of_prime_lem {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {m : K[X]} (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (coeff · (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact ⟨m.natDegree + 1, by zify [hp1]; ring⟩
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem sum_exists_of_deriv_prime_lem {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (h_step_hyp_18768 : G.Monic) (IsPolyCoeffNatDegLePred6 : G.natDegree = N)
    (hirr : Irreducible G) (hN : 0 < N) (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let MatrixLinearNs1836 : F[X] := G.map φ
  have h_step_hyp_5146 : MatrixLinearNs1836.Monic := h_step_hyp_18768.map φ
  have h_irred_hyp_80 : Irreducible MatrixLinearNs1836 := (h_step_hyp_18768.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible MatrixLinearNs1836) := ⟨h_irred_hyp_80⟩
  let L := AdjoinRoot MatrixLinearNs1836
  let ι : K[X][X] →+* L := (AdjoinRoot.mk MatrixLinearNs1836).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk MatrixLinearNs1836 (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ h_step_hyp_18768
  have h_step_hyp_38214 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk MatrixLinearNs1836 ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root MatrixLinearNs1836
  have hsep : MatrixLinearNs1836.Separable := (separable_iff_derivative_ne_zero h_irred_hyp_80).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have artin_galois_exists_of_submodule_matrix_lem : minpoly F s = MatrixLinearNs1836 :=
    (minpoly.eq_of_irreducible_of_monic h_irred_hyp_80 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      h_step_hyp_5146).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, artin_galois_exists_of_submodule_matrix_lem]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top MatrixLinearNs1836
  let pb := AdjoinRoot.powerBasis h_step_hyp_5146.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, h_step_hyp_18768.natDegree_map, IsPolyCoeffNatDegLePred6]
  have h_eq_hyp_9184 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    h_eq_hyp_9184 ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_step_hyp_30210 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_step_hyp_35778 : ι X = s := by
      change AdjoinRoot.mk MatrixLinearNs1836 ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, h_step_hyp_38214, h_step_hyp_35778, Algebra.smul_def, pow_mul]
  have h_mem_hyp_2074 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [h_step_hyp_30210]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := h_mem_hyp_2074 (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, h_step_hyp_38214, hf, sub_self])⟩
  · rw [← hι, h_step_hyp_30210] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have coeff_ne_zero_of_val_lem : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := h_mem_hyp_2074 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, h_step_hyp_38214, ← hf, mul_left_comm, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, mul_one, sub_self]

theorem deriv_dvd_of_prime_lem_4 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : DerivDerivIrredStruct p a N G b c Δ) (hp : 12 * a * N ^ 2
      < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * derivDef_106 G R - R * derivDef_106 G R' - derivative G * polynomialRingsDef_736 p
      * R' ^ 2 := by
  intro log_height_le_lem_26
  have hpp : p.Prime := Fact.out
  have val_fld_4070 : 0 < N := by have := hA.two_le; omega
  have h_lt_hyp_628 : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N val_fld_4070)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd val_fld_4070 h1) (by omega)
  have h_le_hyp_724 : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have h_eq_hyp_2620 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨h_mem_hyp_2074, hind, hinv⟩ :=
    sum_exists_of_deriv_prime_lem p hA.monic hA.natDegree_eq hA.irreducible val_fld_4070 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : derivDef_106 G u =
      S ^ p * R' ^ k * (R' * derivDef_106 G R - R * derivDef_106 G R') := by
    rw [hu, show p - 1 = k + 1 by omega, polynomial_rings_eq_lem_7128, polynomial_rings_eq_zero_of_prime_lem_2 p,
      polynomial_rings_eq_lem_7128, polynomial_rings_eq_lem_658]
    linear_combination (R * R' ^ k * derivDef_106 G R' * S ^ p) * hcast
  have artin_galois_eq_lem_6348 : G ∣ derivDef_106 G u - derivative G * polynomialRingsDef_736 p * C n ^ p := by
    have e : derivDef_106 G u - derivative G * polynomialRingsDef_736 p * C n ^ p =
        S ^ p * R' ^ k * (R' * derivDef_106 G R - R * derivDef_106 G R' -
          derivative G * polynomialRingsDef_736 p * R' ^ 2) +
          derivative G * polynomialRingsDef_736 p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right log_height_le_lem_26 _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := h_mem_hyp_2074 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have core_arithmetic_eq_of_matrix_lem_356 : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have h_le_hyp_918 : G ∣ C (h ^ p) * derivDef_106 G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have h_mvpoly_poly_ne_zero_hyp_6 : derivDef_106 G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact polynomial_rings_eq_zero_of_prime_lem_2 p G _
    have := polynomial_rings_dvd_lem_40 core_arithmetic_eq_of_matrix_lem_356
    have hsum := map_sum (polynomialRingsDef_422 G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (polynomialRingsDef_422 G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [polynomialRingsDef_422, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, polynomial_rings_eq_lem_7128, hsum, h_mvpoly_poly_ne_zero_hyp_6, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => deriv_eq_of_prime_lem_12 p G (f' i) i] at this
  have h_deriv_dvd_hyp : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (derivDef_106 G u - derivative G * polynomialRingsDef_736 p * C n ^ p) -
          (C (h ^ p) * derivDef_106 G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [polynomialRingsDef_736, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right artin_galois_eq_lem_6348 _) h_le_hyp_918
  have abelian_heights_not_of_deriv_coprime_lem := (h_eq_hyp_2620.dvd_or_dvd h_deriv_dvd_hyp).resolve_left h_le_hyp_724
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ abelian_heights_not_of_deriv_coprime_lem) 0 val_fld_4070
  simp only [e, ↓reduceIte] at h0
  exact deriv_ne_of_prime_lem p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

end ExplicitBounds.Curves
