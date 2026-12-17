import Proofs.Polynomial.PolyFinrankLinearMap3

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem aux_sym_10403 (u : K[X][X]) (n : ℕ) :
    (polySumDef_37 u).coeff n = derivative (u.coeff n) := by
  rw [polySumDef_37, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem eq_of_poly_lem_62 (u v : K[X][X]) : polySumDef_37 (u * v) = polySumDef_37 u * v + u * polySumDef_37 v := by
  ext1 n
  simp only [aux_sym_10403, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private theorem eq_of_poly_lem_74 (f : K[X]) : polySumDef_37 (C f) = C (derivative f) := by
  ext1 n
  rw [aux_sym_10403, coeff_C, coeff_C]
  split_ifs <;> simp

private def polyDef_71 (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (poly_aux_2 G) fun u v => by
    have : polySumDef_37 (u + v) = polySumDef_37 u + polySumDef_37 v := by
      ext1 n; simp only [aux_sym_10403, coeff_add, derivative_add]
    simp only [poly_aux_2, this, derivative_add]
    ring

private theorem eq_of_poly_lem_298 (G u v : K[X][X]) :
    poly_aux_2 G (u * v) = poly_aux_2 G u * v + u * poly_aux_2 G v := by
  simp only [poly_aux_2, eq_of_poly_lem_62, derivative_mul]
  ring

private theorem eq_zero_of_poly_lem_27 (G : K[X][X]) : poly_aux_2 G G = 0 := by
  rw [poly_aux_2]
  ring

private theorem eq_of_poly_lem_271 (G : K[X][X]) (f : K[X]) :
    poly_aux_2 G (C f) = derivative G * C (derivative f) := by
  simp only [poly_aux_2, eq_of_poly_lem_74, derivative_C, mul_zero, sub_zero]

private theorem poly_eq_lem_20 (G u : K[X][X]) (k : ℕ) :
    poly_aux_2 G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * poly_aux_2 G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, eq_of_poly_lem_298, ih]; push_cast; ring

private theorem eq_zero_of_poly_lem_13 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) :
    poly_aux_2 G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, poly_eq_lem_20, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem of_poly_lem_203 {G w : K[X][X]} (h : G ∣ w) :
    G ∣ poly_aux_2 G w := by
  obtain ⟨v, rfl⟩ := h
  rw [eq_of_poly_lem_298, eq_zero_of_poly_lem_27, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem eq_of_poly_prime_lem_4 (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    poly_aux_2 G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [eq_of_poly_lem_298, eq_of_poly_lem_271, pow_mul', eq_zero_of_poly_lem_13 p]
  ring

end Derivation

private theorem ne_of_poly_prime_lem {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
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

private theorem poly_finset_ne_zero_of_prime_lem {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (h_step_16576 : G.Monic) (aux_sym_8921 : G.natDegree = N)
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
  let aux_sym_7260 : F[X] := G.map φ
  have h_step_4529 : aux_sym_7260.Monic := h_step_16576.map φ
  have h_step_44365 : Irreducible aux_sym_7260 := (h_step_16576.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible aux_sym_7260) := ⟨h_step_44365⟩
  let L := AdjoinRoot aux_sym_7260
  let ι : K[X][X] →+* L := (AdjoinRoot.mk aux_sym_7260).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk aux_sym_7260 (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ h_step_16576
  have h_step_33746 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk aux_sym_7260 ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root aux_sym_7260
  have hsep : aux_sym_7260.Separable := (separable_iff_derivative_ne_zero h_step_44365).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have aux_sym_2099 : minpoly F s = aux_sym_7260 :=
    (minpoly.eq_of_irreducible_of_monic h_step_44365 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      h_step_4529).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, aux_sym_2099]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top aux_sym_7260
  let pb := AdjoinRoot.powerBasis h_step_4529.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, h_step_16576.natDegree_map, aux_sym_8921]
  have h_step_52631 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    h_step_52631 ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_step_26665 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_step_31556 : ι X = s := by
      change AdjoinRoot.mk aux_sym_7260 ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, h_step_33746, h_step_31556, Algebra.smul_def, pow_mul]
  have h_step_26873 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [h_step_26665]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := h_step_26873 (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, h_step_33746, hf, sub_self])⟩
  · rw [← hι, h_step_26665] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have aux_sym_8036 : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := h_step_26873 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, h_step_33746, ← hf, mul_left_comm, mul_inv_cancel₀ aux_sym_8036, mul_one, sub_self]

theorem of_poly_prime_lem_6 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : PolyNormStruct p a N G b c Δ) (hp : 12 * a * N ^ 2
      < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * poly_aux_2 G R - R * poly_aux_2 G R' - derivative G * polyDef_127 p
      * R' ^ 2 := by
  intro aux_sym_2075
  have hpp : p.Prime := Fact.out
  have aux_sym_6804 : 0 < N := by have := hA.two_le; omega
  have h_step_16365 : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N aux_sym_6804)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd aux_sym_6804 h1) (by omega)
  have h_step_2695 : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have h_step_15045 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨h_step_26873, hind, hinv⟩ :=
    poly_finset_ne_zero_of_prime_lem p hA.monic hA.natDegree_eq hA.irreducible aux_sym_6804 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : poly_aux_2 G u =
      S ^ p * R' ^ k * (R' * poly_aux_2 G R - R * poly_aux_2 G R') := by
    rw [hu, show p - 1 = k + 1 by omega, eq_of_poly_lem_298, eq_zero_of_poly_lem_13 p,
      eq_of_poly_lem_298, poly_eq_lem_20]
    linear_combination (R * R' ^ k * poly_aux_2 G R' * S ^ p) * hcast
  have aux_sym_6793 : G ∣ poly_aux_2 G u - derivative G * polyDef_127 p * C n ^ p := by
    have e : poly_aux_2 G u - derivative G * polyDef_127 p * C n ^ p =
        S ^ p * R' ^ k * (R' * poly_aux_2 G R - R * poly_aux_2 G R' -
          derivative G * polyDef_127 p * R' ^ 2) +
          derivative G * polyDef_127 p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right aux_sym_2075 _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := h_step_26873 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have aux_sym_4295 : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have h_step_3251 : G ∣ C (h ^ p) * poly_aux_2 G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have h_step_12434 : poly_aux_2 G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact eq_zero_of_poly_lem_13 p G _
    have := of_poly_lem_203 aux_sym_4295
    have hsum := map_sum (polyDef_71 G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (polyDef_71 G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [polyDef_71, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, eq_of_poly_lem_298, hsum, h_step_12434, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => eq_of_poly_prime_lem_4 p G (f' i) i] at this
  have h_step_32319 : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (poly_aux_2 G u - derivative G * polyDef_127 p * C n ^ p) -
          (C (h ^ p) * poly_aux_2 G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [polyDef_127, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right aux_sym_6793 _) h_step_3251
  have aux_sym_10575 := (h_step_15045.dvd_or_dvd h_step_32319).resolve_left h_step_2695
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ aux_sym_10575) 0 aux_sym_6804
  simp only [e, ↓reduceIte] at h0
  exact ne_of_poly_prime_lem p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

end aux_sym_4781.AuxNs6255
