import Proofs.Polynomial.PolyFinrankSubmodule9
import Proofs.Polynomial.PolyPrimeFinsetEq5
import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq17

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

section
variable {K : Type} [Field K]

private theorem eq_of_poly_lem_184 {G : K[X][X]} {t0 s0 : K} (h0 : polyEvalDef_24 G t0 s0 = 0)
    (u : K[X][X]) : polyEvalDef_24 (u %ₘ G) t0 s0 = polyEvalDef_24 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [polyEvalDef_24, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem AuxNs4748.of_poly_lem_4 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs aux_sym_626 R R' : K[X][X]} (h : AuxNs4748 p G b c Δ q qs aux_sym_626 R R') :
    AuxNs4748 p G b c Δ q qs aux_sym_626 (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem poly_coeff_eq_lem_26 (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem poly_of_coeff_lem_5 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    aux_sym_5568 a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have aux_sym_11024 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have aux_sym_8921 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_11024 (Int.natCast_nonneg a)]

private theorem alg_hom_norm_eq_lem_2 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem poly_ne_zero_lem_35 {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ aux_sym_4240 : K[X][X], G ∣ C h - H * aux_sym_4240 := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := alg_hom_norm_eq_lem_2 (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨aux_sym_4240, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨aux_sym_4240, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem aux_sym_5568.poly_aux_2 {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : aux_sym_5568 a n u) (hG : aux_sym_5568 a (a * N) G) :
    aux_sym_5568 a (n + a * N - a - 1) (poly_aux_2 G u) :=
  aux_sym_5568.aux_sym_60 ((hG.aux_sym_3250.mul hu.aux_sym_4671).mono (by linarith))
    ((hG.aux_sym_4671.mul hu.aux_sym_3250).mono (by linarith))

private theorem poly_lem_24 {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : aux_sym_5568 a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (aux_sym_5944 : aux_sym_5568 a n Z) : aux_sym_5568 a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (aux_sym_5568.aux_sym_10262 hG hN hwG aux_sym_5944).1
  rw [← e] at hw
  exact (aux_sym_5568.aux_sym_691 hh).mp (hw.mono (by linarith))

end

theorem poly_ne_zero_of_prime_eval_lem {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : PolyNormStruct p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (h_step_41509 : polyEvalDef_24 G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs aux_sym_626 R R' : K[X][X], AuxNs4748 p G b c Δ q qs aux_sym_626 R R' ∧
      polyDef_123 p a N (auxDef_12160 p N : ℤ) R R' ∧
      polyEvalDef_24 R t0 s0 + polyEvalDef_24 R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, aux_sym_626, R, R', hrep, ⟨h_step_25227, h_step_13876⟩, hR'⟩ := aux_lem_29846 hA hp
  have aux_sym_4153 : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((auxDef_12160 p N + 2 * a * N : ℕ) : ℤ) =
      auxDef_12160 p N + 2 * a * N := by push_cast; ring
  rw [hk] at h_step_25227 h_step_13876
  have aux_sym_8574 : aux_sym_5568 a ((p - 1 : ℕ) : ℤ) (polyDef_127 p : K[X][X]) := by
    have := aux_sym_5568.aux_sym_8920 (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have h_step_31686 := (h_step_25227.poly_aux_2 hA.fld_1079).aux_sym_60
    (((hA.fld_1079.aux_sym_3250.mul aux_sym_8574).mul h_step_13876).mono (by linarith))
  have h_step_16740 := h_step_13876.poly_aux_2 hA.fld_1079
  have h_step_21930 := hrep.poly_aux_2 hA
  obtain ⟨h, hh, aux_sym_4240, hHs⟩ := poly_ne_zero_lem_35 hA.monic hA.irreducible
    (of_poly_prime_lem_6 hA hp hR')
  have aux_sym_4939 : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have aux_sym_8921 (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic aux_sym_4939
  obtain ⟨m1, h_step_16186, hA1, h_step_36804⟩ :=
    poly_coeff_eq_lem_26 h ((C (Δ ^ p) * aux_sym_4240 * R') %ₘ G)
  obtain ⟨aux_sym_1112, aux_sym_5470, hA2, h_step_18911⟩ :=
    poly_coeff_eq_lem_26 h ((-(C (Δ ^ p) * aux_sym_4240 * poly_aux_2 G R')) %ₘ G)
  have h_step_27249 := poly_of_coeff_lem_5 (a := a) hh (aux_sym_8921 _) h_step_36804
  have h_step_38567 := poly_of_coeff_lem_5 (a := a) hh (aux_sym_8921 _) h_step_18911
  have d1 : G ∣ C h * m1 + h_step_16186 - C (Δ ^ p) * aux_sym_4240 * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * aux_sym_1112 + aux_sym_5470 + C (Δ ^ p) * aux_sym_4240 * poly_aux_2 G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * aux_sym_4240 * poly_aux_2 G R')) G
  have aux_sym_6612 := ((of_poly_lem_247.add (h_step_21930.aux_lem_454 (-m1))).add (hrep.aux_lem_454 (-aux_sym_1112))).of_poly_lem_4
  set aux_sym_4526 := poly_aux_2 G R - derivative G * polyDef_127 p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * aux_sym_4526 + -aux_sym_1112 * R) - (h_step_16186 * aux_sym_4526 + aux_sym_5470 * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 aux_sym_4526)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have aux_sym_4726 : G ∣ C h * (0 + -m1 * poly_aux_2 G R' + -aux_sym_1112 * R') -
      (h_step_16186 * poly_aux_2 G R' + aux_sym_5470 * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (poly_aux_2 G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have h_step_17079 := poly_lem_24 hA.monic hA.natDegree_eq hA.fld_1079 hh dX
    ((h_step_27249.mul h_step_31686).add ((h_step_38567.mul h_step_25227).mono (by linarith)))
  have h_step_46694 := poly_lem_24 hA.monic hA.natDegree_eq hA.fld_1079 hh aux_sym_4726
    ((h_step_27249.mul h_step_16740).add ((h_step_38567.mul h_step_13876).mono (by linarith)))
  by_cases aux_sym_6589 : polyEvalDef_24 R t0 s0 + polyEvalDef_24 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, aux_sym_626, R, R', hrep, ⟨h_step_25227.mono (by linarith), h_step_13876.mono (by linarith)⟩, aux_sym_6589⟩
  by_cases h_step_37899 : polyEvalDef_24 aux_sym_4526 t0 s0 + polyEvalDef_24 (poly_aux_2 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h_step_21930, ⟨h_step_31686.mono (by linarith), h_step_16740.mono (by linarith)⟩, h_step_37899⟩
  refine ⟨_, _, _, _, _, aux_sym_6612, ⟨h_step_17079.mono (by linarith), h_step_46694.mono (by linarith)⟩, ?_⟩
  rw [eq_of_poly_lem_184 h_step_41509, eq_of_poly_lem_184 h_step_41509]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [polyEvalDef_24, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz aux_sym_6589 h_step_37899
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_step_37899 + ((aux_sym_1112.eval (C s0)).eval t0) * aux_sym_6589

end aux_sym_4781.AuxNs6255
