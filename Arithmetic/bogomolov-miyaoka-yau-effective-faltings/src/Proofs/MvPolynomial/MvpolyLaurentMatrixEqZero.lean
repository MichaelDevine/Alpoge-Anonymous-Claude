import Proofs.General.AuxLemmas707
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEqZero

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
open aux_sym_5167.aux_sym_7962.AuxNs3968 AuxNs204.MvpolyPowerSeriesNs3

variable {R : Type} [CommRing R]

private theorem coeff_aeval_eq_zero_of_mvpoly_lem_5 {a b K : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    (H : MvPolynomial (Fin 2) R) (hH : ∀ m ∈ H.support, m 0 * a + m 1 * b < K) :
    ∀ n ≤ -(K : ℤ), (aeval ![y, z] H).coeff n = 0 := by
  intro n hn
  rw [coeff_aeval_lem]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hlt : ((m 0 * a + m 1 * b : ℕ) : ℤ) < K := by exact_mod_cast hH m hm
  have h_step_16576 := LaurentSubmoduleNs5.of_laurent_lem_22 (of_laurent_lem_20 hy (m 0)) (of_laurent_lem_20 hz (m 1))
  rw [h_step_16576.2 n (by linarith), mul_zero]

private theorem coeff_aeval_eq_zero_of_mvpoly_lem_6 {a b : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    {F : MvPolynomial (Fin 2) R} (hF : mvpolyDef_251 a b F) : ∀ n : ℕ, a * b ≤ n → (aeval ![y, z] F).coeff (-(n : ℤ)) = 0 := by
  intro n hn
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hab : ((a * b : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  have h_step_7652 := coeff_aeval_eq_zero_of_mvpoly_lem_5 hy hz G (K := a * b) hF
  rw [hFG, map_add, map_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub, h_step_7652 _ (by linarith)]
  simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hza := of_laurent_lem_20 hz a
  have hyb : AuxNs2916 (a * b) (y ^ b) := Nat.mul_comm b a ▸ of_laurent_lem_20 hy b
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [hza.1, hyb.1, sub_self, add_zero]
  · have h' : ((a * b : ℕ) : ℤ) < n := by exact_mod_cast h
    rw [hza.2 _ (by linarith), hyb.2 _ (by linarith), sub_self, add_zero]

open Classical in
private def finsetDef_444 (a b : ℕ) : Finset ℕ :=
  (Finset.range (a * b)).filter fun n => ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n

open Classical in
private def auxDef_6517 (a b n : ℕ) : Fin 2 →₀ ℕ :=
  if h : ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n then h.choose else 0

private theorem aux_iff_lem_507 {a b n : ℕ} :
    n ∈ finsetDef_444 a b ↔ n < a * b ∧ ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n := by
  simp only [finsetDef_444, Finset.mem_filter, Finset.mem_range]

private theorem aux_eq_lem_3485 {a b n : ℕ} (hn : n ∈ finsetDef_444 a b) :
    auxDef_6517 a b n 0 * a + auxDef_6517 a b n 1 * b = n := by
  have h := (aux_iff_lem_507.1 hn).2
  unfold auxDef_6517
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

private def matrixDef_265 (a b : ℕ) (y z : R⸨X⸩) : Matrix (finsetDef_444 a b) (finsetDef_444 a b) R :=
  Matrix.of fun q p => (y ^ auxDef_6517 a b p 0 * z ^ auxDef_6517 a b p 1).coeff (-((q : ℕ) : ℤ))

private def laurentCoeffDef_4 (a b : ℕ) (y z : R⸨X⸩) : finsetDef_444 a b → R :=
  fun q => (z ^ a - y ^ b).coeff (-((q : ℕ) : ℤ))

private theorem det_eq_of_laurent_lem {a b : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) :
    (matrixDef_265 a b y z).det = 1 := by
  have h_step_16576 : ∀ p : finsetDef_444 a b,
      AuxNs2916 (p : ℕ) (y ^ auxDef_6517 a b p 0 * z ^ auxDef_6517 a b p 1) := by
    intro p
    have h := LaurentSubmoduleNs5.of_laurent_lem_22 (of_laurent_lem_20 hy (auxDef_6517 a b p 0))
      (of_laurent_lem_20 hz (auxDef_6517 a b p 1))
    rwa [aux_eq_lem_3485 p.2] at h
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun p _ => (h_step_16576 p).1
  · intro q p hpq
    have h : (p : ℕ) < q := hpq
    exact (h_step_16576 p).2 _ (by omega)

private def mvpolyLaurentMatrixDef (a b : ℕ) (y z : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  X 1 ^ a - X 0 ^ b + ∑ p : finsetDef_444 a b,
    monomial (auxDef_6517 a b p) (-(Matrix.mulVec (matrixDef_265 a b y z).adjugate (laurentCoeffDef_4 a b y z)) p)

private theorem of_laurent_lem_26 {a b : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) :
    mvpolyLaurentCoeffDef a b y z (mvpolyLaurentMatrixDef a b y z) := by
  set M := matrixDef_265 a b y z with hM
  set r := laurentCoeffDef_4 a b y z with hr
  set c := -(Matrix.mulVec M.adjugate r) with hc
  have h_step_17762 : Matrix.mulVec M c = -r := by
    rw [hc, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hM, det_eq_of_laurent_lem hy hz, one_smul,
      Matrix.one_mulVec]
  have hmono : ∀ (m : Fin 2 →₀ ℕ) (d : R), aeval ![y, z] (monomial m d) = d • (y ^ m 0 * z ^ m 1) := by
    intro m d
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, HahnSeries.algebraMap_apply']
    simp
  have h_step_47145 : aeval ![y, z] (mvpolyLaurentMatrixDef a b y z) =
      z ^ a - y ^ b + ∑ p : finsetDef_444 a b, c p • (y ^ auxDef_6517 a b p 0 * z ^ auxDef_6517 a b p 1) := by
    simp only [mvpolyLaurentMatrixDef, map_add, map_sub, map_pow, aeval_X, map_sum, hmono, hc, hM, hr]
    simp
  have h_step_19888 : mvpolyDef_251 a b (mvpolyLaurentMatrixDef a b y z) := by
    intro m hm
    have e : mvpolyLaurentMatrixDef a b y z - X 1 ^ a + X 0 ^ b =
        ∑ p : finsetDef_444 a b, monomial (auxDef_6517 a b p) (c p) := by
      show X 1 ^ a - X 0 ^ b + (∑ p : finsetDef_444 a b, monomial (auxDef_6517 a b p) (c p)) - X 1 ^ a + X 0 ^ b = _
      ring
    rw [e] at hm
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hp), aux_eq_lem_3485 p.2]
    exact (aux_iff_lem_507.1 p.2).1
  refine ⟨h_step_19888, fun i j => ?_⟩
  by_cases hn : i * a + j * b < a * b
  · have hq : i * a + j * b ∈ finsetDef_444 a b :=
      aux_iff_lem_507.2 ⟨hn, Finsupp.single 0 i + Finsupp.single 1 j, by simp⟩
    have h1 := congrFun h_step_17762 ⟨_, hq⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, hr, matrixDef_265, laurentCoeffDef_4, Matrix.of_apply] at h1
    rw [h_step_47145, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [show (∑ p : finsetDef_444 a b, c p * (y ^ auxDef_6517 a b p 0 * z ^ auxDef_6517 a b p 1).coeff
        (-((i * a + j * b : ℕ) : ℤ))) = -(z ^ a - y ^ b).coeff (-((i * a + j * b : ℕ) : ℤ)) by
      rw [← h1]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _]
    ring
  · exact coeff_aeval_eq_zero_of_mvpoly_lem_6 hy hz h_step_19888 _ (not_lt.1 hn)

private theorem aux_lt_lem_279 {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  omega

private theorem eq_of_mvpoly_laurent_lem_2 {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    {F F' : MvPolynomial (Fin 2) R} (hF : mvpolyLaurentCoeffDef a b y z F) (hF' : mvpolyLaurentCoeffDef a b y z F') : F = F' := by
  set D := F - F' with hD
  have key : D = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by rw [hD]; ring
  have aux_sym_8976 : ∀ m ∈ D.support, m 0 * a + m 1 * b < a * b := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact hF.1 m h
    · exact hF'.1 m h
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) D.support :=
    (lt_of_coprime_lem_2 hab).mono fun m hm => aux_lt_lem_279 (aux_sym_8976 m hm)
  by_contra aux_sym_8036
  have hD0 : D ≠ 0 := sub_ne_zero.2 aux_sym_8036
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup D.support
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
    (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have aux_sym_4295 := (coeff_aeval_eq_zero_of_mvpoly_lem_10 hy hz D
    (N := D.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  have aux_sym_6647 : (aeval ![y, z] D).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 0 := by
    rw [hD, map_sub, HahnSeries.coeff_sub, hF.2, hF'.2, sub_zero]
  rw [hmax] at aux_sym_4295
  rw [aux_sym_6647, Finset.sum_eq_single_of_mem (s := D.support.filter fun m' : Fin 2 →₀ ℕ =>
    m' 0 * a + m' 1 * b = m 0 * a + m 1 * b) m (Finset.mem_filter.2 ⟨hm, rfl⟩)] at aux_sym_4295
  · exact (MvPolynomial.mem_support_iff.1 hm) aux_sym_4295.symm
  · intro m' hm' aux_sym_8036
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm (Finset.mem_filter.1 hm').2) aux_sym_8036

private theorem coeff_le_of_laurent_ring_hom_lem_2 {R' : Type} [CommRing R'] (ρ : R →+* R') {k l M : ℕ} {u v : R⸨X⸩}
    {u' v' : R'⸨X⸩} (hu : ∀ n < -(k : ℤ), u.coeff n = 0) (aux_sym_6589 : ∀ n < -(l : ℤ), v.coeff n = 0)
    (hu' : ∀ n < -(k : ℤ), u'.coeff n = 0) (hv' : ∀ n < -(l : ℤ), v'.coeff n = 0)
    (h_step_22072 : ∀ w ≤ M, u'.coeff ((w : ℤ) - k) = ρ (u.coeff ((w : ℤ) - k)))
    (h_step_51869 : ∀ w ≤ M, v'.coeff ((w : ℤ) - l) = ρ (v.coeff ((w : ℤ) - l))) :
    ∀ w ≤ M, (u' * v').coeff ((w : ℤ) - (k + l : ℕ)) = ρ ((u * v).coeff ((w : ℤ) - (k + l : ℕ))) := by
  intro w hw
  rw [finset_coeff_mem_of_laurent_lem_3 hu' hv' w, finset_coeff_mem_of_laurent_lem_3 hu aux_sym_6589 w, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, h_step_22072 _ (by omega), h_step_51869 _ (by omega)]

private theorem coeff_le_of_laurent_ring_hom_lem {R' : Type} [CommRing R'] (ρ : R →+* R') {a M : ℕ} {y : R⸨X⸩} {y' : R'⸨X⸩}
    (hy : AuxNs2916 a y) (hy' : AuxNs2916 a y') (h : ∀ w ≤ M, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)))
    (n : ℕ) : ∀ w ≤ M, (y' ^ n).coeff ((w : ℤ) - (n * a : ℕ)) = ρ ((y ^ n).coeff ((w : ℤ) - (n * a : ℕ))) := by
  induction n with
  | zero =>
    intro w _
    rw [pow_zero, pow_zero, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact coeff_le_of_laurent_ring_hom_lem_2 ρ (of_laurent_lem_20 hy n).2 hy.2 (of_laurent_lem_20 hy' n).2 hy'.2 ih h

private theorem le_of_mvpoly_lem_72 {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : mvpolyDef_251 a b F) :
    ∀ m ∈ F.support, m 0 * a + m 1 * b ≤ a * b := by
  intro m hm
  by_contra hlt
  push Not at hlt
  have hG : m ∉ (F - X 1 ^ a + X 0 ^ b).support := fun h => by have := hF m h; omega
  rw [MvPolynomial.notMem_support_iff] at hG
  have h1 : Finsupp.single 1 a ≠ m := by
    rintro rfl
    simp at hlt
  have h0 : Finsupp.single 0 b ≠ m := by
    rintro rfl
    simp [mul_comm] at hlt
  rw [MvPolynomial.mem_support_iff] at hm
  exact hm (by simpa [coeff_X_pow, h1, h0] using hG)

private theorem of_mvpoly_laurent_lem_5 {a b : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    {F : MvPolynomial (Fin 2) R} (hF : mvpolyLaurentCoeffDef a b y z F) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (y' z' : R'⸨X⸩) (hy' : AuxNs2916 a y') (hz' : AuxNs2916 b z')
    (h : ∀ w ≤ a * b, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧
      z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) :
    mvpolyLaurentCoeffDef a b y' z' (map ρ F) := by
  have h_step_19888 : mvpolyDef_251 a b (map ρ F) := by
    intro m hm
    have e : map ρ F - X 1 ^ a + X 0 ^ b = map ρ (F - X 1 ^ a + X 0 ^ b) := by simp
    rw [e] at hm
    exact hF.1 m (MvPolynomial.support_map_subset _ _ hm)
  refine ⟨h_step_19888, fun i j => ?_⟩
  set n := i * a + j * b with hn
  by_cases hnab : a * b ≤ n
  · exact coeff_aeval_eq_zero_of_mvpoly_lem_6 hy' hz' h_step_19888 n hnab
  have hle := le_of_mvpoly_lem_72 hF.1
  have h_step_12338 : ∀ m ∈ F.support, (y' ^ m 0 * z' ^ m 1).coeff (-(n : ℤ)) =
      ρ ((y ^ m 0 * z ^ m 1).coeff (-(n : ℤ))) := by
    intro m hm
    have hk := hle m hm
    have h_step_16576 := LaurentSubmoduleNs5.of_laurent_lem_22 (of_laurent_lem_20 hy (m 0)) (of_laurent_lem_20 hz (m 1))
    have h_step_38947 := LaurentSubmoduleNs5.of_laurent_lem_22 (of_laurent_lem_20 hy' (m 0)) (of_laurent_lem_20 hz' (m 1))
    by_cases hnk : m 0 * a + m 1 * b < n
    · rw [h_step_16576.2 _ (by omega), h_step_38947.2 _ (by omega), map_zero]
    · have hw := coeff_le_of_laurent_ring_hom_lem_2 ρ (of_laurent_lem_20 hy (m 0)).2 (of_laurent_lem_20 hz (m 1)).2 (of_laurent_lem_20 hy' (m 0)).2
        (of_laurent_lem_20 hz' (m 1)).2 (coeff_le_of_laurent_ring_hom_lem ρ hy hy' (fun w hw => (h w hw).1) (m 0))
        (coeff_le_of_laurent_ring_hom_lem ρ hz hz' (fun w hw => (h w hw).2) (m 1)) (m 0 * a + m 1 * b - n) (by omega)
      have e : ((m 0 * a + m 1 * b - n : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ) = -(n : ℤ) := by
        push_cast [Nat.cast_sub (not_lt.1 hnk)]
        ring
      rw [e] at hw
      exact hw
  rw [coeff_aeval_lem, Finset.sum_subset (MvPolynomial.support_map_subset ρ F)]
  · rw [← map_zero ρ, ← hF.2 i j, coeff_aeval_lem, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.coeff_map, h_step_12338 m hm, map_mul]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

private theorem mvpoly_aeval_of_laurent_lem_2 {a b : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    {F : MvPolynomial (Fin 2) R} (hF : mvpolyDef_251 a b F) (t : R) (ht : a * t = 1) :
    AuxNs2916 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F)) := by
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hd : pderiv 1 F = C (a : R) * X 1 ^ (a - 1) + pderiv 1 G := by
    rw [hFG, map_add, map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    simp
  have hsupp : ∀ m ∈ (pderiv 1 G).support, m 0 * a + m 1 * b < (a - 1) * b := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      rw [h, zero_mul] at hm
      exact hm rfl
    have h1 := hF _ hm'
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    simp at h1
    rw [Nat.sub_mul, one_mul]
    have : m 0 * a + m 1 * b + b < a * b := by linarith
    omega
  have hE := coeff_aeval_eq_zero_of_mvpoly_lem_5 hy hz (pderiv 1 G) hsupp
  have h_step_9658 := of_laurent_lem_20 hz (a - 1)
  have aux_sym_1515 : aeval ![y, z] (pderiv 1 F) =
      HahnSeries.single 0 (a : R) * z ^ (a - 1) + aeval ![y, z] (pderiv 1 G) := by
    rw [hd, map_add, map_mul, aeval_C, map_pow, aeval_X, laurent_alg_hom_eq_lem_28]
    rfl
  refine ⟨?_, fun n hn => ?_⟩
  · rw [aux_sym_1515, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ le_rfl, h_step_9658.1]
    simp [mul_comm t, ht]
  · rw [aux_sym_1515, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ hn.le, h_step_9658.2 _ hn]
    simp

private theorem aux_lem_9357 {x y : ℕ} (h : x ≤ y) : ex x ≤ ex y := by
  unfold ex
  calc (x + 2) ^ (x + 2) ≤ (y + 2) ^ (x + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_5523 (s : ℕ) :
    2 + s * (s * (2 ^ ex (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1)) *
      2 ^ (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1) + 1))) ≤ 2 ^ ex^[3] s := by
  set S := 2 ^ (s + 1) * (s + 1) with hS
  set E := S * (S + 1) with hE
  have hS2 : 2 * (s + 1) ≤ S := Nat.mul_le_mul_right _ (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have h_step_18385 : S ≤ ex s := by
    unfold ex
    calc S ≤ (s + 2) ^ (s + 1) * (s + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = (s + 2) ^ (s + 2) := by ring
  have h_step_46127 : E + 1 ≤ ex (ex s) := by
    have h1 : E + 1 ≤ (ex s + 2) ^ 2 := by
      have : S + 1 ≤ ex s + 2 := by omega
      calc E + 1 ≤ (S + 1) ^ 2 := by rw [hE]; nlinarith
        _ ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left this _
    exact h1.trans (by unfold ex; exact Nat.pow_le_pow_right (by omega) (by omega))
  have h_step_25556 : ex (E + 1) ≤ ex^[3] s := aux_lem_9357 h_step_46127
  set X := ex E with hX
  have hX2 : E + 2 ≤ X := by
    rw [hX]; unfold ex
    calc E + 2 = (E + 2) ^ 1 := (pow_one _).symm
      _ ≤ (E + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_30506 : (E + 3) * X ≤ ex (E + 1) := by
    rw [hX]; unfold ex
    calc (E + 3) * (E + 2) ^ (E + 2) ≤ (E + 3) * (E + 3) ^ (E + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (E + 1 + 2) ^ (E + 1 + 2) := by ring
  have aux_sym_4200 : X + E + 1 + (2 * s + 1) ≤ ex^[3] s := by
    refine le_trans ?_ (h_step_30506.trans h_step_25556)
    nlinarith
  have hsq : 2 + s * s ≤ 2 ^ (2 * s + 1) := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h1
    have h3 : 2 ^ (2 * s + 1) = 2 * (2 ^ s * 2 ^ s) := by ring
    omega
  calc 2 + s * (s * (2 ^ X * 2 ^ (E + 1))) ≤ (2 + s * s) * 2 ^ (X + E + 1) := by
        have e : (2 : ℕ) ^ (X + E + 1) = 2 ^ X * 2 ^ (E + 1) := by rw [← pow_add, add_assoc]
        rw [e]
        have : 1 ≤ 2 ^ X * 2 ^ (E + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ ≤ 2 ^ (2 * s + 1) * 2 ^ (X + E + 1) := Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (X + E + 1 + (2 * s + 1)) := by ring
    _ ≤ 2 ^ ex^[3] s := Nat.pow_le_pow_right (by norm_num) aux_sym_4200

private theorem sum_le_of_finset_lem_129 (ν : RingSeminorm R) {ι : Type} (A : Finset ι) (f : ι → R) :
    ν (∑ i ∈ A, f i) ≤ ∑ i ∈ A, ν (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem coeff_le_of_laurent_lem_3 (aux_sym_9467 : auxDef_12900) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y z : R⸨X⸩}
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (aux_sym_3988 : aux_sym_5701 ν s y) (hzs : aux_sym_5701 ν s z) (hs : a * b ≤ s) (m : Fin 2 →₀ ℕ) :
    ν ((mvpolyLaurentMatrixDef a b y z).coeff m) ≤ 2 ^ ex^[3] s := by
  obtain ⟨h_step_13455, h_step_21135, -, -, aux_sym_6395⟩ := aux_sym_9467 R ν hν
  set S := 2 ^ (s + 1) * (s + 1) with h_step_38171
  set E := S * (S + 1) with h_step_41183
  have hsS : s ≤ S := le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_left _ (by positivity))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_5024 : ∀ (T : ℕ) (u v : R⸨X⸩), s ≤ T → aux_sym_5701 ν s u → aux_sym_5701 ν T v → aux_sym_5701 ν (2 * T + 1) (u * v) :=
    fun T u v hT hu aux_sym_6589 => (h_step_21135 T u ((h_step_21135 s u hu).1 T hT)).2.2.2.2.1 v aux_sym_6589
  have aux_sym_3753 : aux_sym_5701 ν s (1 : R⸨X⸩) := by
    have h := h_step_13455 s 0 1 (by omega) (hν.trans (one_le_pow₀ (by norm_num)))
    simpa using h
  have h_step_37774 : ∀ k, 2 * (2 ^ k * (s + 1) - 1) + 1 = 2 ^ (k + 1) * (s + 1) - 1 := by
    intro k
    have h1 : 1 ≤ 2 ^ k * (s + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have h2 : 2 ^ (k + 1) * (s + 1) = 2 * (2 ^ k * (s + 1)) := by ring
    omega
  have hle : ∀ k, s ≤ 2 ^ k * (s + 1) - 1 := by
    intro k
    have : s + 1 ≤ 2 ^ k * (s + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    omega
  have h_step_9902 : ∀ j, aux_sym_5701 ν (2 ^ j * (s + 1) - 1) (z ^ j) := by
    intro j
    induction j with
    | zero => simpa using aux_sym_3753
    | succ j ih =>
      rw [← h_step_37774, pow_succ']
      exact aux_sym_5024 _ _ _ (hle j) hzs ih
  have aux_sym_5406 : ∀ i j, aux_sym_5701 ν (2 ^ (i + j) * (s + 1) - 1) (y ^ i * z ^ j) := by
    intro i j
    induction i with
    | zero => simpa using h_step_9902 j
    | succ i ih =>
      rw [show i + 1 + j = i + j + 1 by ring, ← h_step_37774, pow_succ', mul_assoc]
      exact aux_sym_5024 _ _ _ (hle (i + j)) aux_sym_3988 ih
  have hmono : ∀ i j, i + j ≤ s + 1 → aux_sym_5701 ν S (y ^ i * z ^ j) := by
    intro i j hij
    refine (h_step_21135 _ _ (aux_sym_5406 i j)).1 S ?_
    have : 2 ^ (i + j) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) hij
    have : 2 ^ (i + j) * (s + 1) ≤ S := Nat.mul_le_mul_right _ this
    omega
  have h_step_36023 : ∀ u : R⸨X⸩, aux_sym_5701 ν S u → ∀ q : ℕ, q ≤ S → ν (u.coeff (-(q : ℤ))) ≤ 2 ^ E := by
    intro u hu q hq
    have h := hu.2 (S - q)
    rw [show ((S - q : ℕ) : ℤ) - S = -(q : ℤ) by push_cast [Nat.cast_sub hq]; ring] at h
    refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have aux_sym_8976 : ∀ p : finsetDef_444 a b, (p : ℕ) < a * b := fun p => (aux_iff_lem_507.1 p.2).1
  have hM : ∀ q p, ν (matrixDef_265 a b y z q p) ≤ 2 ^ E := by
    intro q p
    have hw := aux_eq_lem_3485 p.2
    have h0 : auxDef_6517 a b p 0 ≤ auxDef_6517 a b p 0 * a := Nat.le_mul_of_pos_right _ ha
    have h1 : auxDef_6517 a b p 1 ≤ auxDef_6517 a b p 1 * b := Nat.le_mul_of_pos_right _ hb
    have := aux_sym_8976 p
    have := aux_sym_8976 q
    exact h_step_36023 _ (hmono _ _ (by omega)) q (by omega)
  have haS : a ≤ s := le_trans (Nat.le_mul_of_pos_right _ hb) hs
  have h_step_23559 : b ≤ s := le_trans (Nat.le_mul_of_pos_left _ ha) hs
  have hr : ∀ q, ν (laurentCoeffDef_4 a b y z q) ≤ 2 ^ (E + 1) := by
    intro q
    have := aux_sym_8976 q
    have hz' : aux_sym_5701 ν S (z ^ a) := by simpa using hmono 0 a (by omega)
    have hy' : aux_sym_5701 ν S (y ^ b) := by simpa using hmono b 0 (by omega)
    simp only [laurentCoeffDef_4, HahnSeries.coeff_sub]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [pow_succ]
    linarith [h_step_36023 _ hz' q (by omega), h_step_36023 _ hy' q (by omega)]
  have hcard : Fintype.card (finsetDef_444 a b) ≤ s := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card fun n hn => Finset.mem_range.2 (aux_iff_lem_507.1 hn).1).trans ?_
    simpa using hs
  have hadj := (aux_sym_6395 (finsetDef_444 a b) (matrixDef_265 a b y z) E (hcard.trans (hsS.trans hSE)) hM).2
  set c := -(Matrix.mulVec (matrixDef_265 a b y z).adjugate (laurentCoeffDef_4 a b y z)) with hc
  have hcb : ∀ p, ν (c p) ≤ s * (2 ^ ex E * 2 ^ (E + 1)) := by
    intro p
    rw [hc, Pi.neg_apply, map_neg_eq_map]
    simp only [Matrix.mulVec, dotProduct]
    refine (sum_le_of_finset_lem_129 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ ex E * 2 ^ (E + 1)) fun q _ => ?_).trans ?_
    · exact (map_mul_le_mul ν _ _).trans (mul_le_mul (hadj p q) (hr q) (apply_nonneg ν _) (by positivity))
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hX : ∀ (i : Fin 2) (n : ℕ), ν ((X i ^ n : MvPolynomial (Fin 2) R).coeff m) ≤ 1 := by
    intro i n
    rw [coeff_X_pow]
    split_ifs
    · exact hν
    · simp
  have hF : (mvpolyLaurentMatrixDef a b y z).coeff m = ((X 1 ^ a : MvPolynomial (Fin 2) R).coeff m -
      (X 0 ^ b : MvPolynomial (Fin 2) R).coeff m) + ∑ p : finsetDef_444 a b, (monomial (auxDef_6517 a b p) (c p)).coeff m := by
    rw [mvpolyLaurentMatrixDef, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_sum]
    rfl
  have hsum : ν (∑ p : finsetDef_444 a b, (monomial (auxDef_6517 a b p) (c p)).coeff m) ≤
      s * (s * (2 ^ ex E * 2 ^ (E + 1))) := by
    refine (sum_le_of_finset_lem_129 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((s : ℝ) * (2 ^ ex E * 2 ^ (E + 1))) fun p _ => ?_).trans ?_
    · rw [coeff_monomial]
      split_ifs
      · exact hcb p
      · simp only [map_zero]; positivity
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hnum : (2 : ℝ) + s * (s * (2 ^ ex E * 2 ^ (E + 1))) ≤ 2 ^ ex^[3] s := by
    exact_mod_cast aux_le_lem_5523 s
  rw [hF]
  refine le_trans ?_ hnum
  refine (map_add_le_add ν _ _).trans (add_le_add ?_ hsum)
  refine (map_sub_le_add ν _ _).trans ?_
  linarith [hX 1 a, hX 0 b]

theorem aux_lem_23486 : auxDef_9773 := by
  intro aux_sym_9467 R _ a b y z ha hb hab hy hz
  refine ⟨⟨mvpolyLaurentMatrixDef a b y z, of_laurent_lem_26 hy hz,
    fun F hF => eq_of_mvpoly_laurent_lem_2 hab hy hz hF (of_laurent_lem_26 hy hz)⟩, fun F hF => ?_⟩
  obtain rfl := eq_of_mvpoly_laurent_lem_2 hab hy hz hF (of_laurent_lem_26 hy hz)
  refine ⟨fun R' _ ρ y' z' hy' hz' h => of_mvpoly_laurent_lem_5 hy hz hF ρ y' z' hy' hz' h,
    fun t ht => mvpoly_aeval_of_laurent_lem_2 hy hz hF.1 t ht, fun ν s hν aux_sym_3988 hzs hs m => ?_⟩
  exact coeff_le_of_laurent_lem_3 aux_sym_9467 ha hb ν s hν aux_sym_3988 hzs hs m

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
