module

public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem polynomial_rings_exists_lem_564 {R R' : Subalgebra L K} (hfg : R'.FG) (hK : IsFractionRing R K) :
    ∃ h : R, h ≠ 0 ∧ ∀ a ∈ R', ∃ (k : ℕ) (r : R), a * (h : K) ^ k = r := by
  classical
  obtain ⟨t, ht⟩ := hfg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) t
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  intro a ha
  rw [← ht] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r, hr⟩ := hb x hx
    refine ⟨1, r, ?_⟩
    rw [pow_one, mul_comm]
    rw [Algebra.smul_def] at hr
    exact hr.symm
  | algebraMap c => exact ⟨0, algebraMap L R c, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, r, hr⟩ := hx
    obtain ⟨l, r', hr'⟩ := hy
    refine ⟨k + l, r * (b : R) ^ l + r' * (b : R) ^ k, ?_⟩
    push_cast
    rw [← hr, ← hr']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨k, r, hr⟩ := hx
    obtain ⟨l, r', hr'⟩ := hy
    refine ⟨k + l, r * r', ?_⟩
    push_cast
    rw [← hr, ← hr']
    ring

private theorem mvpoly_poly_exists_lem_278 {g : ℕ} {R : Subalgebra L K} (x : Fin g → R)
    (hx : IsTranscendenceBasis L fun j => (x j : K)) (h : R) (hh : h ≠ 0) :
    ∃ (b : MvPolynomial (Fin g) L) (c : R), b ≠ 0 ∧ h * c = aeval x b := by
  classical
  set A := Algebra.adjoin L (Set.range fun j => (x j : K))
  have halg : IsAlgebraic A (h : K) := hx.isAlgebraic.isAlgebraic _
  have h_ne_zero_hyp_754 : (h : K) ≠ 0 := fun h0 => hh (Subtype.ext h0)
  obtain ⟨q, polynomial_rings_eq_lem_1442, hq⟩ :=
    halg.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero h_ne_zero_hyp_754)
  have h_step_hyp_11562 : A ≤ R := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (x j).2)
  let ι : A →+* R := (Subalgebra.inclusion h_step_hyp_11562).toRingHom
  have hcomp : (R.val : R →+* K).comp ι = algebraMap A K := by
    ext a
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (q.map ι).eval h = 0 := by
    apply Subtype.val_injective
    have e := Polynomial.hom_eval₂ q ι (R.val : R →+* K) h
    rw [Polynomial.eval_map]
    change (R.val : R →+* K) (Polynomial.eval₂ ι h q) = 0
    rw [e, hcomp]
    exact hq
  have hdvd : h ∣ ι (q.coeff 0) := by
    have d := map_dvd (Polynomial.evalRingHom h) (Polynomial.X_dvd_sub_C (p := q.map ι))
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C, matrix_linear_eq_of_mvpoly_poly_lem_12,
      Polynomial.coeff_map, zero_sub, dvd_neg] at d
    exact d
  obtain ⟨c, hc⟩ := hdvd
  have hmem : ((q.coeff 0 : A) : K) ∈
      (aeval fun j => (x j : K) : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact (q.coeff 0).2
  obtain ⟨b, hb⟩ := hmem
  refine ⟨b, c, ?_, ?_⟩
  · rintro rfl
    apply polynomial_rings_eq_lem_1442
    apply Subtype.val_injective
    rw [← hb, map_zero]
    rfl
  · apply Subtype.val_injective
    rw [← hc]
    change ((q.coeff 0 : A) : K) = R.val (aeval x b)
    rw [MvPolynomial.comp_aeval_apply]
    exact hb.symm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {g : ℕ} {R : Subalgebra L K} (x : Fin g → R)
    (b : MvPolynomial (Fin g) L) (φ : R →+* ℂ) (s : L →+* ℂ) (hs : φ.comp (algebraMap L R) = s)
    (z : Fin g → ℂ) (hz : ∀ j, φ (x j) = z j) : φ (aeval x b) = eval z (map s b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval_map, hs]
  congr 1
  funext j
  exact hz j

private theorem polynomial_rings_eq_lem_2138 {R R' : Subalgebra L K} (hle : R ≤ R') (h : R) (φ : R →+* ℂ)
    (hφ : φ h ≠ 0) (ψ : R' →+* ℂ) (hψ : ψ.comp (Subalgebra.inclusion hle).toRingHom = φ) (a : R')
    (k : ℕ) (r : R) (matrix_linear_eq_zero_lem_1486 : (a : K) * (h : K) ^ k = r) : ψ a = φ r / φ h ^ k := by
  have e : a * (Subalgebra.inclusion hle h) ^ k = Subalgebra.inclusion hle r := by
    apply Subtype.val_injective
    simpa using matrix_linear_eq_zero_lem_1486
  have e2 := congrArg ψ e
  rw [map_mul, map_pow] at e2
  have h_integrable_hyp_106 : ψ (Subalgebra.inclusion hle h) = φ h := by rw [← hψ]; rfl
  have h_step_hyp_11716 : ψ (Subalgebra.inclusion hle r) = φ r := by rw [← hψ]; rfl
  rw [h_integrable_hyp_106, h_step_hyp_11716] at e2
  rw [eq_div_iff (pow_ne_zero _ hφ)]
  exact e2

private theorem convex_measure_nonempty_lem {R R' : Subalgebra L K} (hle : R ≤ R') (h : R)
    (hrep : ∀ a : R', ∃ (k : ℕ) (r : R), (a : K) * (h : K) ^ k = r) (φ : R →+* ℂ) (hφ : φ h ≠ 0) :
    ∃ ψ : R' →+* ℂ, ψ.comp (Subalgebra.inclusion hle).toRingHom = φ := by
  choose k r h_le_hyp_5810 using hrep
  have wd : ∀ (a : R') (l : ℕ) (t : R), (a : K) * (h : K) ^ l = t →
      φ (r a) / φ h ^ k a = φ t / φ h ^ l := by
    intro a l t hat
    have e : r a * h ^ l = t * h ^ k a := by
      apply Subtype.val_injective
      push_cast
      rw [← h_le_hyp_5810 a, ← hat]
      ring
    have e2 := congrArg φ e
    simp only [map_mul, map_pow] at e2
    rw [div_eq_div_iff (pow_ne_zero _ hφ) (pow_ne_zero _ hφ)]
    exact e2
  refine ⟨⟨⟨⟨fun a => φ (r a) / φ h ^ k a, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [wd 1 0 1 (by simp)]
    simp
  · intro a b
    have hab : ((a * b : R') : K) * (h : K) ^ (k a + k b) = ((r a * r b : R) : K) := by
      push_cast
      rw [← h_le_hyp_5810 a, ← h_le_hyp_5810 b]
      ring
    dsimp only
    rw [wd (a * b) (k a + k b) (r a * r b) hab, map_mul, pow_add, div_mul_div_comm]
  · dsimp only
    rw [wd 0 0 0 (by simp)]
    simp
  · intro a b
    have hab : ((a + b : R') : K) * (h : K) ^ (k a + k b) =
        ((r a * h ^ k b + r b * h ^ k a : R) : K) := by
      push_cast
      rw [← h_le_hyp_5810 a, ← h_le_hyp_5810 b]
      ring
    dsimp only
    rw [wd (a + b) (k a + k b) (r a * h ^ k b + r b * h ^ k a) hab]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    have h1 : φ h ^ k a ≠ 0 := pow_ne_zero _ hφ
    have h2 : φ h ^ k b ≠ 0 := pow_ne_zero _ hφ
    field_simp
  · ext x
    change φ (r (Subalgebra.inclusion hle x)) / φ h ^ k (Subalgebra.inclusion hle x) = φ x
    rw [wd (Subalgebra.inclusion hle x) 0 x (by simp)]
    simp

private theorem polynomial_rings_eq_lem_1310 {R R' : Subalgebra L K} (hle : R ≤ R') (h : R)
    (hrep : ∀ a : R', ∃ (k : ℕ) (r : R), (a : K) * (h : K) ^ k = r) (φ : R →+* ℂ) (hφ : φ h ≠ 0)
    (ψ₁ ψ₂ : R' →+* ℂ) (h₁ : ψ₁.comp (Subalgebra.inclusion hle).toRingHom = φ)
    (h₂ : ψ₂.comp (Subalgebra.inclusion hle).toRingHom = φ) : ψ₁ = ψ₂ := by
  ext a
  obtain ⟨k, r, h_le_hyp_5810⟩ := hrep a
  rw [polynomial_rings_eq_lem_2138 hle h φ hφ ψ₁ h₁ a k r h_le_hyp_5810, polynomial_rings_eq_lem_2138 hle h φ hφ ψ₂ h₂ a k r h_le_hyp_5810]

theorem coeff_eq_lem_582 : IsPolynomialRingsEqPred1524 := by
  intro h_step_hyp_34084 g L K _ _ _ m m' hle h_step_hyp_46074 hcoeff s
  classical
  obtain ⟨h, infPlaceFinPlaceDiscrDef, hrep⟩ := polynomial_rings_exists_lem_564 (R := m.ring) m'.ring_fg m.isFractionRing
  obtain ⟨b, c, polynomial_rings_eq_lem_496, hbc⟩ := mvpoly_poly_exists_lem_278 m.coord m.isTranscendenceBasis h infPlaceFinPlaceDiscrDef
  have hΔ : map s b ≠ 0 := fun h0 =>
    polynomial_rings_eq_lem_496 (MvPolynomial.map_injective s s.injective (by rw [h0, map_zero]))
  have hae : ∀ᵐ z : Fin g → ℂ, eval z (map s b) ≠ 0 := by
    rw [ae_iff]
    simpa using h_step_hyp_34084 g (map s b) hΔ
  have h_eq_hyp_5202 : ∀ a : m'.ring, ∃ (k : ℕ) (r : m.ring), (a : K) * (h : K) ^ k = r :=
    fun a => hrep a a.2
  let ι : m.ring →+* m'.ring := (Subalgebra.inclusion hle).toRingHom
  have h_step_hyp_10830 : ∀ j, ι (m.coord j) = m'.coord j := fun j => Subtype.ext (h_step_hyp_46074 j)
  have h_coeff_hyp : ι m.coeff = m'.coeff := Subtype.ext hcoeff
  have h_step_hyp_56952 : ι.comp (algebraMap L m.ring) = algebraMap L m'.ring := by
    ext c
    exact congrArg Subtype.val ((Subalgebra.inclusion hle).commutes c)
  unfold AbelianHeightsNs168.IsCoeffNormSumEqPred
  refine lintegral_congr_ae (hae.mono fun z hz => ?_)
  dsimp only
  have coeff_ne_zero_of_val_lem : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap L m.ring) = s → (∀ j, φ (m.coord j) = z j) →
      φ h ≠ 0 := by
    intro φ h_surj_hyp_32 h_step_hyp_53272 h0
    apply hz
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_440 m.coord b φ s h_surj_hyp_32 z h_step_hyp_53272, ← hbc, map_mul, h0, zero_mul]
  let e : {φ' : m'.ring →+* ℂ // φ'.comp (algebraMap L m'.ring) = s ∧ ∀ j, φ' (m'.coord j) = z j} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
    fun φ' => ⟨φ'.1.comp ι, by rw [RingHom.comp_assoc, h_step_hyp_56952]; exact φ'.2.1,
      fun j => by rw [RingHom.comp_apply, h_step_hyp_10830]; exact φ'.2.2 j⟩
  have he : Function.Bijective e := by
    constructor
    · intro φ₁ φ₂ h12
      have h_eq_hyp_6714 : φ₂.1.comp ι = φ₁.1.comp ι := (congrArg Subtype.val h12).symm
      exact Subtype.ext (polynomial_rings_eq_lem_1310 hle h h_eq_hyp_5202 (φ₁.1.comp ι) (coeff_ne_zero_of_val_lem _ (e φ₁).2.1 (e φ₁).2.2)
        φ₁.1 φ₂.1 rfl h_eq_hyp_6714)
    · intro φ
      obtain ⟨ψ, hψ⟩ := convex_measure_nonempty_lem hle h h_eq_hyp_5202 φ.1 (coeff_ne_zero_of_val_lem φ.1 φ.2.1 φ.2.2)
      refine ⟨⟨ψ, ?_, fun j => ?_⟩, Subtype.ext hψ⟩
      · rw [← h_step_hyp_56952, ← RingHom.comp_assoc]
        rw [show ψ.comp ι = φ.1 from hψ]
        exact φ.2.1
      · rw [← h_step_hyp_10830 j, ← RingHom.comp_apply]
        rw [show ψ.comp ι = φ.1 from hψ]
        exact φ.2.2 j
  rw [← (Equiv.ofBijective e he).tsum_eq]
  refine tsum_congr fun φ' => ?_
  change (‖(φ'.1.comp ι) m.coeff‖₊ : ENNReal) ^ 2 = (‖φ'.1 m'.coeff‖₊ : ENNReal) ^ 2
  rw [RingHom.comp_apply, h_coeff_hyp]

end Arithmetic2.AbelianHeights
