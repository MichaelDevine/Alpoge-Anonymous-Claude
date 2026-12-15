import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CoreArithmetic.CoreArithmeticUnitPart7

namespace ArtinGaloisNs2628

open NumberField Module Real SchemesCurvesGaloisNs4 IntermediateField Finset ArtinGaloisNs790.ArtinGaloisNs2322

theorem discr_le_of_finrank_prime_lem {k : Type} [Field k] [NumberField k] {n p : ℕ} [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) : p ^ (discr k).natAbs.factorization p ≤ p ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra k AlgebraicNumbers := (IsAlgClosed.lift : k →ₐ[ℚ] AlgebraicNumbers).toRingHom.toAlgebra
  have : IsScalarTower ℚ k AlgebraicNumbers := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k AlgebraicNumbers
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k AlgebraicNumbers
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (finrank_le_lem_312 k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := discr_finrank_norm_le_lem (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by exact_mod_cast h2)
    finrank_norm_le_of_galois_lem_2
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := norm_eq_lem_22 (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have core_arithmetic_eq_lem_23628 : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (core_arithmetic_eq_lem_23628.trans ?_)
  norm_cast
  rw [pow_mul p, pow_succ p]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right p (h1.trans (Nat.lt_pow_self hp.out.one_lt).le)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hp.out.pos _) hp.out.pos) (by gcongr))

theorem discr_le_of_finrank_lem_4 {k : Type} [Field k] [NumberField k] {n Q : ℕ} (hn : finrank ℚ k ≤ n) (hQ : Q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ (discr k).natAbs → p ∣ Q) :
    (discr k).natAbs ≤ Q ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (prod_le_prod fun p hp => discr_le_of_finrank_prime_lem
    (hp := ⟨Nat.prime_of_mem_primeFactors hp⟩) hn).trans ?_
  rw [prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hQ.bot_lt (prod_primes_dvd Q
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))) _

variable {K L : AlgClosureLoc10} [NumberField K] [NumberField L]

theorem discr_dvd_of_prime_lem {p : ℕ} [Fact p.Prime] (hK : ¬ p ∣ (discr K).natAbs)
    (h : ∀ w : ArtinGaloisNs2550 K, CoreArithmeticNs1746 w p → ∀ g, IsCoreArithmeticLePred428 w g → ∀ z ∈ L, g.1 z = z) : ¬ p ∣ (discr L).natAbs := fun hd => by
  have hu : ArtinGaloisNs790.ArtinGaloisNs1190 L p := fun ι z hz => by
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic L AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let e : AlgebraicNumbers →ₐ[L] PadicAlgCl p := IsAlgClosed.lift
    have he : e.toRingHom z = ι z := e.commutes z
    let j := e.toRingHom.comp (algebraMap K AlgebraicNumbers)
    obtain ⟨y, hy⟩ := artin_galois_eq_lem_9026 K p e.toRingHom z fun g hg => h (prime_eventually_lem j)
      (by simpa [CoreArithmeticNs1746] using (ideal_val_norm_iff_lem j).2 dvd_rfl) g ⟨⟨p, e.toRingHom, fun _ => Iff.rfl⟩, hg⟩ z z.2
    rw [he] at hy
    rw [hy]
    refine ideal_eq_of_discr_lem_2 (mt Int.natCast_dvd.1 hK) j y ?_
    rintro rfl
    exact hz (by simpa using hy)
  have h2 := discr_finrank_norm_le_lem le_rfl (norm_le_lem_284 hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_iff_lem_72.2 hd) (not_lt.2 h2)

def towerConst (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

theorem computable_eq_lem_782 : Computable towerConst := by
  have h : Primrec fun n : ℕ => n ^ n := linear_recurrence_eq_lem_46.comp .id .id
  exact (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp h)
    (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_46.comp h (.const 2)))) .id) (Primrec.succ.comp h)).to_comp

theorem ideal_norm_ideal_le_of_finrank_lem_2 {n : ℕ} (hn : finrank ℚ L ≤ n) (S : Finset (ArtinGaloisNs2550 K))
    (h : ∀ w ∉ S, ¬ CoreArithmeticNs1746 w n.factorial → ∀ g, IsCoreArithmeticLePred428 w g → ∀ z ∈ L, g.1 z = z) :
    log |(discr L : ℝ)| ≤ towerConst n * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1) := by
  have coeff_ne_zero_of_val_lem (w : ArtinGaloisNs2550 K) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hS := prod_ne_zero_iff.2 fun w (_ : w ∈ S) => coeff_ne_zero_of_val_lem w
  have hD := Int.natAbs_ne_zero.2 (discr_ne_zero K)
  have hF := n.factorial_ne_zero
  have habs (a : ℤ) : |(a : ℝ)| = a.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hf : log n.factorial ≤ (n ^ n : ℕ) := (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 n.factorial_le_pow)
  have key {c x : ℝ} {a : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : c ≤ a) :
      c * (log n.factorial + x) ≤ (a * (n ^ n + 1) : ℕ) * (x + 1) := by
    rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
    exact mul_le_mul ha (by nlinarith [mul_nonneg (n ^ n).cast_nonneg hx]) (by positivity) a.cast_nonneg
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (coeff_ne_zero_of_val_lem w), ← Nat.cast_prod, habs, habs]
  have := discr_le_of_finrank_lem_4 hn (mul_ne_zero hF (mul_ne_zero hS hD)) fun p hp hd => by
    have := Fact.mk hp
    by_contra hc
    simp only [hp.dvd_mul, not_or] at hc
    have hw {w : ArtinGaloisNs2550 K} {a : ℕ} (hp' : CoreArithmeticNs1746 w p) (ha : CoreArithmeticNs1746 w a) : p ∣ a := by_contra fun hx => by
      obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hx)).map (Int.castRingHom (𝓞 K))
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (e ▸ add_mem (Ideal.mul_mem_left _ _ hp') (Ideal.mul_mem_left _ _ ha)))
    exact discr_dvd_of_prime_lem hc.2.2 (fun w hp' => h w (fun hm => hc.2.1 ((hw hp'
      (by simpa [CoreArithmeticNs1746] using Ideal.absNorm_mem w.asIdeal)).trans (dvd_prod_of_mem _ hm))) (mt (hw hp') hc.1)) hd
  refine (log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero L))) (Nat.cast_le.2 this)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_mul n.factorial, log_mul (by positivity) (by positivity),
    Nat.cast_mul (∏ w ∈ S, _), log_mul (by positivity) (by positivity)]
  exact key (by positivity) (Nat.cast_nonneg _) (Nat.cast_le.2 le_self_add)

end ArtinGaloisNs2628
