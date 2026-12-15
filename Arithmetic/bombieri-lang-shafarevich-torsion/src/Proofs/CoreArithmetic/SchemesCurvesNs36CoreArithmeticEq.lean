import Proofs.ArtinGalois.ArtinGaloisNs1520MatrixLinearMem
import Proofs.ArtinGalois.ArtinGaloisNs674GaloisFinrankExists
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

set_option linter.unusedSectionVars false
namespace SchemesCurvesNs36

open NumberField ArtinGaloisNs790
variable {K : AlgClosureLoc10} [NumberField K]

theorem core_arithmetic_eq_lem_4310 (w : ArtinGaloisNs2550 K) : Nonempty (CoreArithmeticNs40 w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, h_eq_hyp_6708, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* PadicAlgCl p := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 AlgebraicNumbers) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 AlgebraicNumbers))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 AlgebraicNumbers), R.IsPrime → (p : 𝓞 AlgebraicNumbers) ∈ R → ∀ n : ℤ,
      (n : 𝓞 AlgebraicNumbers) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 core_arithmetic_eq_lem_23628 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using core_arithmetic_eq_lem_23628))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 AlgebraicNumbers) ∈ ArtinGaloisNs1520.matrix_linear_mem_of_mvpoly_poly_lem_134 e := by
    change ‖e ((p : 𝓞 AlgebraicNumbers) : AlgebraicNumbers)‖ < 1
    rw [show ((p : 𝓞 AlgebraicNumbers) : AlgebraicNumbers) = p from map_natCast (algebraMap (𝓞 AlgebraicNumbers) AlgebraicNumbers) p, map_natCast,
      ArtinGaloisNs2322.norm_iff_lem_72]
  have log_sum_prod_exists_lem : (p : 𝓞 AlgebraicNumbers) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at h_eq_hyp_6708
  obtain ⟨g, hg⟩ := ArtinGaloisNs674.convex_measure_eq_lem_6604 ℚ (ArtinGaloisNs1520.matrix_linear_mem_of_mvpoly_poly_lem_134 e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime log_sum_prod_exists_lem])
  exact ⟨⟨p, e.comp (g : AlgebraicNumbers →+* AlgebraicNumbers), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem CoreArithmeticNs40.val_iff_lem_74 {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (n : ℤ) : CoreArithmeticNs1746 w n ↔ (E.p : ℤ) ∣ n := by
  rw [CoreArithmeticNs1746, E.above, show (((n : 𝓞 K) : K) : AlgebraicNumbers) = n from map_intCast (algebraMap (𝓞 K) AlgebraicNumbers) n,
    map_intCast, ArtinGaloisNs2322.norm_eq_lem_126, Padic.norm_intCast_lt_one_iff]

theorem prime_spectrum_ideal_prop_lem {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (ArtinGaloisNs2550 K), (∀ w, w ∈ S ↔ CoreArithmeticNs1746 w n) ∧
    ∏ w ∈ S, val_iff_lem_8 w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : ArtinGaloisNs2550 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, CoreArithmeticNs1746, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end SchemesCurvesNs36
