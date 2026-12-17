import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Galois.GaloisNumberFieldFinrank11
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.NumberField.NumberFieldFinrankIdealLe18
import Proofs.Galois.GaloisNumberFieldFinrankEq8
import Proofs.Galois.GaloisNumberFieldPlaceEq49
import Proofs.Galois.GaloisIntermediateFieldNumberField52
import Proofs.Complex.ComplexLogSum
import Proofs.Norm.ComplexNormLogLe5
import Proofs.Complex.PrimeComplexLogLe

namespace AuxNs288
namespace AuxNs1312

open NumberField IsDedekindDomain

theorem aux_lem_9041 (hFE : numberFieldComplexDerivDef) (h_step_37933 : numberFieldComplexDerivDef_5) (hhk : numberFieldComplexDerivDef_4)
    (h_step_26621 : CompletedCharacterGrowth) (hr : galoisNumberFieldPlaceDef) : galoisNumberFieldFinrankDef_7 (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := AuxNs4586.finrank_complex_eq_lem hFE h_step_37933 hhk h_step_26621 hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ numberFieldLogDef_3 L := le_of_number_field_lem_55 L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ AuxNs4586.aux_decl_572 K L := by simp [AuxNs4586.aux_decl_572]
  have hm : ∑ ψ ∈ AuxNs4586.aux_decl_572 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ AuxNs4586.aux_decl_572 K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      numberFieldLogDef_3 L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [numberFieldLogDef_3]
  have hcard : (AuxNs4586.aux_decl_572 K L).card = Nat.card Gal(L/K) := by
    have e1 : (AuxNs4586.aux_decl_572 K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold AuxNs4586.aux_decl_572
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have aux_sym_8921 : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ AuxNs4586.aux_decl_572 K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, aux_sym_8921]
  have hM : ∑ ψ ∈ AuxNs4586.aux_decl_572 K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (AuxNs4586.complex_sum_aux_2 hr σ n).re - t| ≤
        logDef_135 (numberFieldLogDef_3 L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := complex_log_le_of_norm_lem (AuxNs4586.aux_decl_572 K L) F (fun ψ => (AuxNs4586.aux_sym_857 hr ψ).aux_sym_184)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, AuxNs4586.complex_norm_eq_lem_45]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (AuxNs4586.aux_le_lem_8765 σ n))
        (AuxNs4586.card_le_lem_336 hr hab σ n), AuxNs4586.aux_eq_zero_lem_1756 hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ k - t| ≤
        logDef_135 (numberFieldLogDef_3 L) (Module.finrank ℚ L) 1 t + 2 * numberFieldLogDef_3 L * Real.log t := by
    intro t ht
    have aux_sym_4050 : (2 : ℝ) ≤ t := by linarith
    have h_step_12408 : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((AuxNs4586.complex_sum_aux_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (AuxNs4586.card_le_lem_336 hr hab σ n))
    have hR1 := AuxNs4586.log_finset_le_lem_46 hr hab σ t aux_sym_4050
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (AuxNs4586.complex_sum_aux_2 hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((AuxNs4586.complex_sum_aux_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (AuxNs4586.complex_sum_aux_2 hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((AuxNs4586.complex_sum_aux_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ n))
    rw [abs_of_nonneg h_step_12408] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (AuxNs4586.complex_sum_aux_2 hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((AuxNs4586.complex_sum_aux_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : AuxNs4586.idealDef_27 σ 0 = 0 := by
    unfold AuxNs4586.idealDef_27
    have he : {v ∈ galoisNumberFieldIdealDef σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v aux_sym_6589
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp aux_sym_6589.2)
    rw [he, Set.ncard_empty]
  have h_step_48525 : AuxNs4586.idealDef_27 σ 1 = 0 := by
    unfold AuxNs4586.idealDef_27
    have he : {v ∈ galoisNumberFieldIdealDef σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v aux_sym_6589
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp aux_sym_6589.2)
    rw [he, Set.ncard_empty]
  have h_step_7688 := log_finset_le_of_prime_lem_2
    (fun n => (Nat.card Gal(L/K) : ℝ) * (AuxNs4586.idealDef_27 σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * AuxNs4586.idealLogFinsetDef_2 σ n)
    (numberFieldLogDef_3 L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [h_step_48525, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := AuxNs4586.log_le_lem_399 σ n
      have hb := AuxNs4586.finrank_card_le_lem_6 σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (AuxNs4586.idealDef_27 σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (AuxNs4586.idealLogFinsetDef_2 σ n - (AuxNs4586.idealDef_27 σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [AuxNs4586.log_eq_of_prime_lem_2 σ hp]
      ring)
    (fun n => AuxNs4586.finrank_card_le_lem_6 σ n)
    hψ x hx
  rw [← Finset.mul_sum] at h_step_7688
  rw [AuxNs4586.finset_sum_eq_lem_94, AuxNs4586.card_eq_lem_97 hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (AuxNs4586.idealDef_27 σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with h_step_3918
  have e1 : S - 1 / g * aux_sym_7591 x = (g * S - aux_sym_7591 x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (numberFieldLogDef_3 L + N * Real.log x) * g =
      3 / 2 * √x * (numberFieldLogDef_3 L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact h_step_7688

end AuxNs1312
end AuxNs288
