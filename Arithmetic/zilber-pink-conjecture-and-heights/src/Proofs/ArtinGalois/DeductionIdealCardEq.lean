import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.CoreArithmetic.DeductionCardEq182

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem ideal_card_eq_lem_2 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) (x : 𝓞 L) :
    Ideal.Quotient.mk Q ((σ ^ j) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact hσ.mk_apply _

private theorem artin_galois_iff_of_ideal_lem {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) :
    σ ^ j ∈ Q.inertia Gal(L/K) ↔ Q.inertiaDeg (𝓞 K) ∣ j := by
  have matrix_linear_eq_lem_7668 : (Q.under (𝓞 K)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  let : Field (𝓞 K ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  have : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q,
    ← FiniteField.orderOf_frobeniusAlgHom (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q),
    orderOf_dvd_iff_pow_eq_one, Ideal.mem_inertia]
  constructor
  · intro h
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply,
      ← Nat.card_eq_fintype_card]
    beta_reduce
    rw [← ideal_card_eq_lem_2 hσ]
    exact Ideal.Quotient.eq.2 (h x)
  · intro h x
    rw [← Ideal.Quotient.eq, ideal_card_eq_lem_2 hσ, Nat.card_eq_fintype_card]
    have := DFunLike.congr_fun h (Ideal.Quotient.mk Q x)
    rwa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply] at this

open scoped Classical in
theorem ideal_ncard_mem_of_prime_spectrum_lem (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (hj : 1 ≤ j) :
    ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).toFun v.asIdeal ^ j =
      if v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℂ) else 0 := by
  set p := v.asIdeal
  have : p.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_step_hyp_44898, hQp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h_eq_hyp_5534 : Q.under (𝓞 K) = p := (Ideal.LiesOver.over (P := Q) (p := p)).symm
  have zmodDef_48 : ∀ ψ : Gal(L/K) →* ℂˣ, (artinGaloisDef_146 hr ψ).toFun p =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← h_eq_hyp_5534]
    exact (hr K L ψ).choose_spec.1 Q σ hσ
  have hsum : ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).toFun p ^ j =
      ∑ ψ ∈ card_sum_dvd_lem K L, (if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then
        ((ψ (σ ^ j) : ℂˣ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [zmodDef_48]
    split_ifs
    · simp [map_pow]
    · exact zero_pow (by omega)
  rw [hsum]
  have h_step_hyp_7524 := card_sum_mem_lem_62 hab (Q.inertia Gal(L/K)) (σ ^ j)
  trans (if σ ^ j ∈ Q.inertia Gal(L/K) then
    ((Nat.card Gal(L/K) / Nat.card (Q.inertia Gal(L/K)) : ℕ) : ℂ) else 0)
  · convert h_step_hyp_7524
    ext ψ
    simp [card_sum_dvd_lem]
  have IsPolyCoeffNatDegLePred6 : p.inertiaDegIn (𝓞 L) = Q.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(L/K)
  by_cases hf : p.inertiaDegIn (𝓞 L) ∣ j
  · rw [ite_eq_left ((artin_galois_iff_of_ideal_lem hσ j).2 (IsPolyCoeffNatDegLePred6 ▸ hf)), ite_eq_left hf]
    congr 1
    have key := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) p Q
    rw [← IsPolyCoeffNatDegLePred6] at key
    have hI : 0 < Nat.card (Q.inertia Gal(L/K)) := Nat.card_pos
    rw [← key, mul_right_comm, Nat.mul_div_cancel _ hI]
  · rw [ite_eq_right (fun h => hf (IsPolyCoeffNatDegLePred6 ▸ (artin_galois_iff_of_ideal_lem hσ j).1 h)), ite_eq_right hf]

end

end ArtinGaloisNs2122
end Deduction
