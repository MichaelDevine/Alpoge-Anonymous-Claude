import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.Galois.GaloisNumberFieldIdeal10

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem aux_eq_lem_5838 (hr : galoisNumberFieldPlaceDef) (v : HeightOneSpectrum (𝓞 K)) :
    (aux_sym_857 (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have aux_sym_6589 : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_step_30683, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold aux_sym_857
  rw [h]
  simp

theorem complex_eq_lem_198 (hr : galoisNumberFieldPlaceDef) (n : ℕ) :
    (aux_sym_857 (K := K) (L := L) hr 1).aux_sym_184 n = (aux_sym_193.aux_sym_3132 K n : ℂ) := by
  unfold aux_sym_851.aux_sym_184 aux_sym_193.aux_sym_3132
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_eq_lem_5838 (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem eq_of_complex_lem_264 (hr : galoisNumberFieldPlaceDef) {s : ℂ} (hs : 1 < s.re) :
    (aux_sym_857 (K := K) (L := L) hr 1).complexCoeffDef s = dedekindZeta K s := by
  rw [aux_sym_851.aux_sym_7053 _ hs, aux_sym_193.complex_exp_eq_lem_7 hs]
  congr 2
  funext n
  rw [complex_eq_lem_198 (L := L) hr n]

end

end AuxNs4586
end AuxNs288
