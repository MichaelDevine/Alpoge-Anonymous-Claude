import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem mem_of_ideal_finset_lem_6 (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hn : 0 < n) (β : Kˣ)
    (h : β ^ n ∈ AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S) : β ∈ AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S := by
  classical
  unfold AuxNs3766.AuxNs5869.idealSubgroupFinsetDef at h ⊢
  simp only [Subgroup.mem_iInf] at h ⊢
  intro q hq
  have h_step_32101 := h q hq
  obtain ⟨hqm, -⟩ := hq
  have aux_sym_8036 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm (RingOfIntegers.not_isField K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, hqm.isPrime, aux_sym_8036⟩
  have h_step_508 : v.asIdeal = q := rfl
  have : q.IsPrime := hqm.isPrime
  rw [AuxNs3766.AuxNs5869.iff_of_ideal_lem_15] at h_step_32101 ⊢
  obtain ⟨x, y, hx, hy, he, -⟩ := h_step_32101
  have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hx
  have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hy
  have aux_sym_5406 : v.valuation K (β : K) ^ n = 1 := by
    have := congrArg (v.valuation K) he
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow] at this
    have hx' : v.valuation K (x : K) = 1 := hvx
    have hy' : v.valuation K (y : K) = 1 := hvy
    rw [hx', hy', mul_one] at this
    exact this
  have aux_sym_1930 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hv1 : v.valuation K (β : K) = 1 := by
    rcases lt_trichotomy (v.valuation K (β : K)) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le hlt aux_sym_1930
      rw [aux_sym_5406] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt aux_sym_1930
      rw [aux_sym_5406] at this
      exact lt_irrefl _ this
  obtain ⟨a, d, aux_sym_5150⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (β : K) hv1.le
  have h_step_37899 : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 d.2
  have hav : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← aux_sym_5150, map_mul, hv1, h_step_37899, mul_one]
  have ha : a ∉ q :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).1 hav
  refine ⟨a, d, ha, d.2, aux_sym_5150, ?_⟩
  simp

end

end AuxNs288.AuxNs3937.AuxNs1215
