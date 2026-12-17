module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank17

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField

namespace AuxNs4981

theorem aux_lem_2667 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal :=
  ⟨⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩, rfl⟩

theorem aux_sym_1832 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F)
    (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    aux_sym_7900 w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * aux_sym_7900 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have he : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  rw [aux_sym_7900, aux_sym_7900, ← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L v w x, he,
    WithZero.log_pow, nsmul_eq_mul, mul_neg]

end AuxNs4981

theorem aux_lem_17918 : AuxNs4981 := fun _ _ _ _ _ _ _ =>
  ⟨AuxNs4981.aux_lem_2667, AuxNs4981.aux_sym_1832⟩

end aux_sym_5167.AuxNs105.aux_sym_66
