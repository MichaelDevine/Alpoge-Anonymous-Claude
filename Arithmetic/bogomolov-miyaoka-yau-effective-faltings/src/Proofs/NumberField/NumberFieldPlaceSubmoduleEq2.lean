import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

namespace AuxNs2931

open IsDedekindDomain
open scoped WithZero

variable {F : Type} [Field F] [NumberField F]

lemma aux_lem_584 (l : FinitePlace F) (x : F) :
    l x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero l.maximalIdeal)
      (l.maximalIdeal.valuation F x) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']

lemma exp_le_lem_15 {m : ℤᵐ⁰} (h : m < 1) : m ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [← WithZero.exp_log hm] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

end AuxNs2931

theorem AuxNs2931 : auxDef_6019 := by
  intro F _ _
  have key : ∀ l : FinitePlace F, ∃ p : ℕ, p.Prime ∧ l (p : F) < 1 ∧ Real.log p ≤ aux_sym_225 l := by
    intro l
    let P := l.maximalIdeal.asIdeal
    have : P.IsMaximal := l.maximalIdeal.isPrime.isMaximal l.maximalIdeal.ne_bot
    let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
    have : Finite (𝓞 F ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient l.maximalIdeal.ne_bot
    let : Fintype (𝓞 F ⧸ P) := Fintype.ofFinite _
    obtain ⟨p, hc, n, hp, hcard⟩ := FiniteField.card' (𝓞 F ⧸ P)
    refine ⟨p, hp, ?_, ?_⟩
    · have hmem : (p : 𝓞 F) ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
        exact CharP.cast_eq_zero _ p
      have h := (FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal (p : 𝓞 F)).mpr hmem
      rw [FinitePlace.norm_embedding_eq] at h
      simpa using h
    · unfold aux_sym_225
      have hN : Ideal.absNorm P = p ^ (n : ℕ) := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
      change Real.log p ≤ Real.log (Ideal.absNorm P : ℝ)
      rw [hN]
      apply Real.log_le_log (by exact_mod_cast hp.pos)
      exact_mod_cast le_self_pow hp.one_lt.le n.ne_zero
  choose p hprime hlt hle using key
  have aux_sym_4795 : ∀ l : FinitePlace F, ∃ π : F,
      l.maximalIdeal.valuation F π = WithZero.exp (-1 : ℤ) :=
    fun l ↦ l.maximalIdeal.valuation_exists_uniformizer F
  choose π hπ using aux_sym_4795
  have hsize : ∀ l : FinitePlace F, l (π l) = Real.exp (-aux_sym_225 l) := by
    intro l
    rw [AuxNs2931.aux_lem_584, hπ, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    have hN : (0 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm l.maximalIdeal).le.trans_lt' one_pos
    unfold aux_sym_225
    rw [Real.exp_neg, Real.exp_log hN]
    have he : (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))).toAdd = -1 := rfl
    simp only [NNReal.coe_zpow, NNReal.coe_natCast]
    rw [he, zpow_neg_one]
  refine ⟨⟨p, π, hprime, hlt, hle, hsize, ?_⟩⟩
  intro l a ha
  have h1 : l (π l) = (WithZeroMulInt.toNNReal
      (HeightOneSpectrum.absNorm_ne_zero l.maximalIdeal) (WithZero.exp (-1 : ℤ)) : ℝ) := by
    rw [AuxNs2931.aux_lem_584, hπ]
  rw [h1, AuxNs2931.aux_lem_584]
  rw [AuxNs2931.aux_lem_584] at ha
  have aux_sym_6589 : l.maximalIdeal.valuation F a < 1 := by
    have ha' : WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero l.maximalIdeal)
        (l.maximalIdeal.valuation F a) < 1 := by exact_mod_cast ha
    exact (WithZeroMulInt.toNNReal_lt_one_iff
      (HeightOneSpectrum.one_lt_absNorm_nnreal l.maximalIdeal)).mp ha'
  exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal l.maximalIdeal)).monotone
    (AuxNs2931.exp_le_lem_15 aux_sym_6589)

end aux_sym_5167.AuxNs6225.AuxNs9
