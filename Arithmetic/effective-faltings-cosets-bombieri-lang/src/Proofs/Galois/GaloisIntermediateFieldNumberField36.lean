module
public import Proofs.Galois.GaloisNumberField
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

abbrev aux_sym_1321 : Subgroup (L ≃ₐ[ℚ] L) := w.asIdeal.inertia (L ≃ₐ[ℚ] L)

abbrev aux_decl_929 : IntermediateField ℚ L := FixedPoints.intermediateField (aux_sym_1321 w)

instance : IsGaloisGroup (aux_sym_1321 w) (𝓞 (aux_decl_929 w)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (aux_sym_1321 w) (𝓞 (aux_decl_929 w)) (𝓞 L) (aux_decl_929 w) L

def idealDef_38 (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot A w.ne_bot

instance (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    w.asIdeal.LiesOver (idealDef_38 w A).asIdeal := ⟨rfl⟩

theorem of_alg_hom_lem_155 (g : L ≃ₐ[ℚ] L) (hg : g ∈ aux_sym_1321 w) : auxDef_11916 w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have aux_sym_6589 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, aux_sym_6589, mul_one] at hlt
  exact hlt

theorem alg_hom_lem_187 {A K : Type} [CommRing A] [IsDedekindDomain A] [Algebra A (𝓞 L)]
    [Module.IsTorsionFree A (𝓞 L)] [Field K] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] (v : HeightOneSpectrum A)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    aux_sym_61 w (algebraMap K L x) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -WithZero.log (v.valuation K x) := by
  rw [aux_sym_61, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul]
  ring

theorem ideal_eq_lem_39 (q : ℕ) (h : Over w q) : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI := Fact.mk h.1
  refine ((Int.ideal_span_isMaximal_of_prime q).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h.2

theorem aux_eq_lem_12898 (q : ℕ) (h : Over w q) :
    aux_sym_61 w (q : L) = ((idealDef_38 w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have aux_sym_1515 : (idealDef_38 w ℤ).valuation ℚ (q : ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ (q : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hq (ideal_eq_lem_39 w q h)
  have := alg_hom_lem_187 w (idealDef_38 w ℤ) (q : ℚ)
  rw [map_natCast, aux_sym_1515, WithZero.log_exp] at this
  rw [this]
  ring

theorem card_eq_lem_77 :
    ((idealDef_38 w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℕ) = Nat.card (aux_sym_1321 w) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (idealDef_38 w ℤ).asIdeal w.asIdeal (idealDef_38 w ℤ).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (idealDef_38 w ℤ).asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (idealDef_38 w ℤ).asIdeal w.asIdeal]

theorem card_lem_39 :
    ((idealDef_38 w (𝓞 (aux_decl_929 w))).asIdeal.ramificationIdx' w.asIdeal : ℕ) =
      Nat.card (aux_sym_1321 w) := by
  have htop : w.asIdeal.inertia (aux_sym_1321 w) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun h x => h.2 x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (idealDef_38 w (𝓞 (aux_decl_929 w))).asIdeal w.asIdeal
      (idealDef_38 w _).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (idealDef_38 w (𝓞 (aux_decl_929 w))).asIdeal
      w.asIdeal (aux_sym_1321 w),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := aux_sym_1321 w)
      (idealDef_38 w (𝓞 (aux_decl_929 w))).asIdeal w.asIdeal, htop, Subgroup.card_top]

end

theorem aux_lem_20314 : galoisNumberFieldDef_4 := by
  intro L _ _ _ w q y aux_sym_3171 hfix
  have h_step_40408 : y ∈ aux_decl_929 w := fun g => hfix g (of_alg_hom_lem_155 w g g.2)
  let x : aux_decl_929 w := ⟨y, h_step_40408⟩
  let v := idealDef_38 w (𝓞 (aux_decl_929 w))
  have h1 := alg_hom_lem_187 w v x
  have h2 := aux_eq_lem_12898 w q aux_sym_3171
  rw [card_eq_lem_77, ← card_lem_39] at h2
  have aux_sym_8036 : ((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨-WithZero.log (v.valuation (aux_decl_929 w) x), ?_⟩
  have hy : algebraMap (aux_decl_929 w) L x = y := rfl
  rw [aux_sym_7136, ← hy, h1, h2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ aux_sym_8036]

end aux_sym_5167.aux_sym_10678.AuxNs5246
