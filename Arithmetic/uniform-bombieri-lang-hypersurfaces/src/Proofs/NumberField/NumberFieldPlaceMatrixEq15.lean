module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem alg_hom_eq_lem_345 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (h : algHomComapDef_4 w v) (x : F) :
    aux_sym_7900 w (algebraMap F L x) = auxDef_3039 (F := F) w * aux_sym_7900 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [aux_sym_7900, aux_sym_7900, ← HeightOneSpectrum.valuation_liesOver L v w, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, auxDef_3039,
    nsmul_eq_mul, mul_neg]

omit [NumberField F] [NumberField L] in
private lemma aux_lem_14375 (v : HeightOneSpectrum (𝓞 F)) :
    HeightOneSpectrum.asIdeal '' {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v} =
      v.asIdeal.primesOver (𝓞 L) := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.isPrime, ⟨hw.symm⟩⟩
  · intro hq
    refine ⟨⟨q, hq.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hq⟩, ?_, rfl⟩
    exact hq.2.over.symm

private lemma aux_sym_7371 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v}.Finite := by
  refine Set.Finite.of_finite_image ?_ (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
  rw [aux_lem_14375]
  exact Algebra.QuasiFinite.finite_primesOver _

private lemma aux_sym_6378 [FiniteDimensional F L] (v : HeightOneSpectrum (𝓞 F)) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v},
      (auxDef_3039 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank F L * log (Ideal.absNorm v.asIdeal) := by
  let g : Ideal (𝓞 L) → ℝ := fun q ↦ (q.ramificationIdx (𝓞 F) : ℝ) * log (Ideal.absNorm q)
  have hinj : Set.InjOn HeightOneSpectrum.asIdeal
      {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v} := fun _ _ _ _ h ↦ HeightOneSpectrum.ext h
  change ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v}, g w.asIdeal = _
  rw [← finsum_mem_image hinj, aux_lem_14375]
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
    (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  have hg : ∀ q : v.asIdeal.primesOver (𝓞 L), g q.1 =
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) := by
    intro q
    simp only [g]
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal q.1, Nat.cast_pow, log_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hg q, ← Finset.sum_mul, ← Nat.cast_sum,
    Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem finrank_ideal_mem_lem_3 [FiniteDimensional F L] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) :
    (∑ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : ∃ v ∈ S, algHomComapDef_4 w v),
      (auxDef_3039 (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
    (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  have hU : ∀ w : HeightOneSpectrum (𝓞 L), (∃ v ∈ S, algHomComapDef_4 w v) ↔
      w ∈ ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v} := by
    intro w
    simp
  have hdisj : S.PairwiseDisjoint fun v ↦ {w : HeightOneSpectrum (𝓞 L) | algHomComapDef_4 w v} := by
    intro v₁ _ v₂ _ aux_sym_8036
    refine Set.disjoint_left.mpr fun w h₁ h₂ ↦ aux_sym_8036 ?_
    exact HeightOneSpectrum.ext (h₁.symm.trans h₂)
  simp_rw [hU]
  rw [finsum_mem_biUnion hdisj hS fun v _ ↦ aux_sym_7371 v,
    finsum_mem_congr rfl fun v _ ↦ aux_sym_6378 v, ← mul_finsum_mem,
    ← Module.finrank_mul_finrank ℚ F L]
  have hF : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hL : (finrank F L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := F) (M := L)).ne'
  push_cast
  field_simp

end AuxNs3019
