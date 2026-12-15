module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def AbelianHeightsNs144 (P : ℚ[X]) (e H : ℕ) : Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z : ℤ, |z| ≤ (H : ℤ) ∧ (z : ℚ) = P.coeff i

def AbelianHeightsNs242 (P : ℚ[X]) (e H : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ AbelianHeightsNs144 (Polynomial.C (m : ℚ) * P) e H

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem AbelianHeightsNs144.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : AbelianHeightsNs144 P e H) (he : e ≤ e') (hH : H ≤ H') :
    AbelianHeightsNs144 P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩

theorem AbelianHeightsNs242.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : AbelianHeightsNs242 P e H) (he : e ≤ e') (hH : H ≤ H') :
    AbelianHeightsNs242 P e' H' := by
  obtain ⟨m, hm0, h_log_height_le_hyp_20, hz⟩ := h
  exact ⟨m, hm0, h_log_height_le_hyp_20.trans hH, hz.mono he hH⟩

theorem AbelianHeightsNs144.coeff_nat_deg_abs_le_lem_18 {P : ℚ[X]} {e H : ℕ} (h : AbelianHeightsNs144 P e H) (hH : 1 ≤ H) : AbelianHeightsNs242 P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩

theorem nat_deg_prop_of_coeff_abs_lem (f : ℤ[X]) {H : ℕ} (h : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    AbelianHeightsNs144 (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩

theorem abelian_heights_prop_lem_346 {F : Type} [Field F] [NumberField F] {δ δ' B : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (h : IsAbelianHeightsNeZeroPred62 F δ B) : IsAbelianHeightsNeZeroPred62 F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn : 0 ≤ logarithmicRadical y + B := by
    by_contra hneg
    have : (1 + δ) * (logarithmicRadical y + B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [log_height_le_lem_88 y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem abelian_heights_prop_lem_616 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (hC : C ≤ C')
    (h : IsNatDegNeZeroPred4 F f ε C) : IsNatDegNeZeroPred4 F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)

theorem abelian_heights_prop_lem_598 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε ε' C : ℝ} (hε : ε ≤ ε')
    (h : IsNatDegNeZeroPred4 F f ε C) : IsNatDegNeZeroPred4 F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (log_height_le_lem_88 x)).trans (h x hx)

theorem nat_deg_le_of_separable_lem_4 {f : ℚ[X]} (hf : f.Separable) :
    IsNcardAbsEqZeroPred2 f ≤ f.natDegree := by
  classical
  have hP0 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have h_closed_hyp_32 : {z : ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard : {z : ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [h_closed_hyp_32, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [IsNcardAbsEqZeroPred2, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (h_closed_hyp_32 ▸ Finset.finite_toSet _)

theorem AbelianHeightsNs242.PrimeSpectrumIdealValStruct4 {P : ℚ[X]} {e H : ℕ} (h : AbelianHeightsNs242 P e H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, h_log_height_le_hyp_20, IsPolyCoeffNatDegLePred6, hcoeff⟩ := h
  refine ⟨m, hm0, h_log_height_le_hyp_20, fun F _ _ x v hm hx => ?_⟩
  have hvm : v.valuation F (m : F) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hm
  have hint : aeval x (Polynomial.C (m : ℚ) * P) ∈ (v.valuation F).integer := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => ?_
    obtain ⟨z, -, hz⟩ := hcoeff i
    rw [← hz, algebra_compatible_smul F, map_intCast, smul_eq_mul]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hx _)
    rw [Valuation.mem_integer_iff, ← map_intCast (algebraMap (𝓞 F) F)]
    exact v.valuation_le_one _
  rw [Valuation.mem_integer_iff, map_mul, aeval_C, map_natCast, map_mul, hvm, one_mul] at hint
  exact hint

end Corollaries
