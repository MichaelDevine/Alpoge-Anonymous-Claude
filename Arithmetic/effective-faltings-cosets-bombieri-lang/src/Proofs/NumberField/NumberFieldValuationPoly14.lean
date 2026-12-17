module
public import Proofs.NumberField.NumberFieldPolyFinrank6
public import Proofs.NumberField.NumberFieldPolyCoeff2

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def AuxNs1823 (P : ℚ[X]) (e H : ℕ) : Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z : ℤ, |z| ≤ (H : ℤ) ∧ (z : ℚ) = P.coeff i

def AuxNs2898 (P : ℚ[X]) (e H : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ AuxNs1823 (Polynomial.C (m : ℚ) * P) e H

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem AuxNs1823.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : AuxNs1823 P e H) (he : e ≤ e') (hH : H ≤ H') :
    AuxNs1823 P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩

theorem AuxNs2898.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : AuxNs2898 P e H) (he : e ≤ e') (hH : H ≤ H') :
    AuxNs2898 P e' H' := by
  obtain ⟨m, hm0, h_step_39551, hz⟩ := h
  exact ⟨m, hm0, h_step_39551.trans hH, hz.mono he hH⟩

theorem AuxNs1823.of_poly_lem_202 {P : ℚ[X]} {e H : ℕ} (h : AuxNs1823 P e H) (hH : 1 ≤ H) : AuxNs2898 P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩

theorem poly_of_coeff_lem_4 (f : ℤ[X]) {H : ℕ} (h : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    AuxNs1823 (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩

theorem of_number_field_lem_40 {F : Type} [Field F] [NumberField F] {δ δ' B : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (h : numberFieldDef_147 F δ B) : numberFieldDef_147 F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn : 0 ≤ finrankIdealLogDef_6 y + B := by
    by_contra hneg
    have : (1 + δ) * (finrankIdealLogDef_6 y + B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [aux_sym_6339 y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem of_number_field_poly_lem_10 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (hC : C ≤ C')
    (h : numberFieldDef_225 F f ε C) : numberFieldDef_225 F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)

theorem of_number_field_poly_lem_9 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε ε' C : ℝ} (hε : ε ≤ ε')
    (h : numberFieldDef_225 F f ε C) : numberFieldDef_225 F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (aux_sym_6339 x)).trans (h x hx)

theorem poly_le_lem_66 {f : ℚ[X]} (hf : f.Separable) :
    aux_sym_3658 f ≤ f.natDegree := by
  classical
  have hP0 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have h_step_10179 : {z : ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard : {z : ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [h_step_10179, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [aux_sym_3658, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (h_step_10179 ▸ Finset.finite_toSet _)

theorem AuxNs2898.number_field_aeval_of_poly_lem {P : ℚ[X]} {e H : ℕ} (h : AuxNs2898 P e H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, h_step_39551, aux_sym_8921, hcoeff⟩ := h
  refine ⟨m, hm0, h_step_39551, fun F _ _ x v hm hx => ?_⟩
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

end AuxNs3019
