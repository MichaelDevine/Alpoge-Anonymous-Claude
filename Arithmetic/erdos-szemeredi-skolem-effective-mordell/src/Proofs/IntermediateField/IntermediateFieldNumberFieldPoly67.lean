module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe44
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe43

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

namespace AuxNs5094

section Bounds
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem of_alg_hom_lem_115 {t t₀ y : K} {e b : ℕ} {J : ℝ} (hte : t * (t₀ - algebraMap F K e) = 1)
    (hb : 1 ≤ b) (aux_sym_6589 : ∀ m : ℕ, m ≤ e + 1 → ht (m : F) ≤ J) : aux_sym_96 F t y b J t₀ := by
  have h1 : (C (e : F) * X + 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine ⟨(C (C (e : F) * X + 1 : F[X]) : F[X][X]), (X : F[X]), X_ne_zero,
    ⟨by rw [natDegree_C]; exact Nat.zero_le _, fun i => ?_⟩,
    by rw [natDegree_X]; exact hb, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact h1.trans hb
    · simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_add, coeff_C_mul_X, coeff_one]
      split_ifs
      · omega
      · simpa using aux_sym_6589 e (by omega)
      · simpa using aux_sym_6589 1 (by omega)
      · simpa using aux_sym_6589 0 (by omega)
    · simpa using aux_sym_6589 0 (by omega)
  · rw [coeff_X]
    split_ifs
    · simpa using aux_sym_6589 1 (by omega)
    · simpa using aux_sym_6589 0 (by omega)
  · rw [eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_add, map_mul, aeval_C,
      map_one]
    linear_combination hte

private theorem aeval_of_poly_alg_hom_lem_2 {t t₀ y₀ : K} {e : F} {a : F[X]} {g b : ℕ} {J : ℝ}
    (hte : t * (t₀ - algebraMap F K e) = 1) (ha : a.natDegree ≤ g) (hgb : 1 ≤ b ∧ g ≤ b)
    (hα : aeval t₀ a ≠ 0) (aux_sym_6589 : ∀ m : ℕ, m ≤ 1 → ht (m : F) ≤ J)
    (hB : ∀ j, ht ((polyFinsetCoeffDef_16 g e a).coeff j) ≤ J) : aux_sym_96 F t (aeval t₀ a * y₀ * t ^ g) b J y₀ := by
  have hx : t * t₀ = algebraMap F K e * t + 1 := by linear_combination hte
  have aux_sym_9449 : t ≠ 0 := left_ne_zero_of_mul_eq_one hte
  have aux_sym_398 := aeval_eq_of_poly_alg_hom_lem_12 hx ha
  refine ⟨(X : F[X][X]), polyFinsetCoeffDef_16 g e a, fun h => ?_, ⟨natDegree_X_le.trans hgb.1, fun i => ?_⟩,
    (poly_le_lem_32 _ ha).trans hgb.2, fun i j => ?_, hB, ?_⟩
  · rw [h, map_zero] at aux_sym_398
    exact mul_ne_zero (pow_ne_zero _ aux_sym_9449) hα aux_sym_398.symm
  · rw [coeff_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs
    · rw [coeff_one]
      split_ifs
      · simpa using aux_sym_6589 1 le_rfl
      · simpa using aux_sym_6589 0 (by omega)
    · simpa using aux_sym_6589 0 (by omega)
  · rw [aux_sym_398, eval₂_X]
    ring

private theorem coeff_le_of_poly_lem_23 (G : ℕ → ℕ) (hG : aux_sym_8606 G) {P₀ : F[X][X]} {g e : ℕ}
    {H : ℝ} (hg : 1 ≤ g) (aux_sym_8921 : auxDef_682 P₀ g) (hH : aux_decl_136 P₀ ≤ H) (he : e ≤ G^[2] g) :
    aux_decl_136 (polyFinsetCoeffDef_15 P₀ g (e : F)) ≤ G^[3] g * (1 + H) ∧
      ∀ j, ht ((polyFinsetCoeffDef_16 g (e : F) P₀.leadingCoeff).coeff j) ≤ G^[3] g * (1 + H) := by
  have h_step_8519 : 0 ≤ H := (aux_sym_5700 P₀).trans hH
  have h_step_21721 : (0 : ℝ) ≤ 1 + H := by linarith
  set x := G^[2] g + 2 with h_step_5469
  have hw : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : G^[2] g = G (G g) := Function.iterate_succ_apply' G 1 g
  have hx2 : (G g + 2) ^ 2 ≤ G^[2] g := by
    rw [h2]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G g))
  have hxx : x ^ x ≤ G^[3] g := by
    rw [Function.iterate_succ_apply' G 2 g]; exact hG.2 _
  have h_step_34892 : 3 * g * g + 2 * g + 7 ≤ x := by nlinarith
  have hx3 : 3 ≤ x := by omega
  have hD : 2 * (g * g) + 1 ≤ x := by nlinarith
  have hex : e ≤ x := by omega
  have hgg : g ≤ g * g := Nat.le_mul_of_pos_left g hg
  have hfin : ∀ k, k ≤ x → ((x : ℝ) ^ k) * (1 + H) ≤ G^[3] g * (1 + H) := fun k hk => by
    refine mul_le_mul_of_nonneg_right ?_ h_step_21721
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hk).trans hxx
  have hbase : ∀ i, AuxNs2886 (P₀.coeff i) ((x : ℝ) ^ 0 * (1 + H)) := fun i j => by
    simpa using (coeff_le_of_poly_lem_8 P₀ i j).trans (by linarith)
  have hlead : AuxNs2886 P₀.leadingCoeff ((x : ℝ) ^ 0 * (1 + H)) := hbase _
  set E := 3 * g * g + 2 * g + 5 with hE
  have hcoeff : ∀ i, AuxNs2886 ((polyFinsetCoeffDef_15 P₀ g (e : F)).coeff i) ((x : ℝ) ^ E * (1 + H)) := by
    intro i
    have h0 : (0 : ℝ) ≤ (x : ℝ) ^ E * (1 + H) := by positivity
    simp only [polyFinsetCoeffDef_15, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2
    · omega
    · intro j; rw [add_zero, coeff_one]
      split_ifs
      · simpa [ht] using h0
      · simpa [ht] using h0
    · rw [zero_add]
      have hm : P₀.natDegree - 1 - i ≤ g := by have := aux_sym_8921.1; omega
      have aux_sym_5406 := le_of_poly_lem_118 h_step_8519 hx3 hD hlead (aux_sym_8921.2 _) (P₀.natDegree - 1 - i)
        (Nat.mul_le_mul_right _ hm) hgg
      have hr := of_poly_lem_12 h_step_8519 hx3 hD (hbase i) aux_sym_5406 ((aux_sym_8921.2 i).trans hgg)
        (natDegree_pow_le.trans (Nat.mul_le_mul hm (aux_sym_8921.2 _)))
      have hN : g * (P₀.natDegree - i) ≤ g * g := Nat.mul_le_mul_left _ (by have := aux_sym_8921.1; omega)
      have hN1 : 1 ≤ g * (P₀.natDegree - i) := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
      have hs := of_poly_lem_210 h_step_8519 hx3 (by omega) hex hN1 hr (poly_coeff_le_lem_27 P₀ aux_sym_8921 ‹_›)
      refine of_poly_lem_89 h_step_8519 (by omega) ?_ hs
      generalize g * (P₀.natDegree - i) = N at hN hN1
      generalize P₀.natDegree - 1 - i = M at hm
      nlinarith
    · intro j; simpa [ht] using h0
  refine ⟨?_, fun j => ?_⟩
  · have hsupp : ∀ {R : Type} [Semiring R] (p : R[X]), p.support.card ≤ p.natDegree + 1 := fun p =>
      (Finset.card_le_card (supp_subset_range_natDegree_succ)).trans (by simp)
    have hcard : (polyFinsetCoeffDef_15 P₀ g (e : F)).support.card ≤ x := by
      have := hsupp (polyFinsetCoeffDef_15 P₀ g (e : F))
      rw [(poly_eq_lem_145 P₀ g (e : F)).2] at this
      have := aux_sym_8921.1
      omega
    have h_step_24792 : ∀ i, ((polyFinsetCoeffDef_15 P₀ g (e : F)).coeff i).support.card ≤ x := fun i =>
      (hsupp _).trans (by have := poly_coeff_le_lem_55 aux_sym_8921 (e : F) i; omega)
    unfold aux_decl_136
    calc _ ≤ ∑ i ∈ (polyFinsetCoeffDef_15 P₀ g (e : F)).support, (x : ℝ) * ((x : ℝ) ^ E * (1 + H)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.sum_le_sum fun j _ => hcoeff i j).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_24792 i) (by positivity)
      _ ≤ (x : ℝ) * ((x : ℝ) * ((x : ℝ) ^ E * (1 + H))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (x : ℝ) ^ (E + 2) * (1 + H) := by ring
      _ ≤ G^[3] g * (1 + H) := hfin _ (by omega)
  · have hs := of_poly_lem_210 h_step_8519 hx3 (by nlinarith) hex hg hlead (aux_sym_8921.2 _) j
    exact hs.trans (hfin _ (by nlinarith))

omit [NumberField F] in
private theorem aeval_of_poly_lem_16 {P₀ : F[X][X]} {t₀ y₀ u : K} (hP₀ : AuxNs6188 P₀ t₀ y₀)
    (hmem : t₀ ∈ Algebra.adjoin F {u}) :
    IsIntegral (Algebra.adjoin F {u}) (aeval t₀ P₀.leadingCoeff * y₀) := by
  set R := Algebra.adjoin F {u}
  let φ : F[X] →ₐ[F] R := aeval (⟨t₀, hmem⟩ : R)
  have hφ : ∀ r : F[X], algebraMap R K (φ r) = aeval t₀ r := fun r => by
    simp only [φ, ← aeval_algebraMap_apply]
    rfl
  have hP0 : P₀ ≠ 0 := fun h => by simpa [h] using hP₀.natDegree_pos
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  have hφa : φ P₀.leadingCoeff ≠ 0 := fun h => hα (by rw [← hφ, h, map_zero])
  have aux_sym_5102 : aeval y₀ (P₀.map φ.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hP₀.root using 2
    ext r
    · exact hφ (C r)
    · exact hφ X
  have h := isIntegral_leadingCoeff_smul (P₀.map φ.toRingHom) y₀ aux_sym_5102
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hφa, Algebra.smul_def] at h
  rwa [show algebraMap R K (φ.toRingHom P₀.leadingCoeff) = aeval t₀ P₀.leadingCoeff from hφ _] at h

end Bounds

end AuxNs5094

open AuxNs5094

theorem aux_lem_9665 : AuxNs5094 := by
  intro G hG F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ aux_sym_8921 hH
  have hlt : ∀ b, b < G b := fun b =>
    (Nat.lt_succ_self b).trans_le
      ((Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b)))
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    hG.1.monotone_iterate_of_le_map (hlt g).le hij
  obtain ⟨e, he, hloc⟩ := alg_hom_eval_ne_zero_of_poly_lem G hG hP₀ aux_sym_8921
  obtain ⟨h_step_15374, h_step_32121⟩ := coeff_le_of_poly_lem_23 G hG
    (by have := hP₀.natDegree_pos; have := aux_sym_8921.1; omega) aux_sym_8921 hH he
  have h_step_8519 : 0 ≤ H := (aux_sym_5700 P₀).trans hH
  have hn := hP₀.natDegree_pos
  have hng : P₀.natDegree ≤ g := aux_sym_8921.1
  have hg3 : g ≤ G^[3] g := hmono 0 3 (by norm_num)
  have hgg : g * g ≤ G^[3] g := by
    have h1 : g * g ≤ (g + 2) ^ (g + 2) :=
      (Nat.mul_le_mul (Nat.le_add_right g 2) (Nat.le_add_right g 2)).trans
        (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega))
    exact h1.trans ((hG.2 g).trans (hmono 1 3 (by norm_num)))
  have h_step_9279 : e + 1 ≤ G^[3] g := by
    have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
    have := hlt (G^[2] g)
    omega
  have aux_sym_5952 : ((G^[3] g : ℕ) : ℝ) ≤ G^[3] g * (1 + H) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have aux_sym_6589 : ∀ m : ℕ, m ≤ e + 1 → ht (m : F) ≤ G^[3] g * (1 + H) := fun m hm =>
    (aux_sym_2843 m).trans ((by exact_mod_cast hm.trans h_step_9279 : (m : ℝ) ≤ G^[3] g).trans aux_sym_5952)
  have aux_sym_8036 : t₀ - algebraMap F K e ≠ 0 := fun h =>
    hP₀.transcendental (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap _)
  set t := (t₀ - algebraMap F K e)⁻¹ with h_step_26333
  have hte : t * (t₀ - algebraMap F K e) = 1 := inv_mul_cancel₀ aux_sym_8036
  have aux_sym_9449 : t ≠ 0 := inv_ne_zero aux_sym_8036
  have hP0 : P₀ ≠ 0 := fun h => by simp [h] at hn
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  have h_step_7440 : t⁻¹ = t₀ - algebraMap F K e := inv_inv _
  have aux_sym_5826 : aeval t₀ P₀.leadingCoeff * y₀ * t ^ g / t ^ g = aeval t₀ P₀.leadingCoeff * y₀ := by
    field_simp
  obtain ⟨h_step_16576, h_step_29884⟩ := poly_eq_lem_145 P₀ g (e : F)
  refine ⟨t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g, polyFinsetCoeffDef_15 P₀ g e, g,
    aeval_of_poly_alg_hom_lem_4 hP₀ aux_sym_8921 hte, h_step_16576,
    ⟨h_step_29884.le.trans (hng.trans hg3),
      fun i => (poly_coeff_le_lem_55 aux_sym_8921 _ i).trans hgg⟩,
    h_step_15374, hg3, of_alg_hom_lem_115 hte (by omega) aux_sym_6589,
    aeval_of_poly_alg_hom_lem_2 hte (aux_sym_8921.2 _) (by omega) hα (fun m hm => aux_sym_6589 m (by omega)) h_step_32121, ?_, ?_⟩
  · rw [aux_sym_5826, h_step_7440]
    refine aeval_of_poly_lem_16 hP₀ ?_
    have h := add_mem (Algebra.self_mem_adjoin_singleton F (t₀ - algebraMap F K e))
      (Subalgebra.algebraMap_mem (Algebra.adjoin F {t₀ - algebraMap F K e}) (e : F))
    rwa [sub_add_cancel] at h
  · intro f hf
    rw [h_step_7440] at hf ⊢
    obtain ⟨q, c, hq, hqf⟩ := hloc f hf
    refine ⟨q, c, hq, ?_⟩
    rw [hqf, h_step_29884, aux_sym_5826]

end AuxNs3019.AuxNs6255
