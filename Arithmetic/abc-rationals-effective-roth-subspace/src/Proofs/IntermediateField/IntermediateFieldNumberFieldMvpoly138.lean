import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe52
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly135
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly137
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq51
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq52
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero8
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe63
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe19
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly132
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe24

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D

private theorem aux_lem_20031 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : AuxNs302 P n Λ) (hΛ : Λ ≤ Λ') : AuxNs302 P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem aux_sym_2227 (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have aux_sym_8664 : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) aux_sym_8664 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have aux_sym_1930 : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_28299 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have h_step_46413 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have aux_sym_1340 : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [aux_sym_1340]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have h_step_5508 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_le_lem_766 (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have aux_sym_7719 : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) aux_sym_7719
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem aux_le_lem_3874 (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_2091 {K : Type} [Field K] [NumberField K] : aux_sym_4157.ht (0 : K) = 0 := by
  simp [aux_sym_4157.ht, Height.logHeight₁_zero]

theorem mvpoly_ring_hom_eq_zero_of_number_field_lem (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : auxDef_9401 (MvPolynomial.map i G))
    (hH : ∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (h_step_6378 : ∀ aux_sym_1403, Real.log (max 1 (house ((G₀.coeff aux_sym_1403 : 𝓞 K) : K))) ≤ L) :
    ∃ (M : AuxNs400 K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_4014 Ω)
        (C : AuxStruct209 Ω)
      (y : Ω) (g : ℕ), M.AuxNs4317 i C y ∧ C.expDef_19 ∧ 2 ≤ g ∧ AuxNs3968 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, aux_sym_42 (RingHom.id K) t₀ y₀ M.g = 0 ∧ aux_sym_4157.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + aux_sym_4157.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, h_step_38034⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with h_step_21895
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with h_step_29193
  have h_step_47360 : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_step_29193, h_step_21895, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have h_step_48329 : Irreducible F := by
    rw [h_step_47360]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have h_step_55878 : MvPolynomial.aeval ![x, y] F = 0 := by rw [h_step_47360, map_mul, hxy, mul_zero]
  have h_step_30144 : auxDef_9401 (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨h_step_48329, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, h_step_55878, hg2, h_step_38034⟩
  have h_step_7190 : 0 < (aux_sym_7834 G₀).natDegree := by
    have h := poly_lt_of_mvpoly_ring_hom_lem h_step_30144
    rwa [eq_of_mvpoly_ring_hom_lem_26, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have aux_sym_8175 : (aux_sym_7834 F).natDegree = (aux_sym_7834 G₀).natDegree := by
    rw [h_step_29193, eq_of_mvpoly_ring_hom_lem_26, natDegree_map_eq_of_injective hfK]
  have aux_sym_6035 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have h_step_9379 : (aux_sym_7834 G₀).natDegree ≤ δ := (mvpoly_poly_le_lem_43 G₀).trans aux_sym_6035
  have hδ1 : 1 ≤ δ := h_step_7190.trans_le h_step_9379
  have h_step_8519 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, aux_sym_2091] at h
  obtain ⟨e, he, hlead, hsep⟩ := alg_hom_eval_ne_zero_of_poly_lem G₀ i δ aux_sym_6035 h_step_48329 h_step_7190
  obtain ⟨C, h_step_2179, h_step_40226⟩ := aux_lem_32638 F x y (e : aux_sym_4014) hx hgen h_step_55878 h_step_48329
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap aux_sym_4014 Ω) e]
    exact isAlgebraic_algebraMap _
  have h_step_17137 : C.t = (x - (e : Ω))⁻¹ := by rw [h_step_2179, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [h_step_17137]; exact mul_inv_cancel₀ hxe
  set g := auxDef_1480 δ (e : 𝓞 K) G₀ with h_step_45057
  have h_step_16576 : g.Monic := poly_of_mvpoly_lem_14 δ _ G₀
  have h_step_26496 : g.natDegree = (aux_sym_7834 G₀).natDegree := poly_eq_of_mvpoly_lem_29 δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := poly_coeff_le_of_mvpoly_lem_5 _ aux_sym_6035
  have hsize := log_coeff_le_of_mvpoly_lem_9 G₀ aux_sym_6035 hL h_step_6378 he
  set h_step_12711 : K →+* Ω := (algebraMap aux_sym_4014 Ω).comp i with hφ
  have h_step_14708 : (aux_sym_7834 G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt h_step_7190)
  have h_step_15077 : (aux_sym_7834 G₀).leadingCoeff.eval₂ (h_step_12711.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((aux_sym_7834 G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have h_step_27547 : (aux_sym_7834 G₀).leadingCoeff.eval₂ (h_step_12711.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [h_step_15077]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr h_step_14708, h⟩
  set a : Ω := (aux_sym_7834 G₀).leadingCoeff.eval₂ (h_step_12711.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with h_step_39045
  have ha0 : a ≠ 0 := mul_ne_zero h_step_27547 (pow_ne_zero _ (by rw [h_step_17137]; exact inv_ne_zero hxe))
  have hax : a ∈ aux_sym_4014⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [h_step_15077]; exact algebra_adjoin_le_adjoin aux_sym_4014 {x} (aeval_mem_adjoin_singleton aux_sym_4014 x)
    · rw [h_step_17137]; exact inv_mem (sub_mem (mem_adjoin_simple_self aux_sym_4014 x)
          (IntermediateField.natCast_mem _ e))
  have aux_sym_398 : MvPolynomial.eval₂ (h_step_12711.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (h_step_12711.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, h_step_29193, MvPolynomial.eval₂_map]; rfl
    rw [← h, h_step_55878]
  have aux_sym_1515 : aux_sym_42 h_step_12711 C.t (a * y) g = 0 := by
    rw [mvpoly_poly_of_ring_hom_lem_2 h_step_12711 G₀ aux_sym_6035 h_step_7190 e x y C.t htx, aux_sym_398, mul_zero]
  have hadj : aux_sym_4014⟮C.t, a * y⟯ = ⊤ := by
    have h := alg_hom_eq_lem_32 x y a (e : aux_sym_4014) hgen ha0 hax
    rwa [← h_step_2179] at h
  have aux_sym_6778 : Function.Injective (aeval C.t : aux_sym_4014[X] →ₐ[aux_sym_4014] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (h_step_12711.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h_step_21895, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact aux_sym_1515
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.aux_sym_327 := by
    rw [natDegree_map_eq_of_injective hfK, h_step_26496, h_step_40226, aux_sym_8175]
  have h_step_22896 := aeval_of_poly_eval_lem C (g.map (mapRingHom f)) (h_step_16576.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at h_step_22896
  obtain ⟨h_step_25591, h_step_5508, h1, h2, h3⟩ := aux_sym_2227 δ hδ1 L hL
  obtain ⟨B, Δ, h_step_20222, hΔ, h_step_12861, h_step_5549⟩ := aux_ne_zero_lem_793 g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) h_step_25591 h_step_16576
    (by rw [h_step_26496]; exact h_step_7190) (by rw [h_step_26496]; exact h_step_9379) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), aux_sym_6778.comp hfK, h_step_22896⟩
  obtain ⟨R, h_step_17599, h_step_10338, h_step_9399⟩ := alg_hom_log_exists_lem Δ (2 * δ ^ 3) _ h_step_5508 hΔ h_step_5549
  have h_step_9427 : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_step_53251 : AuxNs302 g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [h_step_26496]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_step_26496]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, h_step_16576, by rw [h_step_26496]; exact h_step_9379, hw, h_step_20222, hΔ, h_step_17599, h_step_10338,
    ⟨h_step_53251, aux_lem_20031 h_step_12861 h2, aux_lem_20031 h_step_5549 h2, aux_lem_20031 h_step_9399 h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨aux_sym_1515, hadj, h_step_40226.trans (aux_sym_8175.trans h_step_26496.symm)⟩,
        ?_, hg2, h_step_38034, ?_⟩
  ·
    intro v aux_sym_6589
    have hv' : v.1 (x - algebraMap aux_sym_4014 Ω e) < 1 := by
      rw [h_step_2179, map_inv₀] at aux_sym_6589; exact (one_lt_inv_iff₀.mp aux_sym_6589).2
    have h_step_26945 : (aux_sym_7834 F).leadingCoeff.eval (e : aux_sym_4014) ≠ 0 := by
      rw [h_step_29193, eq_of_mvpoly_ring_hom_lem_26, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have h_step_47326 : ((aux_sym_7834 F).map (evalRingHom (e : aux_sym_4014))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [h_step_29193, eq_of_mvpoly_ring_hom_lem_26, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h_step_21895]
    have h := alg_hom_exp_eq_of_mvpoly_lem F x y (e : aux_sym_4014) hgen h_step_55878 h_step_26945 h_step_47326 v hv'
    rw [h_step_2179, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have aux_sym_2202 := aux_le_lem_2895 G δ H hδ hH P hP (ne_zero_of_mvpoly_ring_hom_lem_6 hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : aux_sym_4157.ht (P 0) ≤ 2 * δ + 2 := by
        have h := log_le_lem_635 e (0 : K)
        rw [inv_zero, add_zero, aux_sym_2091, zero_add] at h
        rw [hPe]; linarith [log_le_lem_766 e δ he]
      exact aux_sym_2202.trans (aux_le_lem_3874 δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (aux_sym_7834 G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have h_step_12049 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show aux_sym_42 (RingHom.id K) _ _ g = 0
        rw [mvpoly_poly_of_ring_hom_lem_2 (RingHom.id K)        G₀ aux_sym_6035 h_step_7190 e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            h_step_12049, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : aux_sym_4157.ht (P 0) ≤ aux_sym_4157.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := log_le_lem_635 e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_le_lem_766 e δ he]
        have hA : 1 ≤ H + 1 + aux_sym_4157.ht (P 0 - e)⁻¹ := by linarith [aux_sym_6339 (P 0 - e)⁻¹]
        calc aux_sym_4157.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + aux_sym_4157.ht (P 0)) := aux_sym_2202
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + aux_sym_4157.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := aux_le_lem_3874 δ hA le_rfl

end aux_sym_4781.AuxNs4211
