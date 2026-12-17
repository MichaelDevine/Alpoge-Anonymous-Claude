import Proofs.NumberField.NumberFieldMvpolyPolyEq38
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly126
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe35
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe13

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs1290
open NumberField Polynomial IntermediateField Module AuxNs5932 D

theorem mvpoly_eval_ne_zero_lem_8 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (h_step_41509 : G ≠ 0) : ∃ κ ≤ G.totalDegree, (mvpolyPolyCoeffDef_13 G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have aux_sym_8036 : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ h_step_41509 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, h_step_27621⟩ := Finset.exists_mem_eq_sup G.support aux_sym_8036 (fun s ↦ s.sum fun _ e ↦ e)
  have h_step_47446 : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := h_step_27621
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (mvpolyPolyCoeffDef_13 G N).coeff (d 0) = G.coeff d := by
    rw [mvpolyPolyCoeffDef_13, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos h_step_47446, coeff_monomial, if_pos rfl]
    · intro b _ aux_sym_7917
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply aux_sym_7917
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : mvpolyPolyCoeffDef_13 G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have aux_sym_8921 : (mvpolyPolyCoeffDef_13 G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := aux_le_lem_2215 le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra aux_sym_3246
  push_neg at aux_sym_3246
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (mvpolyPolyCoeffDef_13 G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact aux_sym_3246 k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem aux_le_lem_10293 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have h_step_53698 : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) h_step_53698
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem log_le_lem_253 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h_step_53698 : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have h_step_13830 : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have h_step_37282 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have h_step_51393 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have aux_sym_5417 : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have h_step_25591 : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have aux_sym_6589 : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have h_step_50115 : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul h_step_13830 hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem of_number_field_lem_54 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : AuxNs5932.AuxNs302 P n Λ) (hΛ : Λ ≤ Λ') : AuxNs5932.AuxNs302 P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem aux_sym_216 (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (h_step_6378 : ∀ aux_sym_1403, Real.log (max 1 (house ((G₀.coeff aux_sym_1403 : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : AuxNs6245 (MvPolynomial.map i G) x y) :
    ∃ (M : AuxNs400 K δ Λ) (C : AuxStruct209 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.AuxNs4317 i C (algebraMap aux_sym_4014 Ω (i a₀) * y) ∧ aux_sym_953 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → aux_sym_42 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, aux_sym_5102⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with h_step_21895
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have h_step_55273 : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have h_step_47360 : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_step_21895, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have h_step_48329 : Irreducible (MvPolynomial.map f G₀) := by
    rw [h_step_47360]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr h_step_55273)).map MvPolynomial.C)).mpr hirr
  have h_step_55878 : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [h_step_47360, map_mul, aux_sym_5102, mul_zero]
  have h_step_25187 : G₀ ≠ 0 := fun h ↦ h_step_48329.ne_zero (by rw [h, map_zero])
  have aux_sym_6035 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with h_step_50861
  have hN1 : 1 ≤ N := by
    by_contra h0
    have aux_sym_6804 : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp aux_sym_6804
    rw [hc0, MvPolynomial.map_C] at h_step_48329
    by_cases hz : f (G₀.coeff 0) = 0
    · exact h_step_48329.ne_zero (by rw [hz, map_zero])
    · exact h_step_48329.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans aux_sym_6035
  obtain ⟨κ, h_step_12062, ha0⟩ := mvpoly_eval_ne_zero_lem_8 G₀ h_step_25187
  set a₀ : 𝓞 K := (mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := aux_sym_4519 G₀ N a₀ κ with hg
  obtain ⟨h_step_16576, h_step_26496⟩ := poly_eq_of_mvpoly_lem_5 G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have h_step_25190 : aux_sym_953 g N := of_mvpoly_lem_377 G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap aux_sym_4014 Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have aux_sym_398 : MvPolynomial.eval₂ ((algebraMap aux_sym_4014 Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap aux_sym_4014 Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, h_step_55878]
  have aux_sym_1515 : g.eval₂ (eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp f) (x - κ * y)) (algebraMap aux_sym_4014 Ω (f a₀) * y) = 0 := by
    have h := mvpoly_ring_hom_eq_lem_17 ((algebraMap aux_sym_4014 Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, aux_sym_398, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have aux_sym_6778 := aux_lem_22710 f g h_step_16576 x y (f a₀) hA κ hx aux_sym_1515
  have h_step_14454 := alg_hom_eq_lem_189 x y (f a₀) hA κ hxy
  have h_step_26754 := eval_of_mvpoly_ring_hom_lem_4 f G₀ N κ hN1 le_rfl hA h_step_48329
  have aux_sym_4641 : MvPolynomial.aeval ![x - κ * y, algebraMap aux_sym_4014 Ω (f a₀) * y] (aux_sym_5095 (g.map (mapRingHom f))) = 0 := by
    rw [mvpoly_ring_hom_eq_lem_8]
    exact aux_sym_1515
  obtain ⟨C', h_step_56088, h_step_2865⟩ := aux_lem_32638 _ _ _ 0 aux_sym_6778 h_step_14454 aux_sym_4641 h_step_26754
  have h_step_34797 : C'.aux_sym_327 = N := by
    rw [h_step_2865, eq_of_poly_lem_77, natDegree_map_eq_of_injective hfK, h_step_26496]
  have heq : aux_sym_4014⟮x - κ * y⟯ = aux_sym_4014⟮C'.t⟯ := by
    rw [h_step_56088, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self aux_sym_4014 (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self aux_sym_4014 _)
  have hfin : FiniteDimensional aux_sym_4014⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω := ⟨⟨x - κ * y, aux_sym_6778, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 Ω).injective
  have hsep : AuxNs4718.auxDef_12956 aux_sym_4014 (x - κ * y) := ⟨aux_sym_6778, inferInstance⟩
  let C : AuxStruct209 Ω := ⟨x - κ * y, aux_sym_6778, hfin, AuxNs4718.aux_sym_1376 aux_sym_4014 (x - κ * y), AuxNs4718.aux_eq_lem_14274 hsep⟩
  have h_step_40226 : C.aux_sym_327 = N := by
    show finrank aux_sym_4014⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact h_step_34797
  have h_step_25349 : Function.Injective (aeval C.t : aux_sym_4014[X] →ₐ[aux_sym_4014] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap aux_sym_4014 Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap aux_sym_4014 Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact aux_sym_1515
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.aux_sym_327 := by
    rw [natDegree_map_eq_of_injective hfK, h_step_26496, h_step_40226]
  have h_step_22896 := aeval_of_poly_eval_lem C (g.map (mapRingHom f)) (h_step_16576.map _) _ hp0 hpdeg h_step_14454
  rw [Polynomial.map_map] at h_step_22896
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with h_step_39855
  have h_step_14704 : 0 ≤ L₀ := by positivity
  have hE : ∀ aux_sym_1403, house ((G₀.coeff aux_sym_1403 : 𝓞 K) : K) ≤ Real.exp L₀ := fun aux_sym_1403 ↦ by
    have h := h_step_6378 aux_sym_1403
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have h_step_9379 : N ≤ δ := aux_sym_6035
  obtain ⟨h_step_46259, hgs⟩ := le_of_mvpoly_coeff_lem_11 G₀ hN1 h_step_9379 le_rfl h_step_12062 (Real.one_le_exp h_step_14704) hE
  set aux_sym_9057 : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with h_step_16121
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have h_step_24179 : 1 ≤ aux_sym_9057 := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp h_step_14704
    rw [h_step_16121]; nlinarith
  have h_step_47213 : Real.log aux_sym_9057 ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [h_step_16121, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set h_step_24752 : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with h_step_5828
  have h_step_18521 : 0 ≤ h_step_24752 := by positivity
  have h_step_26617 : (2 * δ + 2 : ℕ) * Real.log aux_sym_9057 ≤ h_step_24752 := by
    have h := aux_le_lem_10293 δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log aux_sym_9057 := Real.log_nonneg h_step_24179
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log aux_sym_9057 ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left h_step_47213 (by positivity)
      _ ≤ h_step_24752 := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ h_step_24752 := fun k j ↦ by
    have h1 := (coeff_le_lem_19 g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (aux_sym_9057 ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_step_24179) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log aux_sym_9057 := Real.log_pow _ _
      _ ≤ h_step_24752 := h_step_26617
  have h_step_3601 : Real.log (max 1 (house (a₀ : K))) ≤ h_step_24752 := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log aux_sym_9057 := Real.log_le_log (by positivity) (max_le h_step_24179 h_step_46259)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log aux_sym_9057 := le_mul_of_one_le_left (Real.log_nonneg h_step_24179) (by
          push_cast; linarith)
      _ ≤ h_step_24752 := h_step_26617
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [h_step_26496]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := h_step_25190 k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, h_step_20222, hΔ, h_step_12861, h_step_5549⟩ := aux_ne_zero_lem_793 g δ h_step_24752 h_step_18521 h_step_16576 (by rw [h_step_26496]; exact hN1)
    (by rw [h_step_26496]; exact h_step_9379) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), h_step_25349.comp hfK, h_step_22896⟩
  have h_step_25591 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (h_step_24752 + 1) := by positivity
  obtain ⟨R, h_step_17599, h_step_10338, h_step_9399⟩ := alg_hom_log_exists_lem Δ (2 * δ ^ 3) _ h_step_25591 hΔ h_step_5549
  have h_step_26588 := log_le_lem_253 δ d hδ1 hd H hH
  have h_step_5508 : ((δ : ℝ) + 2) ^ 3 * (h_step_24752 + 1) ≤ Λ := by
    have h_step_46413 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg h_step_25591 h_step_46413) hn
    linarith
  have h_step_22394 : h_step_24752 ≤ ((δ : ℝ) + 2) ^ 3 * (h_step_24752 + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_31695 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (h_step_24752 + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    h_step_26588.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_step_53251 : AuxNs5932.AuxNs302 g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [h_step_26496]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (h_step_22394.trans h_step_5508)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_step_26496]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have h_step_26779 : aux_sym_953 g g.natDegree := by rw [h_step_26496]; exact h_step_25190
  refine ⟨⟨g, B, Δ, R, h_step_16576, by rw [h_step_26496]; exact h_step_9379, hw, h_step_20222, hΔ, h_step_17599, h_step_10338,
    ⟨h_step_53251, of_number_field_lem_54 h_step_12861 h_step_5508, of_number_field_lem_54 h_step_5549 h_step_5508, of_number_field_lem_54 h_step_9399 h_step_31695⟩⟩,
    C, κ, a₀, h_step_12062.trans h_step_9379, ha0, h_step_3601.trans (h_step_22394.trans h_step_5508), rfl, ⟨aux_sym_1515, h_step_14454, h_step_40226.trans h_step_26496.symm⟩,
    h_step_26779, ?_⟩
  intro P hP
  have h := mvpoly_ring_hom_eq_lem_17 (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have h_step_12049 : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [h_step_12049, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.aux_sym_5167.AuxNs4750.aux_lem_20223 : AuxNs1290 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, h_step_6378⟩ := mvpoly_finrank_le_lem_6 G δ H hδ hH
  have h_step_8519 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show aux_sym_4157.ht (0 : K) = 0 by simp [aux_sym_4157.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have h_step_325 : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact aux_sym_216 δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H h_step_8519 _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    h_step_325 h_step_6378 hδ hgen

end aux_sym_5167.AuxNs4750.AuxNs1290
