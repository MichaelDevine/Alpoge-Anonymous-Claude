import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly130

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open Polynomial
variable {s : ℕ}

private theorem aux_le_lem_5827 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem alg_hom_eq_of_aeval_lem {y a : auxDef_5737 s} (hy : IsIntegral (mvpolyDef_89 s) y)
    (ha : aeval a (minpoly (mvpolyDef_89 s) y) = 0) :
    ∃ φ : auxDef_5737 s ≃ₐ[localizationDef_13 s] auxDef_5737 s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) hy, aeval_map_algebraMap]

private theorem poly_alg_hom_eq_lem_52 (y : auxDef_9537 s) :
    ∃ Z : Multiset (auxDef_9537 s), (minpoly (mvpolyDef_89 s) y).map ringHomDef = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mvpolyDef_89 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : auxDef_5737 s ≃ₐ[localizationDef_13 s] auxDef_5737 s, φ (y : auxDef_5737 s) = (z : auxDef_5737 s) := by
  have h_step_32025 : IsIntegral (mvpolyDef_89 s) (y : auxDef_5737 s) := y.2
  have h_step_4248 : minpoly (mvpolyDef_89 s) (y : auxDef_5737 s) = minpoly (mvpolyDef_89 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mvpolyDef_89 s) (y : auxDef_5737 s)).Monic := minpoly.monic h_step_32025
  set p := (minpoly (mvpolyDef_89 s) (y : auxDef_5737 s)).map (algebraMap (mvpolyDef_89 s) (auxDef_5737 s)) with h_step_12248
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have aux_sym_5102 : ∀ a ∈ p.roots, aeval a (minpoly (mvpolyDef_89 s) (y : auxDef_5737 s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, h_step_12248, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mvpolyDef_89 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact aux_sym_5102 a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (auxDef_9537 s) (auxDef_5737 s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_step_4248, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, h_step_12248, hqm.natDegree_map, h_step_4248]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact alg_hom_eq_of_aeval_lem h_step_32025 (aux_sym_5102 a ha)

end aux_sym_4781.aux_sym_8528

open Polynomial IntermediateField aux_sym_4781.aux_sym_8528 in
theorem aux_sym_4781.aux_sym_8528.aux_lem_22430 : aux_sym_4781.aux_sym_8528.auxDef_10436 := by
  intro aux_sym_8163 aux_sym_7685 aux_sym_3095 b N s K _ y hy hX hN hH
  obtain ⟨Z, h_step_14199, hZc, h_step_37618⟩ := poly_alg_hom_eq_lem_52 y
  set q := minpoly (mvpolyDef_89 s) y with hq
  have h_step_32025 : IsIntegral (mvpolyDef_89 s) (y : auxDef_5737 s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (localizationDef_13 s) (y : auxDef_5737 s) = q.map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) h_step_32025
  have hK : minpoly (localizationDef_13 s) (⟨y, hy⟩ : K) = q.map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (auxDef_5737 s)).injective ⟨y, hy⟩).symm
  have h_step_15471 : IsIntegral (localizationDef_13 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have aux_sym_8921 : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := localizationDef_13 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_step_29535 : ∀ z ∈ Z, AuxNs211 aux_sym_3095 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_step_37618 z hz
    have hint : IsIntegral (mvpolyDef_89 s) (φ (y : auxDef_5737 s)) := hφ ▸ z.2
    have e : (⟨φ (y : auxDef_5737 s), hint⟩ : auxDef_9537 s) = z := Subtype.ext hφ
    exact e ▸ (aux_sym_8163 s aux_sym_3095 b b y y hX).2.2.2.2.2.2 φ hint hH
  have aux_sym_5060 : ∀ χ : auxDef_9537 s →+* ℂ, (q.map ringHomDef).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_step_14199, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ aux_sym_3095 * r := fun r hr => by
    have : (2 : ℝ) ≤ aux_sym_3095 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : auxDef_9537 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (ringHomDef (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((aux_sym_3095 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_step_29535 z hz χ r hr hχ
  have hcoeff : ∀ k, AuxNs211 aux_sym_3095 (N * b + N) (ringHomDef (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have h_step_28935 : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((aux_sym_3095 : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, h_step_28935] at h
    rw [← coeff_map, ← coeff_map, aux_sym_5060]
    calc ‖P.coeff k‖ ≤ (((aux_sym_3095 : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((aux_sym_3095 : ℝ) * r) ^ b) ^ N * ((aux_sym_3095 : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans aux_sym_8921)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos aux_sym_8921)
          _ ≤ ((aux_sym_3095 : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((aux_sym_3095 : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨aux_sym_8921.trans ?_, fun k => ?_⟩, aux_sym_8921, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (aux_sym_7685 aux_sym_3095 (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : mvpolyDef_89 s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have h_step_23904 : Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (localizationDef_13 s) (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (localizationDef_13 s) (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank h_step_15471, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (ringHomDef q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff ringHomDef (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map ringHomDef).leadingCoeff ▸ isUnit_one),
        aux_sym_5060, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((aux_sym_3095 : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((aux_sym_3095 : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((aux_sym_3095 : ℝ) * r) ^ N * ((aux_sym_3095 : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 h_step_23904).trans (aux_le_lem_5827 (hu r hr) N)
      _ = ((aux_sym_3095 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, AuxNs211 aux_sym_3095 c (0 : auxDef_9537 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have aux_sym_6653 : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (aux_sym_8163 s aux_sym_3095 (N * b + N) (2 * (N * b + N)) (ringHomDef (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : auxDef_9537 s) : auxDef_5737 s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (auxDef_9537 s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have aux_sym_8175 : IsIntegral (localizationDef_13 s) (y : auxDef_5737 s) := h_step_32025.tower_top
      have h1 := minpoly.coeff_zero_ne_zero aux_sym_8175 fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, ringHomDef (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (ringHomDef (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((aux_sym_3095 : ℝ) * r) ^ (N * b + N) * ((aux_sym_3095 : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((aux_sym_3095 : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((aux_sym_3095 : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((aux_sym_3095 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((aux_sym_3095 : ℝ) * r) ^ N * (((aux_sym_3095 : ℝ) * r) ^ (N * b + N) * ((aux_sym_3095 : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 aux_sym_8921).trans (aux_le_lem_5827 (hu r hr) N)
      _ = ((aux_sym_3095 : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf
