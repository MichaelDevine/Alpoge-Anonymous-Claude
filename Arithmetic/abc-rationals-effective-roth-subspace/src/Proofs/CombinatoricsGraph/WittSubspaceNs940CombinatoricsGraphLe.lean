import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open Polynomial
variable {s : ℕ}

private theorem combinatorics_graph_le_lem_1742 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem combinatorics_graph_eq_lem_1684 {y a : artinGaloisDef_666 s} (hy : IsIntegral (mvpolyPolyDef_380 s) y)
    (ha : aeval a (minpoly (mvpolyPolyDef_380 s) y) = 0) :
    ∃ φ : artinGaloisDef_666 s ≃ₐ[artinGaloisDef_1536 s] artinGaloisDef_666 s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (artinGaloisDef_1536 s) hy, aeval_map_algebraMap]

private theorem combinatorics_graph_eq_of_card_nat_deg_lem (y : artinGaloisDef_1112 s) :
    ∃ Z : Multiset (artinGaloisDef_1112 s), (minpoly (mvpolyPolyDef_380 s) y).map artinGaloisDef_46 = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mvpolyPolyDef_380 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : artinGaloisDef_666 s ≃ₐ[artinGaloisDef_1536 s] artinGaloisDef_666 s, φ (y : artinGaloisDef_666 s) = (z : artinGaloisDef_666 s) := by
  have h_step_hyp_36306 : IsIntegral (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s) := y.2
  have h_ne_zero_hyp_136 : minpoly (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s) = minpoly (mvpolyPolyDef_380 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s)).Monic := minpoly.monic h_step_hyp_36306
  set p := (minpoly (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s)).map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)) with h_step_hyp_13888
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a ∈ p.roots, aeval a (minpoly (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, h_step_hyp_13888, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mvpolyPolyDef_380 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (artinGaloisDef_1112 s) (artinGaloisDef_666 s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_ne_zero_hyp_136, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, h_step_hyp_13888, hqm.natDegree_map, h_ne_zero_hyp_136]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact combinatorics_graph_eq_lem_1684 h_step_hyp_36306 (witt_subspace_prop_of_mvpoly_poly_lem_138 a ha)

end ExplicitBounds.WittSubspaceNs940

open Polynomial IntermediateField ExplicitBounds.WittSubspaceNs940 in
theorem ExplicitBounds.WittSubspaceNs940.combinatorics_graph_eq_lem_4220 : ExplicitBounds.WittSubspaceNs940.IsArtinGaloisEqPred1632 := by
  intro IsFinrankClosedConvexExistsPred IsMatrixLinearExistsPred430 AlgClosureLoc4 b N s K _ y hy hX hN hH
  obtain ⟨Z, h_step_hyp_16092, hZc, h_step_hyp_42610⟩ := combinatorics_graph_eq_of_card_nat_deg_lem y
  set q := minpoly (mvpolyPolyDef_380 s) y with hq
  have h_step_hyp_36306 : IsIntegral (mvpolyPolyDef_380 s) (y : artinGaloisDef_666 s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (artinGaloisDef_1536 s) (y : artinGaloisDef_666 s) = q.map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (artinGaloisDef_1536 s) h_step_hyp_36306
  have hK : minpoly (artinGaloisDef_1536 s) (⟨y, hy⟩ : K) = q.map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (artinGaloisDef_666 s)).injective ⟨y, hy⟩).symm
  have h_step_hyp_17542 : IsIntegral (artinGaloisDef_1536 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have IsPolyCoeffNatDegLePred6 : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := artinGaloisDef_1536 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_mem_hyp_2262 : ∀ z ∈ Z, PolynomialRingsNs56 AlgClosureLoc4 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_step_hyp_42610 z hz
    have hint : IsIntegral (mvpolyPolyDef_380 s) (φ (y : artinGaloisDef_666 s)) := hφ ▸ z.2
    have e : (⟨φ (y : artinGaloisDef_666 s), hint⟩ : artinGaloisDef_1112 s) = z := Subtype.ext hφ
    exact e ▸ (IsFinrankClosedConvexExistsPred s AlgClosureLoc4 b b y y hX).2.2.2.2.2.2 φ hint hH
  have mvpoly_poly_coeff_eq_lem_106 : ∀ χ : artinGaloisDef_1112 s →+* ℂ, (q.map artinGaloisDef_46).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_step_hyp_16092, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ AlgClosureLoc4 * r := fun r hr => by
    have : (2 : ℝ) ≤ AlgClosureLoc4 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : artinGaloisDef_1112 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (artinGaloisDef_46 (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((AlgClosureLoc4 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_mem_hyp_2262 z hz χ r hr hχ
  have hcoeff : ∀ k, PolynomialRingsNs56 AlgClosureLoc4 (N * b + N) (artinGaloisDef_46 (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have h_eq_hyp_4996 : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((AlgClosureLoc4 : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, h_eq_hyp_4996] at h
    rw [← coeff_map, ← coeff_map, mvpoly_poly_coeff_eq_lem_106]
    calc ‖P.coeff k‖ ≤ (((AlgClosureLoc4 : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((AlgClosureLoc4 : ℝ) * r) ^ b) ^ N * ((AlgClosureLoc4 : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans IsPolyCoeffNatDegLePred6)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos IsPolyCoeffNatDegLePred6)
          _ ≤ ((AlgClosureLoc4 : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((AlgClosureLoc4 : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨IsPolyCoeffNatDegLePred6.trans ?_, fun k => ?_⟩, IsPolyCoeffNatDegLePred6, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (IsMatrixLinearExistsPred430 AlgClosureLoc4 (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ K : mvpolyPolyDef_380 s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have h_finrank_le_hyp_74 : Module.finrank (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (artinGaloisDef_1536 s) (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank h_step_hyp_17542, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (artinGaloisDef_46 q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff artinGaloisDef_46 (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map artinGaloisDef_46).leadingCoeff ▸ isUnit_one),
        mvpoly_poly_coeff_eq_lem_106, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((AlgClosureLoc4 : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (artinGaloisDef_1536 s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((AlgClosureLoc4 : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((AlgClosureLoc4 : ℝ) * r) ^ N * ((AlgClosureLoc4 : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 h_finrank_le_hyp_74).trans (combinatorics_graph_le_lem_1742 (hu r hr) N)
      _ = ((AlgClosureLoc4 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, PolynomialRingsNs56 AlgClosureLoc4 c (0 : artinGaloisDef_1112 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have core_arithmetic_exists_lem_828 : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (IsFinrankClosedConvexExistsPred s AlgClosureLoc4 (N * b + N) (2 * (N * b + N)) (artinGaloisDef_46 (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (artinGaloisDef_1112 s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have polynomial_rings_eq_lem_5492 : IsIntegral (artinGaloisDef_1536 s) (y : artinGaloisDef_666 s) := h_step_hyp_36306.tower_top
      have h1 := minpoly.coeff_zero_ne_zero polynomial_rings_eq_lem_5492 fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, artinGaloisDef_46 (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (artinGaloisDef_46 (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((AlgClosureLoc4 : ℝ) * r) ^ (N * b + N) * ((AlgClosureLoc4 : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((AlgClosureLoc4 : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((AlgClosureLoc4 : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((AlgClosureLoc4 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((AlgClosureLoc4 : ℝ) * r) ^ N * (((AlgClosureLoc4 : ℝ) * r) ^ (N * b + N) * ((AlgClosureLoc4 : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 IsPolyCoeffNatDegLePred6).trans (combinatorics_graph_le_lem_1742 (hu r hr) N)
      _ = ((AlgClosureLoc4 : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf
