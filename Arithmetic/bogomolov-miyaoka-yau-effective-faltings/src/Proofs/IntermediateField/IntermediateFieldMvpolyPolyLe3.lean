module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open Polynomial

theorem norm_coeff_le_of_complex_lem (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (aux_sym_5944 : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => aux_sym_5944 z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := aux_sym_5944 a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have h_step_18645 : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖((Z.map fun z => X - C z).prod).coeff 0‖ * ‖a‖
          ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := mul_le_mul (hQ 0) ha (norm_nonneg _) hB
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          have : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by positivity
          rw [pow_succ, pow_succ]; nlinarith
    · rw [coeff_mul_X_sub_C]
      calc ‖((Z.map fun z => X - C z).prod).coeff k - ((Z.map fun z => X - C z).prod).coeff (k + 1) * a‖
          ≤ ‖((Z.map fun z => X - C z).prod).coeff k‖ + ‖((Z.map fun z => X - C z).prod).coeff (k + 1)‖ * ‖a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
            add_le_add (hQ k) (mul_le_mul (hQ _) ha (norm_nonneg _) hB)
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          rw [pow_succ, pow_succ]; nlinarith

theorem norm_card_le_of_complex_lem (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]

theorem aux_le_lem_5827 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)

theorem aux_le_lem_10432 {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem IntermediateFieldMvpolyNs2.eq_of_poly_ring_hom_lem_42 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]

variable {s : ℕ}

theorem alg_hom_eq_of_aeval_lem {y a : auxDef_5737 s} (hy : IsIntegral (mvpolyDef_89 s) y)
    (ha : aeval a (minpoly (mvpolyDef_89 s) y) = 0) : ∃ φ : auxDef_5737 s ≃ₐ[localizationDef_13 s] auxDef_5737 s, φ y = a := by
  have aux_sym_8175 : IsIntegral (localizationDef_13 s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) hy
  have aux_sym_5102 : aeval a (minpoly (localizationDef_13 s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' aux_sym_8175.isAlgebraic aux_sym_5102

theorem poly_alg_hom_eq_lem_52 (y : auxDef_9537 s) :
    ∃ Z : Multiset (auxDef_9537 s), (minpoly (mvpolyDef_89 s) y).map ringHomDef = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mvpolyDef_89 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : auxDef_5737 s ≃ₐ[localizationDef_13 s] auxDef_5737 s, φ (y : auxDef_5737 s) = (z : auxDef_5737 s) := by
  have h_step_32025 : IsIntegral (mvpolyDef_89 s) (y : auxDef_5737 s) := y.2
  have h_step_4248 : minpoly (mvpolyDef_89 s) (y : auxDef_5737 s) = minpoly (mvpolyDef_89 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mvpolyDef_89 s) (y : auxDef_5737 s)).Monic := minpoly.monic h_step_32025
  set p := (minpoly (mvpolyDef_89 s) (y : auxDef_5737 s)).map (algebraMap (mvpolyDef_89 s) (auxDef_5737 s)) with h_step_12248
  have aux_sym_6094 : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq aux_sym_6094 hcard
  have aux_sym_5102 : ∀ a ∈ p.roots, aeval a (minpoly (mvpolyDef_89 s) (y : auxDef_5737 s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, h_step_12248, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mvpolyDef_89 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact aux_sym_5102 a ha⟩
  set Z : Multiset (auxDef_9537 s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : auxDef_9537 s) with aux_sym_5944
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (auxDef_9537 s) (auxDef_5737 s)) Subtype.val_injective
    have hL : ((minpoly (mvpolyDef_89 s) y).map ringHomDef).map (algebraMap (auxDef_9537 s) (auxDef_5737 s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_step_4248]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (auxDef_9537 s) (auxDef_5737 s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [aux_sym_5944, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [aux_sym_5944, Multiset.card_map, Multiset.card_attach, hcard, h_step_12248, hqm.natDegree_map, h_step_4248]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (aux_sym_5944 ▸ hz)
    exact alg_hom_eq_of_aeval_lem h_step_32025 (aux_sym_5102 a ha)

end aux_sym_5167.aux_sym_10678.AuxNs6472

open Polynomial IntermediateField aux_sym_5167.aux_sym_10678.AuxNs6472 in
theorem aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_22430 : aux_sym_5167.aux_sym_10678.AuxNs6472.auxDef_10436 := by
  intro aux_sym_8163 aux_sym_7685 aux_sym_3095 b N s K _ y hy hX hN hH
  obtain ⟨Z, h_step_14199, hZc, h_step_37618⟩ := poly_alg_hom_eq_lem_52 y
  have hyI : IsIntegral (mvpolyDef_89 s) y := integralClosure.isIntegral y
  have h_step_32025 : IsIntegral (mvpolyDef_89 s) (y : auxDef_5737 s) := y.2
  have hqm : (minpoly (mvpolyDef_89 s) y).Monic := minpoly.monic hyI
  have h_step_4248 : minpoly (mvpolyDef_89 s) (y : auxDef_5737 s) = minpoly (mvpolyDef_89 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (localizationDef_13 s) (y : auxDef_5737 s) =
      (minpoly (mvpolyDef_89 s) y).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)) := by
    rw [← h_step_4248]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) h_step_32025
  have hK : minpoly (localizationDef_13 s) (⟨y, hy⟩ : K) = (minpoly (mvpolyDef_89 s) y).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (auxDef_5737 s)).injective ⟨y, hy⟩).symm
  have h_step_15471 : IsIntegral (localizationDef_13 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have aux_sym_8921 : (minpoly (mvpolyDef_89 s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := localizationDef_13 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_step_29535 : ∀ z ∈ Z, AuxNs211 aux_sym_3095 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_step_37618 z hz
    have hint : IsIntegral (mvpolyDef_89 s) (φ (y : auxDef_5737 s)) := by
      rw [hφ]
      exact z.2
    have h := (aux_sym_8163 s aux_sym_3095 b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : auxDef_5737 s), hint⟩ : auxDef_9537 s) = z := Subtype.ext hφ
    rwa [e] at h
  have aux_sym_5060 : ∀ χ : auxDef_9537 s →+* ℂ,
      ((minpoly (mvpolyDef_89 s) y).map ringHomDef).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_step_14199, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ aux_sym_3095 * r := fun r hr => by
    have : (2 : ℝ) ≤ aux_sym_3095 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : auxDef_9537 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (ringHomDef (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((aux_sym_3095 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_step_29535 z hz χ r hr hχ
  have hcoeff : ∀ k, AuxNs211 aux_sym_3095 (N * b + N) (ringHomDef ((minpoly (mvpolyDef_89 s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (ringHomDef ((minpoly (mvpolyDef_89 s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← aux_sym_5060, coeff_map, coeff_map]
    rw [e]
    refine (norm_coeff_le_of_complex_lem _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact aux_le_lem_10432 (hu r hr) b aux_sym_8921
  refine ⟨⟨aux_sym_8921.trans ?_, fun k => ?_⟩, aux_sym_8921, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (aux_sym_7685 aux_sym_3095 (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have aux_sym_6778 := trace_eq_finrank_mul_minpoly_nextCoeff (localizationDef_13 s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : mvpolyDef_89 s) * -(minpoly (mvpolyDef_89 s) y).nextCoeff, ?_, ?_⟩
    · rw [aux_sym_6778, hK, nextCoeff_map (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ aux_sym_3095 * r := by linarith [hu r hr]
      have hfd : Module.finrank (localizationDef_13 s) (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (mvpolyDef_89 s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank h_step_15471, hK, hqm.natDegree_map]
      have : Module.Free (localizationDef_13 s) (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (localizationDef_13 s) (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (ringHomDef (minpoly (mvpolyDef_89 s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← IntermediateFieldMvpolyNs2.eq_of_poly_ring_hom_lem_42 hqm, ← IntermediateFieldMvpolyNs2.eq_of_poly_ring_hom_lem_42 (hqm.map _), aux_sym_5060,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := norm_card_le_of_complex_lem _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have h_step_23904 : Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (mvpolyDef_89 s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have h_step_41197 : ((Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mvpolyDef_89 s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast h_step_23904
      calc (Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (mvpolyDef_89 s) y).natDegree * ((aux_sym_3095 : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (localizationDef_13 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mvpolyDef_89 s) y).natDegree : ℝ)) *
            ((aux_sym_3095 : ℝ) * r) ^ b := by ring
        _ ≤ N * ((aux_sym_3095 : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right h_step_41197 (pow_nonneg hu0 _)
        _ ≤ ((aux_sym_3095 : ℝ) * r) ^ N * ((aux_sym_3095 : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (aux_le_lem_5827 (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((aux_sym_3095 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, AuxNs211 aux_sym_3095 c (0 : auxDef_9537 s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have aux_sym_6653 : 0 < (minpoly (mvpolyDef_89 s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (mvpolyDef_89 s) y).coeff 0, -aeval y (divX (minpoly (mvpolyDef_89 s) y)), ?_, ?_,
        fun _ h => ?_,
        (aux_sym_8163 s aux_sym_3095 (N * b + N) (2 * (N * b + N)) (ringHomDef ((minpoly (mvpolyDef_89 s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (mvpolyDef_89 s) y)) : auxDef_9537 s) : auxDef_5737 s) =
            -aeval (y : auxDef_5737 s) (divX (minpoly (mvpolyDef_89 s) y)) := by
          rw [show ((-aeval y (divX (minpoly (mvpolyDef_89 s) y)) : auxDef_9537 s) : auxDef_5737 s) =
            -((aeval y (divX (minpoly (mvpolyDef_89 s) y)) : auxDef_9537 s) : auxDef_5737 s) from rfl]
          congr 1
          exact (aeval_algHom_apply (auxDef_9537 s).val y _).symm
        have e2 : aeval (y : auxDef_5737 s) (divX (minpoly (mvpolyDef_89 s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (mvpolyDef_89 s) y)).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (mvpolyDef_89 s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (mvpolyDef_89 s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have aux_sym_8175 : IsIntegral (localizationDef_13 s) (y : auxDef_5737 s) := h_step_32025.tower_top
        have h_step_2737 : (y : auxDef_5737 s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero aux_sym_8175 h_step_2737
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ aux_sym_3095 * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (mvpolyDef_89 s) y)) =
            ∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) y).natDegree, ringHomDef ((minpoly (mvpolyDef_89 s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (mvpolyDef_89 s) y)).natDegree < (minpoly (mvpolyDef_89 s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) y).natDegree,
              χ (ringHomDef ((minpoly (mvpolyDef_89 s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) y).natDegree,
              ‖χ (ringHomDef ((minpoly (mvpolyDef_89 s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) y).natDegree,
              ((aux_sym_3095 : ℝ) * r) ^ (N * b + N) * ((aux_sym_3095 : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((aux_sym_3095 : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((aux_sym_3095 : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((aux_sym_3095 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (mvpolyDef_89 s) y).natDegree * (((aux_sym_3095 : ℝ) * r) ^ (N * b + N) * ((aux_sym_3095 : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((aux_sym_3095 : ℝ) * r) ^ N * (((aux_sym_3095 : ℝ) * r) ^ (N * b + N) * ((aux_sym_3095 : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 aux_sym_8921).trans (aux_le_lem_5827 (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((aux_sym_3095 : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
