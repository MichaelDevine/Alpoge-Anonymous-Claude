import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly69
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly9
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq19
import Proofs.General.AuxLemmas447

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.G

open aux_sym_1422 aux_sym_2662 MvPolynomial AuxNs6287.aux_sym_7729 aux_sym_2662.Z.aux_sym_8946
open AuxNs4326 (aux_sym_7125)

theorem aux_sym_3465 {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), ⇑D' = ⇑D ∧ (∀ u, u ∈ C ↔ D u = 0) ∧ IsAlgClosed C ∧
      ∀ u, IsAlgebraic C u → D u = 0 := by
  let C : IntermediateField ℚ ℂ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a * b) = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a + b) = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap (⟨_, k.algebraMap_mem r⟩ : k)
      inv_mem' := fun a (ha : D a = 0) => show D a⁻¹ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  let D' : Derivation C ℂ ℂ := Derivation.mk' ⟨⟨D, D.map_add⟩, fun c u => by
    show D ((c : ℂ) * u) = (c : ℂ) * D u
    rw [D.leibniz, show D c = 0 from c.2]; simp⟩ fun a b => D.leibniz a b
  have ha : ∀ u, IsAlgebraic C u → D u = 0 := fun u hu => by
    have h1 := D'.map_aeval (minpoly C u) u
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      ((minpoly.irreducible hu.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨C, D', rfl, fun _ => Iff.rfl, IsAlgClosed.of_exists_root _ fun p _ hp => ?_, ha⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (Polynomial.degree_pos_of_irreducible hp).ne'
  refine ⟨⟨z, ha z ⟨p, hp.ne_zero, hz⟩⟩, (algebraMap C ℂ).injective ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  exact hz

theorem card_le_of_intermediate_field_derivation_lem_2 (rat : auxDef_4220) {C : IntermediateField ℚ ℂ} (D : Derivation C ℂ ℂ) [IsAlgClosed C] (hC : ∀ u, D u = 0 → u ∈ C)
    {ι : Type} [Fintype ι] [Nonempty ι] (t P Q R : ι → ℂ) (h : ∀ i, D (t i) ≠ 0 ∧ auxDef_1317 D (t i) (P i) (Q i) (R i))
    (hn : ∀ i k, i ≠ k → ∀ N, ¬ complexDef_349 N (auxDef_2825 Q R i) (auxDef_2825 Q R k)) :
    Fintype.card ι + 1 ≤ aux_sym_7125 C t + aux_sym_7125 C (auxDef_2825 Q R) := by
  rcases aux_sym_2662.aux_sym_214.aux_sym_6876 C ℂ D (fun f hf => ⟨⟨f, hC f hf⟩, rfl⟩) ι t P Q R (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) with h1 | ⟨i, k, hik, h1, h2⟩
  · rw [← AuxNs4326.aux_sym_7320.aux_eq_lem_7652, ← AuxNs4326.aux_sym_7320.aux_eq_lem_7652] at h1
    exact_mod_cast h1
  obtain ⟨H, H0, aux_sym_1830⟩ := aux_sym_2662.Z.IntermediateFieldDerivationNs15.mvpoly_aeval_ne_zero_lem_22 _ _ h1
  obtain ⟨G, aux_sym_4746, aux_sym_10880⟩ := aux_sym_2662.Z.IntermediateFieldDerivationNs15.mvpoly_aeval_ne_zero_lem_22 _ _ h2
  have e : ∀ f : ι → ℂ, f ∘ ![i, k] = ![f i, f k] := fun f => funext fun j => by fin_cases j <;> rfl
  obtain ⟨N, -, hN⟩ := rat C D (t ∘ ![i, k]) (P ∘ ![i, k]) (Q ∘ ![i, k]) (R ∘ ![i, k]) H G (fun j => h _) H0 aux_sym_4746
    (by rwa [e]) (by rw [← e] at aux_sym_10880; exact aux_sym_10880)
  exact (hn i k hik N hN).elim

theorem iff_of_intermediate_field_derivation_lem {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) {t P Q R : ℂ} (h : auxDef_1317 D t P Q R) :
    D (1728 * Q ^ 3 / (Q ^ 3 - R ^ 2)) = 0 ↔ D t = 0 := by
  obtain ⟨h0, -, hQ, hR⟩ := h
  have hd := sub_ne_zero.2 h0
  have e := div_mul_cancel₀ (1728 * Q ^ 3) hd
  generalize 1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = x at e ⊢
  have c : D 1728 = 0 := by exact_mod_cast D.map_natCast 1728
  have e' := congrArg D (show x * (Q * Q * Q - R * R) = 1728 * (Q * Q * Q) by linear_combination e)
  simp only [D.leibniz, map_sub, smul_eq_mul, c, hQ, hR] at e'
  have key : D x * (Q ^ 3 - R ^ 2) = -20736 * Q ^ 2 * R * D t := by linear_combination e' - 12 * P * D t * e
  refine ⟨fun hx => by_contra fun ht => ?_, fun ht => (mul_eq_zero.1 (by rw [key, ht, mul_zero])).resolve_right hd⟩
  rw [hx, zero_mul] at key
  have q0 : Q ≠ 0 := fun q => by
    rw [q, map_zero] at hQ
    have : R = 0 := by have := (mul_eq_zero.1 hQ.symm).resolve_left ht; linear_combination (-1 / 4) * this
    exact h0 (by rw [q, this]; ring)
  have aux_sym_6612 : R ≠ 0 := fun r => by
    rw [r, map_zero] at hR
    exact pow_ne_zero 2 q0 (by have := (mul_eq_zero.1 hR.symm).resolve_left ht; linear_combination (-1 / 6) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 q0)) aux_sym_6612) ht key.symm

theorem mem_of_intermediate_field_poly_lem_2 {C : IntermediateField ℚ ℂ} {S : Set ℂ} {p : Polynomial ℂ} {u : ℂ} (h0 : p ≠ 0)
    (hc : ∀ d, p.coeff d ∈ intermediateFieldDef_15 C S) (hu : p.eval u = 0) : u ∈ intermediateFieldDef_15 C S := by
  let L := algebraicClosure (IntermediateField.adjoin C S) ℂ
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L ℂ) p).2
    fun d => ⟨⟨_, mem_algebraicClosure_iff.2 (intermediate_field_iff_lem_2.1 (hc d))⟩, rfl⟩)
  exact intermediate_field_iff_lem_2.2 (IsAlgebraic.restrictScalars _ (S := L)
    ⟨q, fun h => h0 (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at hu⟩)

theorem card_eq_of_intermediate_field_complex_lem {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T : Finset (Fin n)) :
    ∃ I ⊆ T, I.card = aux_sym_7125 k (fun i : T => x i) ∧ AlgebraicIndependent k (fun i : I => x i) ∧
      ∀ a ∈ T, x a ∈ intermediateFieldDef_15 k (x '' (I : Set (Fin n))) := by
  obtain ⟨I, h1, h2, h3⟩ := R.aux_decl_210 (k := k) fun i : T => x i
  have hm : ∀ i : I.map (Function.Embedding.subtype _), ∃ j : I, j.1.1 = i.1 := fun i =>
    (Finset.mem_map.1 i.2).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩
  choose f hf using hm
  refine ⟨I.map (Function.Embedding.subtype _), fun i hi => (Finset.mem_map.1 hi).elim fun j e => e.2 ▸ j.2,
    (Finset.card_map _).trans h1, ?_, fun a ha => aux_le_lem_4483 ?_ (intermediate_field_iff_lem_2.2 (h3 ⟨a, ha⟩))⟩
  · have := h2.comp f fun i i' e => Subtype.ext (by rw [← hf i, ← hf i', e])
    rwa [show (fun i : I => x i.1.1) ∘ f = fun i => x i.1 from funext fun i => congrArg x (hf i)] at this
  · rintro _ ⟨j, rfl⟩
    exact aux_subset_lem_181 _ ⟨j.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ j.2), rfl⟩

theorem aux_sym_216 (rat : auxDef_4220) {n : ℕ} (aux_sym_5336 : IntermediateField ℚ ℂ) (aux_sym_4293 : Countable aux_sym_5336) (hq : algebraicClosure ℚ ℂ ≤ aux_sym_5336)
    (D : Derivation aux_sym_5336 ℂ ℂ) (t P Q R : Fin n → ℂ) (g : Fin n → Fin 2 → Fin 2 → ℂ) (s c : ℂ) (T aux_sym_1951 : Finset (Fin n))
    (a : Fin n → Fin n) (H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ)) (a1 : ∀ i ∈ aux_sym_1951, a i = i)
    (a2 : ∀ i, i ∉ aux_sym_1951 → a i ∈ T) (aux_sym_8036 : ∃ i, D (t i) ≠ 0) (hR : ∀ i, auxDef_1317 D (t i) (P i) (Q i) (R i)) (c1 : c ∈ aux_sym_5336)
    (c0 : c ≠ 0) (hH : ∀ i r r' d e, ((H i r r').coeff d).coeff e ∈ aux_sym_5336)
    (hg : ∀ i r r', (H i r r').map (Polynomial.evalRingHom s) ≠ 0 ∧ (H i r r').evalEval s (g i r r') = 0)
    (hd : ∀ i, g i 0 0 * g i 1 1 - g i 0 1 * g i 1 0 ≠ 0) (hc : ∀ i ∈ aux_sym_1951, g i 1 0 ≠ 0)
    (hm : ∀ i, g i 0 0 * (c * t (a i)) + g i 0 1 - c * t i * (g i 1 0 * (c * t (a i)) + g i 1 1) = 0) :
    ∃ (k : IntermediateField ℚ ℂ) (J T1 I : Finset (Fin n)), aux_sym_5336 ≤ k ∧ AuxNs11 k (auxDef_2825 Q R) J T1 I ∧
      T1.card + ((J \ aux_sym_1951).image a).card ≤ I.card + T.card := by
  classical
  obtain ⟨C, D', aux_sym_1682, aux_sym_10237, ac, hC⟩ := aux_sym_3465 D
  have h_step_42842 : aux_sym_5336 ≤ C := fun u hu => (aux_sym_10237 u).2 (D.map_algebraMap (⟨u, hu⟩ : aux_sym_5336))
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Finset (Fin n), ∀ i, i ∈ J ↔ D (t i) = 0 := ⟨Finset.univ.filter fun i => D (t i) = 0, by simp⟩
  have hx : ∀ i, D (auxDef_2825 Q R i) = 0 ↔ i ∈ J := fun i => (iff_of_intermediate_field_derivation_lem D (hR i)).trans (aux_sym_5952 i).symm
  obtain ⟨T1, t1, t2, aux_sym_9222⟩ := aux_sym_2662.Z.IntermediateFieldDerivationNs15.aux_lem_21106 Jᶜ (fun i k => ∃ N, complexDef_349 N (auxDef_2825 Q R i) (auxDef_2825 Q R k))
    (fun i k ⟨N, h⟩ => ⟨N, aux_sym_1422.J.aux_lem_25185 _ _ _ h⟩) fun i => ⟨1, of_complex_lem_624 _⟩
  obtain ⟨i0, aux_sym_8999⟩ := aux_sym_8036
  obtain ⟨aux_sym_3389, aux_sym_989, -⟩ := aux_sym_9222 i0 (Finset.mem_compl.2 (mt (aux_sym_5952 i0).1 aux_sym_8999))
  have : Nonempty T1 := ⟨⟨aux_sym_3389, aux_sym_989⟩⟩
  have h1 := card_le_of_intermediate_field_derivation_lem_2 rat D' (fun u hu => (aux_sym_10237 u).2 (aux_sym_1682 ▸ hu)) (fun i : T1 => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
    (fun i => by rw [aux_sym_1682]; exact ⟨mt (aux_sym_5952 i).2 (Finset.mem_compl.1 (t1 i.2)), hR i⟩)
    fun i k hik N hN => t2 i i.2 k k.2 (fun e => hik (Subtype.ext e)) ⟨N, hN⟩
  change _ ≤ _ + aux_sym_7125 C fun i : T1 => auxDef_2825 Q R i at h1
  generalize auxDef_2825 Q R = x at *
  let k := IntermediateField.adjoin ℚ ((aux_sym_5336 : Set ℂ) ∪ x '' (J : Set (Fin n)))
  have h_step_50032 : aux_sym_5336 ≤ k := fun u hu => IntermediateField.subset_adjoin _ _ (Or.inl hu)
  have aux_sym_9900 : ∀ i ∈ J, x i ∈ k := fun i hi => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi, rfl⟩)
  have aux_sym_8232 : k ≤ C := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (h | ⟨i, hi, rfl⟩)
    exacts [h_step_42842 h, (aux_sym_10237 _).2 ((hx i).2 hi)])
  have hmem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i) := fun i => ⟨fun h => isAlgebraic_algebraMap (⟨x i, aux_sym_9900 i h⟩ : k),
    fun h => (hx i).1 (hC _ (of_intermediate_field_complex_lem_14 k C aux_sym_8232 h))⟩
  obtain ⟨I, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := card_eq_of_intermediate_field_complex_lem k x T1
  have h2 : aux_sym_7125 C (fun i : T1 => x i) ≤ I.card := by
    let : Algebra k C := (IntermediateField.inclusion aux_sym_8232).toAlgebra
    have : IsScalarTower k C ℂ := .of_algebraMap_eq fun _ => rfl
    have := aux_sym_2662.S.IntermediateFieldMvpolyNs13.aux_lem_20051 k C ℂ (Set.range fun i : T1 => x i)
    rw [← AuxNs4326.aux_sym_7320.aux_eq_lem_7652, ← AuxNs4326.aux_sym_7320.aux_eq_lem_7652, ← aux_sym_4725] at this
    exact_mod_cast this
  have hsub : (J \ aux_sym_1951).image a ⊆ T := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact a2 i (Finset.mem_sdiff.1 hi).2
  have h3 : aux_sym_7125 C (fun i : T1 => t i) ≤ Fintype.card (Option ↥(T \ (J \ aux_sym_1951).image a)) := by
    let gen : Option ↥(T \ (J \ aux_sym_1951).image a) → ℂ := fun o => o.elim s fun b => t b
    have aux_sym_8722 : ∀ o, gen o ∈ intermediateFieldDef_15 C (Set.range gen) := fun o => aux_subset_lem_181 _ ⟨o, rfl⟩
    have aux_sym_9569 : ∀ u, u ^ 2 ∈ intermediateFieldDef_15 C (Set.range gen) → u ∈ intermediateFieldDef_15 C (Set.range gen) := fun u => aux_mem_lem_1282 two_pos
    have aux_sym_5538 : ∀ u ∈ C, u ∈ intermediateFieldDef_15 C (Set.range gen) := fun u hu => (intermediateFieldDef_15 C _).algebraMap_mem ⟨u, hu⟩
    have gg : ∀ i r r', g i r r' ∈ intermediateFieldDef_15 C (Set.range gen) := fun i r r' => mem_of_intermediate_field_poly_lem_2 (hg i r r').1 (fun d => by
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      exact sum_mem fun e _ => mul_mem (aux_sym_5538 _ (h_step_42842 (hH i r r' d e))) (pow_mem (aux_sym_8722 none) _))
      ((Polynomial.map_evalRingHom_eval _ _ _).trans (hg i r r').2)
    refine card_le_lem_299 _ gen fun i => ?_
    generalize intermediateFieldDef_15 C (Set.range gen) = L at *
    have aux_sym_9065 := aux_sym_5538 c (h_step_42842 c1)
    have aux_sym_3795 : ∀ u, c * u ∈ L → u ∈ L := fun u h => mem_of_intermediate_field_lem_15 h aux_sym_9065 c0 (mul_comm _ _)
    have hT : ∀ b ∈ T, c * t b ∈ L := fun b hb => by
      by_cases h : b ∈ (J \ aux_sym_1951).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have z := mul_mem aux_sym_9065 (aux_sym_5538 _ ((aux_sym_10237 _).2 ((aux_sym_5952 i).1 (Finset.mem_sdiff.1 hi).1)))
        refine mem_of_intermediate_field_lem_15 (sub_mem (mul_mem z (gg i 1 1)) (gg i 0 1)) (sub_mem (gg i 0 0) (mul_mem z (gg i 1 0)))
          (fun h0 => hd i ?_) (by linear_combination hm i)
        linear_combination (g i 1 1 + g i 1 0 * (c * t (a i))) * h0 - g i 1 0 * hm i
      · exact mul_mem aux_sym_9065 (aux_sym_8722 (some ⟨b, Finset.mem_sdiff.2 ⟨hb, h⟩⟩))
    refine aux_sym_3795 _ ?_
    obtain ⟨i, -⟩ := i
    have m := hm i
    by_cases hi : i ∈ aux_sym_1951
    · rw [a1 i hi] at m
      have w := sub_mem (gg i 1 1) (gg i 0 0)
      have v := add_mem (gg i 1 0) (gg i 1 0)
      have := aux_sym_9569 (c * t i * (g i 1 0 + g i 1 0) + (g i 1 1 - g i 0 0)) (by
        convert add_mem (mul_mem w w) (mul_mem v (add_mem (gg i 0 1) (gg i 0 1))) using 1
        linear_combination (-4 * g i 1 0) * m)
      exact mem_of_intermediate_field_lem_15 (sub_mem this w) v (fun h0 => hc i hi (by linear_combination (1 / 2) * h0)) (by ring)
    · have z := hT _ (a2 i hi)
      refine mem_of_intermediate_field_lem_15 (add_mem (mul_mem (gg i 0 0) z) (gg i 0 1)) (add_mem (mul_mem (gg i 1 0) z) (gg i 1 1))
        (fun h0 => hd i ?_) (by linear_combination -m)
      linear_combination (g i 0 0 - g i 1 0 * (c * t i)) * h0 - g i 1 0 * m
  rw [Fintype.card_option, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at h3
  rw [Fintype.card_coe] at h1
  have h4 := Finset.card_le_card hsub
  refine ⟨k, J, T1, I, h_step_50032, ⟨AuxNs3786.R.aux_lem_15669 ((Set.countable_coe_iff.1 aux_sym_4293).union (J.finite_toSet.image x).countable),
    hq.trans h_step_50032, hmem, aux_sym_7635, Finset.card_pos.1 (aux_sym_4725 ▸ aux_lt_lem_182 _ (i := ⟨aux_sym_3389, aux_sym_989⟩)
      (mt (hmem aux_sym_3389).2 (Finset.mem_compl.1 (t1 aux_sym_989)))), aux_sym_5959, fun i => ?_, fun i hi => aux_sym_9222 i (Finset.mem_compl.2 hi)⟩, by omega⟩
  by_cases hi : i ∈ J
  · exact ((hmem i).1 hi).tower_top _
  obtain ⟨b, hb, N, hN⟩ := aux_sym_9222 i (Finset.mem_compl.2 hi)
  exact intermediate_field_iff_lem_2.1 (aux_le_lem_4483 (Set.singleton_subset_iff.2 (aux_sym_6145 b hb)) (intermediate_field_iff_lem_2.2 (aux_sym_2662.Z.IntermediateFieldDerivationNs15.intermediate_field_complex_lem k (hq.trans h_step_50032) _ _
    (aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_31619 N _ _ (aux_sym_1422.J.aux_lem_25185 _ _ _ hN)))))

end AuxNs3786.G
