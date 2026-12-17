import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly158
import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.NumberField.NumberFieldMatrixSubmodule12
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe9
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem aux_lem_21313 (E : Ext) (h0 : auxDef_6) (wt : aux_sym_10314) (aux_sym_10288 : aux_sym_7288.complexDef_564) (aux_sym_629 : auxDef_5463) {M j R₀ : ℕ} (l : aux_sym_7288.Lw g M) (hR : aux_sym_3620.aux_sym_6058 R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : aux_sym_7288.numberFieldComplexDef_5 j R₀ g r M fun _ T' O => complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O) :
    aux_sym_7288.numberFieldComplexDef_5 (j + 2) (aux_sym_3620.E 1 R₀) g r M fun _ T' O => complexDef_463 M T' O := by
  obtain ⟨cc, aux_sym_3217, rc⟩ := rc
  obtain ⟨_, _, aux_sym_1573, -⟩ := l.2.1 g (.inl rfl)
  have aux_sym_9404 := E.b.2.2.2.2.1 g r M _ _ aux_sym_1573
  have M0 := aux_sym_1573.aux_sym_5190.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have aux_sym_6514 := (((AuxNs6062.const 3).mul ((AuxNs6062.const q).pow 2)).mul AuxNs6062.aux_decl_6).add AuxNs6062.aux_sym_105
  have h_step_48014 := (((AuxNs6062.const (Fintype.card (aux_sym_6554 r → aux_sym_6119 g M))).mul (((AuxNs6062.aux_sym_105.mul aux_sym_6514).add AuxNs6062.aux_sym_62).pow (Fintype.card (aux_sym_9930 r)))).mul
    (aux_sym_6514.mul ((aux_sym_6514.mul aux_sym_6514).mul (AuxNs6062.aux_sym_62.add ((AuxNs6062.const q).mul (AuxNs6062.aux_sym_105.mul aux_sym_6514)))))).add AuxNs6062.aux_sym_62
  obtain ⟨aux_sym_6010, h_step_29746, h_step_21939⟩ := h_step_48014.aux_sym_249 (c' := aux_sym_3620.aux_sym_8248 40 R₀) ((by rw [← eq]; repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54) : aux_sym_3620.Le 40 (aux_sym_3620.E 0 R₀) _) hR)
  replace h_step_48014 : AuxNs6062 aux_sym_6010 _ := h_step_21939
  replace h_step_29746 : ∀ i, aux_sym_3620.Le (i + 40) (aux_sym_3620.E 0 R₀) aux_sym_6010 := fun i _ => h_step_29746.trans (aux_sym_3620.aux_le_lem_2757 (Nat.le_add_left _ _) _)
  have aux_sym_5994 := (((AuxNs6062.const 3).mul AuxNs6062.aux_decl_6).mul h_step_48014).pow cc
  obtain ⟨c, aux_sym_10091, hc⟩ := ((((aux_sym_5994.add (h_step_48014.mul aux_sym_5994)).add (AuxNs6062.const M)).add ((AuxNs6062.const 3).mul aux_sym_6514)).add
    (((AuxNs6062.const 3).mul AuxNs6062.aux_decl_6).mul h_step_48014)).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 0) hR (by rw [← eq]; repeat' first | exact h_step_29746 _ | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  clear h_step_29746 h_step_21939 eq
  refine ⟨c, aux_sym_10091, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, aux_sym_6544⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc aux_sym_6544
  have aux_sym_849 : 0 ≤ F := (Nat.cast_nonneg n).trans aux_sym_6544
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℝ, Fintype.card (aux_sym_6554 r → aux_sym_6119 g M) * (2 * F + 1) ^ Fintype.card (aux_sym_9930 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [aux_sym_5944] at hc
  have aux_sym_10725 : 1 ≤ Z := aux_sym_5944 ▸ le_add_of_nonneg_left (by positivity)
  have aux_sym_8971 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, aux_sym_5718, rc⟩ := rc _ aux_sym_8971
  have aux_sym_5737 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc aux_sym_5737
  have aux_sym_926 : 0 ≤ Z * W := by positivity
  have h_step_27406 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (aux_sym_3620.aux_sym_5718 (hR.E 1) (aux_sym_3620.aux_le_lem_6896 1 R₀) aux_sym_10091 (by linarith) (by linarith)
    (by push_cast; linarith) aux_sym_5718), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have aux_sym_3129 := aux_sym_6339 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧
      (complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : aux_sym_9930 r → ℤ) O, (∀ m, |a m| ≤ n) → AuxNs5964 M T' k c a O → Q O → aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a}) ≤ aux_sym_2974 𝔲 T' →
        ∀ T₁ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) T, ∀ T₁' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g (Submodule.span ℚ {aux_sym_2730 a})) T',
        ∀ (K : AuxStruct297) [NumberField K] z z', aux_sym_7939 M T₁ K z → aux_sym_7939 M T₁' K z' → aux_sym_7418 K (fun O => complexDef_221 (aux_sym_638 (co M T₁))
          (aux_sym_638 (co M T₁')) O ∧ complexDef_463 M T₁' O ∧ ¬ AuxNs104 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ complexDef_463 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q aux_sym_3055 H
    refine aux_lem_28305 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := of_ring_hom_complex_lem_42 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have aux_sym_2416 := card_of_prime_complex_lem (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => aux_lem_11278 ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (aux_sym_6363 h0 k (y' i) ▸ aux_sym_10306 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have aux_sym_9490 := card_of_prime_complex_lem (Q := fun O => ∃ c, ∃ a : aux_sym_9930 r → ℤ, (∀ m, |a m| ≤ n) ∧ complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ AuxNs5964 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : aux_sym_9930 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => complexDef_221 (aux_sym_638 (co M T)) (aux_sym_638 (co M T')) O ∧ AuxNs5964 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => aux_lem_28305 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine aux_lem_11278 (of_number_field_submodule_lem E h0 wt (by linarith) aux_sym_5737 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -, π, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := b
        obtain ⟨_, s, rfl⟩ := (aux_iff_lem_1976 E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (aux_sym_2832.aux_decl_364 T').smul_mem (t * 2) (aux_sym_10288 g M l r T' k y' O π p.1 _ p.2 hT' aux_sym_8407 aux_sym_6691 aux_sym_9087 aux_sym_7089
          (((aux_lem_15622 p.2).map _).smul _) aux_sym_5404 fun o => ⟨aux_eq_lem_10860 p.2 o, aux_sym_4226 o⟩)
        rw [aux_sym_7385 _ _ _ _ _ E.aux_sym_2765.1, smul_smul] at this
        exact le_sup_left (b := aux_decl_215 g 𝔲) (by simpa [aux_sym_2730] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine aux_lem_11278 (of_complex_lem_116 wt M0 (aux_lem_12440 wt aux_sym_3055 (aux_lem_12440 wt (aux_lem_11278 aux_sym_2416 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (aux_sym_6339 y') (Nat.cast_nonneg n)))) aux_sym_9490 fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (aux_le_lem_7454 aux_sym_3129 (by linarith) aux_sym_10725 q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, aux_sym_10007, hQ⟩, h_step_51333⟩
      refine or_iff_not_imp_left.2 fun aux_sym_4826 => or_iff_not_imp_left.2 fun aux_sym_10014 => ?_
      obtain ⟨π, h_step_31248, h_step_47251, aux_sym_9748⟩ := complex_ne_zero_of_number_field_lem_2 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => h_step_47251 (Subtype.ext x)
      have aux_sym_10091 : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (aux_sym_9404.off T' hT'.1).2 o
          have : Nonempty (aux_sym_6119 g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using aux_sym_10091
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => aux_sym_9748 (y' (aux_sym_10120 s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => aux_sym_10014 ⟨_, ne none (some m), π, h_step_31248, ?_⟩,
        le_of_not_gt fun x => aux_sym_10014 ⟨_, ne (some m) none, π, h_step_31248, ?_⟩⟩, mv, ⟨h_step_51333, aux_sym_10007, hs, fun z => aux_sym_4826 ⟨mv, ⟨aux_sym_10007,
          of_complex_lem_667 hs v0 ha' (zero_mem _) fun m => by simp [aux_sym_7848, z]⟩, hQ⟩, π, h_step_31248, h_step_47251, ha'⟩, hQ⟩
      · rw [hT'.2.2, aux_sym_638, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_31248.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_31248.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← aux_sym_5944]
      push_cast
      calc _ ≤ Fintype.card (aux_sym_6554 r → aux_sym_6119 g M) * (2 * F + 1) ^ Fintype.card (aux_sym_9930 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => aux_lem_11278 (key (fun _ => True) (aux_lem_11278 (r1.resolve_right fun x => nb
      (aux_lem_21254 x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun aux_sym_7974 => key _ (r2.resolve_right fun x => aux_sym_7974
      (aux_lem_33427 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (aux_lem_15937 hu (submodule_lem_15 a)) p p').1.resolve_right fun x => nb (aux_lem_21254
      (aux_lem_27902 E aux_sym_629 hu (submodule_lem_15 a) (submodule_lem_14 ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : aux_sym_2730 a ∈ 𝔲 := by_contra fun aux_sym_2375 => aux_sym_7974 ⟨_, (((E.aux_sym_2765.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (submodule_lem_15 a)).2.1,
    fun X x => ⟨x.1, aux_lem_27600 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := aux_sym_9066 E hT'.1 (S := aux_sym_3549 ℂ (aux_sym_2730 a)) (((aux_lem_15622 a).map _).map _)
      obtain ⟨S, s, e'⟩ := (complex_iff_lem_92 E).1 (sub ⟨x, (complex_iff_lem_92 E).2 ⟨_, aux_sym_8489 (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, aux_lem_4175 _ _ _ _ _ _ _ _ E.aux_sym_2765.1] at e'
      exact aux_sym_2375 (mem_of_matrix_submodule_lem_8 (e'.2.2.2 ▸ s)),
    aux_lem_27832 ((aux_lem_7208 E (submodule_lem_15 a)).2 _ (of_matrix_lem_315 (submodule_lem_14 ha) (Nat.le_add_right _ _)))⟩
  have aux_sym_1247 := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, aux_sym_5404, -, π, -, aux_sym_7089, aux_sym_4226⟩ := b
  have no := hQ.resolve_right (of_complex_lem_667 aux_sym_5404 ((map_ne_zero _).2 fun x => aux_sym_7089 (Subtype.ext x)) aux_sym_4226 (𝔲.smul_mem _ hk) (aux_eq_lem_10860 a))
  exact aux_lem_11278 ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => aux_sym_7974 (aux_lem_7414 E hu aux_sym_1247 (submodule_lem_14 ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (mem_of_subgroup_lem_22 E (fun γ h => ((aux_sym_9404.mem γ).1 h).1) hT'.1
      ⟨w.1, aux_lem_27600 (aux_lem_2618 E aux_sym_1247) w.2⟩ ⟨w'.1, aux_lem_27600 (aux_lem_2618 E aux_sym_1247) w'.2⟩ o)⟩) le_rfl
end aux_sym_2832.aux_sym_6662
end
section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem aux_lem_24045 {j j' b b' M : ℕ} {P} (h : aux_sym_7288.numberFieldComplexDef_5 j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : aux_sym_7288.numberFieldComplexDef_5 j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((aux_sym_3620.aux_le_lem_7464 j (Nat.add_le_add_right hb _)).trans (aux_sym_3620.aux_le_lem_9176 hj _)), y.2⟩⟩
theorem number_field_le_of_finrank_ring_hom_lem (h0 : auxDef_6) (wt : aux_sym_10314) (gc : aux_sym_5553) {M c2 j R₀ : ℕ} (M0 : 0 < M) (h_step_21241 : 8 ∣ M) (hR : aux_sym_3620.aux_sym_6058 R₀) (hM : M ≤ R₀)
    (aux_sym_6691 : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (aux_sym_3063 a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, aux_sym_7288.numberFieldComplexDef_5 j R₀ a r M (fun _ _ _ => True) ∧ ringHomComplexDef_52 a M)
    (d2 : ∀ (X : ℝ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, 2 ≤ X →
      aux_sym_7939 M T k y → auxDef_13032 X T → ∃ g₀ < g, ∃ (T₀ : aux_sym_3628 (g₀ + r)) (aux_sym_2540 : Sub r) (k₀ : AuxStruct297) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ aux_sym_7939 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      aux_sym_9860 aux_sym_2540 ∧ ∀ (σ : ℂ ≃+* ℂ) T' h_step_15948 𝔲 (Y : ℝ), aux_sym_9860 𝔲 → σ (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M → F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T' →
      F.AuxNs39 (aux_sym_10858 g₀ r) (aux_sym_2832.co M) σ T₀ h_step_15948 → auxDef_11161 (𝔲 ⊔ aux_sym_2540) Y h_step_15948 T₀ → auxDef_11161 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ aux_sym_3620.aux_sym_8248 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y y', aux_sym_9860 𝔲 → aux_sym_7939 M T k y →
      aux_sym_7939 M T' k y' → auxDef_13032 A T' →
      aux_sym_7418 k (complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T'))) (ht y / A + A ^ c) ∨ auxDef_11161 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, aux_sym_8407, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, aux_sym_9084, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (aux_sym_3063 a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := AuxNs6062.aux_decl_6.pow c2
  have aux_sym_5994 := (((((AuxNs6062.const q).add AuxNs6062.aux_sym_62).pow 2).mul (pE.pow 4)).mul AuxNs6062.aux_decl_6).pow c1
  obtain ⟨c, aux_sym_10091, hc⟩ := (((AuxNs6062.aux_sym_62.add ((pE.pow 3).mul aux_sym_5994)).add (AuxNs6062.const M)).add ((AuxNs6062.aux_decl_6.add aux_sym_5994).pow c2)).aux_sym_249 (aux_sym_3620.aux_le_lem_2886 hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨c, aux_sym_10091, fun A A2 𝔲 T T' k _ y y' hu hT hT' aux_sym_8177 => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear aux_sym_10091 hR
  have hc := (hc A A2).2
  beta_reduce at hc
  have aux_sym_10280 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have aux_sym_8971 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ aux_sym_10280)))
  have hn := fun h₁ n => aux_le_lem_6443 (h₁ := h₁) (n := n) aux_sym_10280 q0 (aux_sym_6339 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans aux_sym_8971) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc aux_sym_8971 hn
  have aux_sym_5737 : 0 ≤ A' ^ c1 := by positivity
  have aux_sym_4170 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have aux_sym_10278 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have aux_sym_3129 := div_nonneg (aux_sym_6339 y) (zero_le_two.trans A2)
  refine aux_lem_11278 (of_complex_lem_116 wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (aux_lem_28305 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({aux_sym_7288.aux_sym_9820 M} ∪ Set.range (aux_sym_638 (aux_sym_2832.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := aux_lem_24813 le
  have := aux_sym_1319 (IntermediateField.adjoin ℚ ({aux_sym_7288.aux_sym_9820 M} ∪ Set.range (aux_sym_638 (aux_sym_2832.co M T'))))
  obtain ⟨a, aux_sym_4870, T₀, aux_sym_2540, k₀, _, y₀, h_step_44909, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({aux_sym_7288.aux_sym_9820 M} ∪ Set.range (aux_sym_638 (aux_sym_2832.co M T'))))
    (fun i => ⟨aux_sym_638 (aux_sym_2832.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ aux_sym_8177
  obtain ⟨S, hS, aux_sym_6263⟩ := aux_sym_4293 h_step_44909 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (of_ring_hom_complex_lem_42 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans aux_sym_10280))
  have aux_sym_425 : ∀ {O σ}, AuxNs3849 O σ → O.valuation (M : ℂ) = 1 → (aux_sym_638 (aux_sym_2832.co M T') = fun i => σ (aux_sym_638 (aux_sym_2832.co M T) i)) →
      σ.symm (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M ∧ ∀ i, σ.symm (aux_sym_638 (aux_sym_2832.co M T') i) = aux_sym_638 (aux_sym_2832.co M T) i := fun i v e =>
    ⟨eq_of_ring_hom_complex_lem_2 (of_ring_hom_complex_lem_2 i) M0 h_step_21241 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine aux_lem_11278 (card_of_prime_complex_lem wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, AuxNs3849 O σ ∧
      (aux_sym_638 (aux_sym_2832.co M T') = fun i => σ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => aux_lem_28305 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := aux_sym_6339 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := aux_sym_425 i₂ v₂ e₂
    obtain ⟨h_step_15948, -, -, aux_sym_4629⟩ := gc a r M M0 (ih a aux_sym_4870).2 σ₂.symm (eq_of_ring_hom_complex_lem_34 M0 z₂) T₀ h₀.1
    have aux_sym_4538 : ∀ i, aux_sym_638 (aux_sym_2832.co M h_step_15948) i = σ₂.symm (y₀ i) := fun i => by rw [eq_of_complex_lem_200 aux_sym_4629.2.2, aux_eq_lem_16259, h₀.2.2]
    obtain ⟨K, aux_sym_4889, h_step_55577, aux_sym_7216, aux_sym_2718⟩ := aux_decl_182 k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨aux_sym_6263 σ fun a ha => hσ a (le ha), aux_sym_6263 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := aux_mem_lem_1247 σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := aux_sym_1319 K
    obtain ⟨B, -, hB⟩ := hc0 a aux_sym_4870 A' aux_sym_8971
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a aux_sym_4870)
    rcases (hB (𝔲 ⊔ aux_sym_2540) h_step_15948 T₀ K (fun i => ⟨_, aux_sym_2718 (.inr i)⟩) (fun i => ⟨_, aux_sym_2718 (.inl i)⟩) (aux_lem_15937 hu hu₁)
      ⟨aux_sym_4629.2.1, h_step_55577 hT.2.1, fun i => (aux_sym_4538 i).symm⟩ ⟨h₀.1, h_step_55577 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine aux_lem_11278 (((wt k).2.2.2 K _ _ (S.card * S.card) h_step_55577).2 (aux_sym_7216.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [aux_sym_4538, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact of_ring_hom_complex_lem_42 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a aux_sym_4870.le)
    · refine absurd (aux_lem_21254 (tr σ₂.symm T h_step_15948 𝔲 _ hu z₂ ⟨hT'.1, hT.1, of_complex_lem_926 ?_⟩ aux_sym_4629 (aux_lem_21254 n up)) ?_) nb
      · rw [aux_eq_lem_16259]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, aux_sym_6263 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := aux_eq_lem_5658 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(aux_sym_425 i v e).1.trans (aux_sym_425 i₁ v₁ e₁).1.symm, ((aux_sym_425 i v e).2 j).trans ((aux_sym_425 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]
theorem aux_le_lem_7649 (E : Ext) (h0 : auxDef_6) (wt : aux_sym_10314) (aux_sym_10288 : aux_sym_7288.complexDef_564) (aux_sym_629 : auxDef_5463) (rc : aux_sym_7288.auxDef_5105) (aux_sym_3555 : aux_sym_7288.numberFieldDef_92) (d1 : aux_sym_7288.auxDef_1689)
    (d2 : aux_sym_7288.numberFieldFinrankRingHomDef_15) {M R : ℕ} (hR : aux_sym_3620.aux_sym_6058 R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, aux_sym_7288.Lw a M ∧ aux_sym_7288.AuxNs2428 a r M R) → aux_sym_7288.numberFieldComplexDef_5 31 (aux_sym_3620.aux_sym_8248 (198 * (g + 1)) (aux_sym_3620.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have aux_sym_1573 : ∀ a ≤ g, AuxStruct77 a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (aux_sym_1573 g le_rfl).elim fun _ x => x.elim fun _ y => y.aux_sym_5190.1
  have aux_sym_3549 : ∀ a ≤ g, Fintype.card (aux_sym_3063 a r M) ^ 2 ≤ aux_sym_3620.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (aux_sym_3620.aux_sym_302 (k := 70) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  have u0 := aux_sym_3620.aux_le_lem_8309 (198 * g) (aux_sym_3620.E 71 R)
  have u1 := u0.trans (aux_sym_3620.aux_le_lem_8309 99 _)
  have aux_sym_8370 := aux_lem_21313 E h0 wt aux_sym_10288 aux_sym_629 l (hR.E 70) (aux_sym_3620.aux_sym_8093 _ hg) (aux_sym_3620.aux_sym_8093 _ hr) (aux_sym_3620.aux_sym_8093 _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_8370
  obtain ⟨c2, aux_sym_6691, d2⟩ := d2 g M aux_sym_1573 r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := number_field_le_of_finrank_ring_hom_lem h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).aux_sym_8248 _)
    ((aux_sym_3620.aux_sym_8093 _ hM).trans u0) ((aux_sym_3620.up aux_sym_6691).trans u0) (fun a ha => (aux_sym_3549 a ha).trans u0)
    (fun a ha => ⟨aux_lem_24045 (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (aux_sym_3620.aux_le_lem_2757 (by omega) _), (aux_sym_1573 a ha.le).elim fun _ x => x.elim fun _ y => y.aux_sym_7594⟩) d2
  obtain ⟨aux_sym_3044, aux_sym_1749, aux_sym_8370⟩ := aux_sym_8370
  obtain ⟨cd, aux_sym_2926, aux_sym_3555⟩ := aux_sym_3555 g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, aux_sym_8407, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, aux_sym_9084, hq⟩ : ∃ q ≤ aux_sym_3620.E 71 R, Fintype.card (aux_sym_3063 g r M) ^ 2 ≤ q := ⟨_, le_rfl, aux_sym_3549 g le_rfl⟩
  replace aux_sym_1749 := aux_sym_1749.trans u1
  replace aux_sym_2926 := (aux_sym_3620.up aux_sym_2926).trans u1
  replace aux_sym_8407 := (aux_sym_3620.up aux_sym_8407).trans u1
  replace aux_sym_9084 := aux_sym_9084.trans u1
  have p1 := ((AuxNs6062.const q).add AuxNs6062.aux_sym_62).mul AuxNs6062.aux_decl_6
  obtain ⟨c, aux_sym_10091, hc⟩ := ((((p1.pow aux_sym_3044).add (p1.pow cd)).add (((p1.pow cd).add AuxNs6062.aux_decl_6).pow cp)).add
    (p1.add (((p1.pow cd).add AuxNs6062.aux_sym_105).pow c1))).aux_sym_249 (aux_sym_3620.aux_le_lem_2886 (((hR.E 71).aux_sym_8248 (198 * g)).aux_sym_8248 99) (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  rw [aux_sym_3620.aux_eq_lem_8616, aux_sym_3620.aux_eq_lem_8616, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at aux_sym_10091
  clear aux_sym_1749 aux_sym_2926 aux_sym_8407 aux_sym_9084 bp aux_sym_6691 u1 u0 aux_sym_3549
  refine ⟨c, aux_sym_10091, fun A A2 => ?_⟩
  replace aux_sym_10091 := fun x y B => aux_sym_3620.aux_sym_5718 (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).aux_sym_8248 _) (aux_sym_3620.aux_le_lem_8309 _ _) aux_sym_10091
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have aux_sym_8971 : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have aux_sym_4170 : 0 ≤ (((q : ℝ) + 1) * A) ^ aux_sym_3044 := by positivity
  have aux_sym_10278 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have aux_sym_6529 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have aux_sym_7188 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace aux_sym_10091 := fun B => aux_sym_10091 (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le aux_sym_7188).trans (by linarith))
  obtain ⟨B, aux_sym_5718, aux_sym_8370⟩ := aux_sym_8370 _ aux_sym_8971
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, aux_sym_10091 B aux_sym_5718, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear aux_sym_10091 aux_sym_5718
  have aux_sym_3129 := aux_sym_6339 y
  rcases aux_sym_3555 _ aux_sym_8971 T' k y' hT' with w | aux_sym_8177
  · have key : ∀ Q : ValuationSubring ℂ → Prop, aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧
        complexDef_463 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ aux_sym_3044) →
        aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      aux_lem_28305 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => aux_lem_11278 (aux_lem_12440 wt h w fun O _ x =>
        (em (complexDef_463 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (of_ring_hom_complex_lem_42 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans aux_sym_8971)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := aux_sym_8370 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => aux_lem_11278 (key (fun _ => True) (aux_lem_11278 h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => aux_lem_21254 h (by linarith),
      r2.imp (key _) fun h => aux_lem_33427 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (aux_lem_1192 aux_sym_8177 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => aux_lem_11278 h (fun _ x => x.1) ?_) fun h => aux_lem_21254 h (by linarith),
      .inr (aux_lem_33427 (d1 _ 𝔲 hu T' hT'.1 aux_sym_8177) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left aux_sym_3129 (by linarith : 0 < A) (le_add_of_nonneg_left aux_sym_10278)
    linarith
end aux_sym_2832.aux_sym_6662
end
