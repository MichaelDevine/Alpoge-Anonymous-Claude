import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def aux_sym_176 (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem finset_lem_29 {o : aux_sym_1238 (Fin 2)} (ho : aux_sym_8865 o 0 1) {m k : ℕ} (hk : k ≤ m) :
    auxDef_11444 o m ((Finset.range (k + 1)).image (aux_sym_176 m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [aux_sym_176]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : aux_sym_176 m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [aux_sym_176]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [aux_sym_176]; omega

theorem aux_lem_11568 : auxDef_12095 := by
  intro h_step_22293 h_step_6888 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have aux_sym_7699 : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [aux_sym_7699] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using h_step_6888 L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, aux_sym_5336, aux_sym_5555⟩ := h_step_22293 (B X X) (B X Y) (B Y Y) (B (aux_sym_347 K t) X) (B (aux_sym_347 K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, aux_sym_9368, aux_sym_9616⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have aux_sym_647 : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have aux_sym_2971 : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (aux_sym_176 m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : aux_sym_176 m j 0 = m - j := by simp [aux_sym_176]
    have a1 : aux_sym_176 m j 1 = j := by simp [aux_sym_176]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (aux_sym_176 m) := fun a b h => by simpa [aux_sym_176] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (finset_lem_29 ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [aux_sym_2971 j hj, map_add, map_smul, map_smul, aux_sym_9368, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [aux_sym_5336 j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (aux_sym_5555.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have aux_sym_8407 : B X' X' = B X X := by rw [aux_sym_9368, hB.symm X', aux_sym_9368, ← mul_assoc, aux_sym_9616, one_mul]
    rw [aux_sym_2971 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, aux_sym_8407, hB.symm X' Y, aux_sym_9368 Y,
      hB.symm Y X]
    push_cast
    ring

theorem aux_lem_23725 : auxDef_12764 := by
  intro h_step_12883 h_step_49494 h_step_23581 h_step_5812 h_step_11312 h_step_49158 aux_sym_2643 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch aux_sym_446 X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := h_step_12883 2
  obtain ⟨e, he⟩ := h_step_23581 K W (fun A w => w ∉ A ∧ B (aux_sym_347 K t) (c ⊤ - c A) ≤
    aux_sym_332 A ⊤ * (B (aux_sym_347 K t) (c (A ⊔ K ∙ w) - c A) + B (aux_sym_347 K t) X / 2)) (fun A hA =>
      ((h_step_11312 L Ω K t x ht hx B hB W G D c ch aux_sym_446).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (h_step_49494 L Ω K t x ht hx W G _ (e i)).1 aux_sym_446.span (he i).1
  have hc : AuxNs423 L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := h_step_5812 L Ω K t x ht hx B hB W G D c ch aux_sym_446 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(aux_sym_446.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, aux_sym_446.bot.1, sub_zero, s1.right hB, aux_sym_332, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := aux_sym_2643 L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, aux_sym_5336, aux_sym_5555⟩ := h_step_49158 L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have aux_sym_3657 : aux_sym_9993 L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := aux_sym_9993.aux_sym_39 _ fun i _ => by
    simpa [aux_sym_446.bot.1] using (aux_sym_446.step _ _ _ (aux_sym_5336 i)).1
  have aux_sym_9236 : aux_sym_7037 L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert aux_lem_10632 (aux_lem_10632 aux_sym_3657.aux_lem_22955 aux_sym_5555) (aux_lem_22417 (q := m / 2) (by positivity) s1.symm.aux_lem_22955) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (aux_sym_5336 i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl aux_sym_9236
  · exact .inr (by simpa only [sub_neg_eq_add] using aux_sym_9236)

theorem aux_sym_7232 : auxDef_12201 := by
  intro ⟨_, hA⟩ hG h_step_17875 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch aux_sym_446
  have g := h_step_17875 L Ω K t x ht hx B hB W G D c ch aux_sym_446
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [aux_sym_446.span] at a
  generalize (fun p : aux_sym_3292 Ω x => aux_sym_156 p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A aux_sym_8036 ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨aux_sym_2348 ν ⊤ + (|r| + |B (aux_sym_347 K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (aux_sym_347 K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (aux_sym_347 K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := hD.aux_sym_8109 ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at aux_sym_1323 aux_sym_1492
  rw [A.ker_mkQ, top_inf_eq] at aux_sym_1492
  have := Submodule.Quotient.nontrivial_iff.mpr aux_sym_8036
  obtain ⟨v, -, v0, aux_sym_6589⟩ := hQ.small _ ⊤ ε aux_sym_1323 top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have aux_sym_6643 : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, aux_sym_4257⟩ := hD.aux_sym_8109 ν A.mkQ (A ⊔ K ∙ w) (of_submodule_nnreal_lem hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, eq_of_submodule_nnreal_lem_2 (ν' := fun b => aux_decl_310 (ν b) A.mkQ ⊤) fun b z hz => by
    unfold aux_decl_310
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ aux_sym_1323 trivial v0).2] at aux_sym_4257
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = aux_sym_332 A ⊤ := by
    rw [aux_sym_332, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have aux_sym_6612 : 0 < aux_sym_332 A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem aux_sym_6643).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => aux_sym_6643 (by simp [h]))] at this
  refine ⟨w, aux_sym_6643, ?_⟩
  rw [r1, aux_sym_1492, aux_sym_4257, sub_le_iff_le_add, div_le_iff₀ aux_sym_6612, ← g, ← g, ← g, r2] at aux_sym_6589
  rw [map_sub, map_sub]
  unfold aux_sym_332 at aux_sym_6589 ⊢
  push_cast at aux_sym_6589
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
