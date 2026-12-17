module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly83
public import Proofs.NumberField.NumberFieldPolyMatrixLe12

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs3895.aux_sym_309

open NumberField Height Real Module Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs4620 AuxNs3019.AuxNs6255

namespace AuxNs2073

def auxDef_7241 {k : Type} [Field k] (A : k[X][X]) (B : k[X]) (z : ℚ × ℚ) : k :=
  A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_2148 (q : ℚ) : logHeight₁ (q : F) ≤ 2 * finrank ℚ F * logHeight₁ q := by
  have hR : (1 : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by exact_mod_cast le_max_of_le_right q.den_pos
  have hnum : logHeight₁ (q.num : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine aux_sym_5167.AuxNs2404.AuxNs5616.aux_le_lem_1833 q.num hR ?_
    have h1 : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast le_max_left _ _
  have hden : logHeight₁ (q.den : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine (aux_sym_5167.AuxNs2404.AuxNs5616.log_le_lem_500 (F := F) q.den).trans ?_
    gcongr
    exact_mod_cast le_max_right _ _
  rw [Rat.cast_def, div_eq_mul_inv, Rat.logHeight₁_eq_log_max]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  linarith

theorem of_poly_lem_47 {d n : ℕ} {J J' : ℝ} {A : F[X][X]} {B : F[X]}
    (h : AuxNs6069 (fun c : F => logHeight₁ c ≤ J) d n A B) (aux_sym_5952 : J ≤ J') :
    AuxNs6069 (fun c : F => logHeight₁ c ≤ J') d n A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j => (h.2.2.2.2.1 i j).trans aux_sym_5952, fun j => (h.2.2.2.2.2 j).trans aux_sym_5952⟩

variable {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)}

open scoped Classical in
theorem aux_lem_82 {k : Type} [Field k] [CharZero k] (common : AuxNs6631) (hP : P.Monic)
    (hirr : Irreducible P) (aux_sym_8921 : auxDef_682 P n) (hT : auxDef_10876 P J T) {H : k[X][X]} (hH : H ≠ 0)
    (hlt : H.natDegree < P.natDegree) (hc : ∀ i, (H.coeff i).natDegree ≤ n) :
    (T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0).card ≤ 16 * n ^ 3 := by
  have h := common k n P H hP hirr aux_sym_8921 hH hlt hc
  have hsub : ((T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0 : Finset _) : Set (ℚ × ℚ)) ⊆
      {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0} := by
    intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hT z hz.1).2.2, hz.2⟩
  have := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

theorem card_le_of_poly_lem_2 (common : AuxNs6631) (hP : P.Monic) (hirr : Irreducible P) (aux_sym_8921 : auxDef_682 P n)
    (hT : auxDef_10876 P J T) (hpos : 0 < P.natDegree) (c : ℚ) :
    (T.filter fun z => z.1 = c).card ≤ 16 * n ^ 3 := by
  have hn : 1 ≤ n := hpos.trans_le aux_sym_8921.1
  refine le_trans (Finset.card_le_card ?_) (aux_lem_82 (k := ℚ) common hP hirr aux_sym_8921 hT
    (H := C (X - C c)) (C_ne_zero.mpr (X_sub_C_ne_zero _)) (by rw [natDegree_C]; exact hpos) ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalEval_C]
    simp [hz.2]
  · intro i
    rw [coeff_C]
    split_ifs
    · rw [natDegree_X_sub_C]; exact hn
    · simp

open scoped Classical in
theorem card_le_of_poly_finset_lem (common : AuxNs6631) (hP : P.Monic) (hirr : Irreducible P) (aux_sym_8921 : auxDef_682 P n)
    (hT : auxDef_10876 P J T) {S : F → Prop} {A : F[X][X]} {B : F[X]} (hAB : AuxNs6069 S P.natDegree n A B)
    (hnc : ∀ c, A ≠ C (C c * B)) {s : Finset (ℚ × ℚ)} (hs : s ⊆ T)
    (hB : ∀ z ∈ s, B.eval (z.1 : F) ≠ 0) (c : F) :
    (s.filter fun z => auxDef_7241 A B z = c).card ≤ 16 * n ^ 3 := by
  obtain ⟨aux_sym_1012, h_step_30459, -, h_step_14542, -, -⟩ := hAB
  refine le_trans (Finset.card_le_card ?_) (aux_lem_82 common hP hirr aux_sym_8921 hT
    (H := A - C (C c * B)) (sub_ne_zero.mpr (hnc c)) ?_ ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hs hz.1, ?_⟩
    have h := hz.2
    rw [auxDef_7241, div_eq_iff (hB z hz.1)] at h
    rw [evalEval_sub, evalEval_C, h]
    simp
  · refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C]
    exact max_lt aux_sym_1012 (by omega)
  · intro i
    rw [coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (h_step_30459 i) ?_)
    split_ifs
    · exact (natDegree_C_mul_le c B).trans h_step_14542
    · simp

end AuxNs2073

open AuxNs2073 in
theorem aux_sym_910 (common : AuxNs6631) (meet : numberFieldFinrankLogDef_120) (G G' : ℕ → ℕ) (hG : Lift G G')
    (line : numberFieldExpFinsetDef G) : AuxNs2073 G' := by
  classical
  intro n J P T F _ _ aux_sym_5952 hP hirr aux_sym_8921 hT hF hD
  obtain ⟨A, A', B, e, E, hA, -, hnc, he, aux_sym_10470, hE, h_step_42701⟩ := hD
  have hpos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hA.1
  have hfin : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF.1
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_step_11388 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_1112 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    simpa using mul_le_mul hfin h_step_11388 (log_nonneg (by norm_num)) hn
  have hq : ∀ q : ℚ, logHeight₁ q ≤ J → logHeight₁ (q : F) ≤ n * (2 * J) := fun q hq' => by
    have h := aux_le_lem_2148 (F := F) q
    nlinarith [mul_le_mul hfin hq' (zero_le_logHeight₁ q) hn]
  have aux_sym_6653 : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  have h_step_10295 : ∀ x a, logHeight₁ (x - e a) ≤ n + logHeight₁ x + J := fun x a => by
    have := logHeight₁_sub_le x (e a)
    rw [totalWeight_eq_finrank] at this
    linarith [aux_sym_10470 a]
  have h_step_9185 : ∀ x y : F, logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := fun x y => by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 20 * ((n : ℝ) + 1) ^ 4 * J := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = 20 * (n + 1) ^ 5 := ⟨_, rfl⟩
  have aux_sym_4153 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have h_step_15334 : (n : ℝ) + J ≤ ((n : ℝ) + 1) ^ 4 * J := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have h_step_16957 : J ≤ ((n : ℝ) + 1) ^ 4 * J := le_mul_of_one_le_left h_step_35628 aux_sym_4153
  have hφ : ∀ z ∈ T, logHeight₁ ((auxDef_7241 A B z - e 0) / (e 1 - e 0)) ≤ J' := by
    intro z hz
    have hu : logHeight₁ (auxDef_7241 A B z) ≤ 8 * ((n : ℝ) + 1) ^ 4 * (2 * J) :=
      NumberFieldPolyNs8.eval_le_of_poly_finrank_lem_2 (of_poly_lem_47 hA (J' := 2 * J) (by linarith)) aux_sym_8921.1 hfin
        (by linarith) (hq _ (hT z hz).1) (hq _ (hT z hz).2.1)
    have h1 := h_step_10295 (auxDef_7241 A B z) 0
    have h2 := h_step_10295 (e 1) 0
    have h3 := h_step_9185 (auxDef_7241 A B z - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [aux_sym_10470 1]
  have aux_sym_6910 : logHeight₁ ((e 2 - e 0) / (e 1 - e 0)) ≤ J' := by
    have h1 := h_step_10295 (e 2) 0
    have h2 := h_step_10295 (e 1) 0
    have h3 := h_step_9185 (e 2 - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [aux_sym_10470 1, aux_sym_10470 2]
  obtain ⟨T₁, hT₁⟩ : ∃ s, s = T.filter fun z => z.1 ∉ E := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ s, s = T₁.filter fun z => ∏ a, (auxDef_7241 A B z - e a) ≠ 0 := ⟨_, rfl⟩
  have hm₁ : ∀ z, z ∈ T₁ ↔ z ∈ T ∧ z.1 ∉ E := fun z => by rw [hT₁, Finset.mem_filter]
  have hm₂ : ∀ z, z ∈ T₂ ↔ z ∈ T₁ ∧ ∏ a, (auxDef_7241 A B z - e a) ≠ 0 := fun z => by rw [hT₂, Finset.mem_filter]
  have hsq : ∀ z ∈ T₁, auxDef_7241 A' B z ^ 2 = ∏ a, (auxDef_7241 A B z - e a) := fun z hz =>
    (h_step_42701 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).2
  have hB₁ : ∀ z ∈ T₁, B.eval (z.1 : F) ≠ 0 := fun z hz => (h_step_42701 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).1
  have aux_sym_5102 : ∀ z ∈ T₂, prodDef_77 ![1, (e 2 - e 0) / (e 1 - e 0)] ((auxDef_7241 A B z - e 0) / (e 1 - e 0)) =
      auxDef_7241 A' B z ^ 2 / (e 1 - e 0) ^ 3 := fun z hz => by
    rw [NumberFieldPolyNs8.prod_lem_100 e aux_sym_6653, hsq z ((hm₂ z).1 hz).1]
  have aux_sym_6589 : ∀ z ∈ T₂, auxDef_7241 A' B z ≠ 0 := fun z hz h0 => by
    apply ((hm₂ z).1 hz).2
    rw [← hsq z ((hm₂ z).1 hz).1, h0]
    simp
  have hrn : ∀ z ∈ T₂, prodDef_77 ![1, (e 2 - e 0) / (e 1 - e 0)] ((auxDef_7241 A B z - e 0) / (e 1 - e 0)) ≠ 0 :=
    fun z hz => by rw [aux_sym_5102 z hz]; exact div_ne_zero (pow_ne_zero _ (aux_sym_6589 z hz)) (pow_ne_zero _ aux_sym_6653)
  have hnn' : n + 1 ≤ n' := by
    have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_18364 : ((T₂.image fun z => (auxDef_7241 A B z - e 0) / (e 1 - e 0)).card : ℝ) ≤ G n' * exp (J' / (n' + 1)) := by
    refine line 1 n' J' F ![1, (e 2 - e 0) / (e 1 - e 0)] (fun _ => 0) _ (by omega) ⟨hF.1.trans (by omega), ?_⟩
      ?_ (NumberFieldPolyNs8.aux_lem_22333 e he) ?_ ?_ ?_
    · rw [hJ']; linarith [hF.2]
    · rw [hJ']; nlinarith
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logHeight₁_one]
        rw [hJ']; positivity
      · simpa using aux_sym_6910
    · intro _
      rw [logHeight₁_zero, hJ']
      positivity
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hrn z hz, hφ z ((hm₁ z).1 ((hm₂ z).1 hz).1).1, fun x₀ hx₀ => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx₀
      have hm := meet F 2 1 _ _ _ (auxDef_7241 A' B z / auxDef_7241 A' B w) (NumberFieldPolyNs8.aux_lem_22333 e he) (hrn z hz)
        (hrn w hw) (by rw [aux_sym_5102 z hz, aux_sym_5102 w hw]; field_simp [aux_sym_6589 w hw, aux_sym_6653])
      norm_num [Nat.choose] at hm
      refine (aux_sym_5167.AuxNs4620.AuxNs4835.aux_le_lem_7855
        ((aux_sym_5167.AuxNs4620.AuxNs4835.aux_lem_21093 aux_sym_5167.AuxNs1866.aux_lem_15350 _ (hrn z hz)).subset
          Set.sdiff_subset) (Set.sdiff_subset_sdiff_right Set.subset_union_left)).trans ?_
      have : (n : ℝ) ≤ n' := by exact_mod_cast (Nat.le_succ n).trans hnn'
      linarith
  have aux_sym_4200 : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    rw [exp_le_exp, hJ', hn', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hc1 : (T.filter fun z => z.1 ∈ E).card ≤ 16 * n ^ 3 * n := by
    refine (Finset.card_le_mul_card_image (f := fun z : ℚ × ℚ => z.1) _ (16 * n ^ 3)
      fun c _ => ?_).trans ?_
    · refine le_trans (Finset.card_le_card ?_) (card_le_of_poly_lem_2 common hP hirr aux_sym_8921 hT hpos c)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    · gcongr
      refine (Finset.card_le_card ?_).trans hE
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hz).2
  have aux_sym_514 : (T₁.filter fun z => ¬∏ a, (auxDef_7241 A B z - e a) ≠ 0).card ≤ 16 * n ^ 3 * 3 := by
    refine (Finset.card_le_mul_card_image (f := fun z => auxDef_7241 A B z) _ (16 * n ^ 3) fun c _ => ?_).trans ?_
    · refine card_le_of_poly_finset_lem common hP hirr aux_sym_8921 hT hA hnc ?_ ?_ c
      · intro z hz
        exact ((hm₁ z).1 (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact hB₁ z (Finset.mem_filter.mp hz).1
    · gcongr
      refine (Finset.card_le_card (t := Finset.univ.image e) ?_).trans (Finset.card_image_le.trans (by simp))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp (not_not.mp h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (sub_eq_zero.mp ha).symm⟩
  have hc3 : T₂.card ≤ 16 * n ^ 3 * (T₂.image fun z => (auxDef_7241 A B z - e 0) / (e 1 - e 0)).card := by
    refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine le_trans (Finset.card_le_card ?_) (card_le_of_poly_finset_lem common hP hirr aux_sym_8921 hT hA hnc
      (s := T₁) (fun z hz => ((hm₁ z).1 hz).1) hB₁ (auxDef_7241 A B w))
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨((hm₂ z).1 hz.1).1, ?_⟩
    have h := hz.2
    rwa [div_left_inj' aux_sym_6653, sub_left_inj] at h
  have hs1 : (T.filter fun z => z.1 ∈ E).card + T₁.card = T.card := by
    rw [hT₁]; exact Finset.card_filter_add_card_filter_not _
  have aux_sym_4074 : (T₁.filter fun z => ¬∏ a, (auxDef_7241 A B z - e a) ≠ 0).card + T₂.card = T₁.card := by
    rw [hT₂, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hN : (T.card : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
      16 * n ^ 3 * (T₂.image fun z => (auxDef_7241 A B z - e 0) / (e 1 - e 0)).card := by
    have : T.card ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
        16 * n ^ 3 * (T₂.image fun z => (auxDef_7241 A B z - e 0) / (e 1 - e 0)).card := by linarith
    exact_mod_cast this
  have h_step_49339 : ((16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) : ℕ) : ℝ) ≤ G' n := by
    exact_mod_cast NumberFieldPolyNs8.aux_lem_23 hG n
  push_cast at h_step_49339
  rw [hn'] at h_step_18364
  have aux_sym_4735 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hX := h_step_18364.trans (mul_le_mul_of_nonneg_left (hn' ▸ aux_sym_4200) (Nat.cast_nonneg _))
  have hc : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right h_step_49339 (exp_pos (J / (n + 1))).le,
    mul_le_mul_of_nonneg_left aux_sym_4735 (by positivity : (0 : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3)]

end AuxNs3019.AuxNs3895.aux_sym_309
