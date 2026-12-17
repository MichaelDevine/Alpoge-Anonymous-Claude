import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs1865

theorem aux_eq_lem_9197 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    auxDef_523 (c • u) = c ^ 8 * auxDef_523 u := by
  simp only [auxDef_523, aux_sym_3862, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_zero_lem_317 (j : Fin 3) : aux_sym_71 j 0 = 0 := by
  fin_cases j <;> decide

theorem aux_sym_4360 (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {a : Fin 4 → F | a 0 = 1 ∧ logHeight a ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => {x : F | logHeight₁ x ≤ B})
    (fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)).subset ?_
  rintro a ⟨h0, hB⟩
  refine Set.mem_univ_pi.2 fun i => ?_
  show logHeight₁ (a i) ≤ B
  have e : (![a i, 1] : Fin 2 → F) = a ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [h0]
  rw [logHeight₁_eq_logHeight, e]
  exact (logHeight_comp_le _ a).trans hB

theorem aux_eq_zero_lem_309 (F : Type) [Field F] [CharZero F] (hD : AuxNs279) (hC : (aux_sym_7777 F).Finite)
    (j : Fin 3) :
    {a : Fin 4 → F | a 0 = 1 ∧ auxDef_210 a ∧ auxDef_523 (a ∘ aux_sym_71 j) = 0}.Finite := by
  let φ : (Fin 4 → F) → Fin 4 → F := fun a => (-32 / a (aux_sym_71 j 3)) • (a ∘ aux_sym_71 j)
  refine Set.Finite.of_finite_image (f := φ) (((hD F).union (hC.image aux_sym_187)).subset ?_) ?_
  · rintro _ ⟨a, ⟨h0, hP, hO⟩, rfl⟩
    by_cases hm : φ a ∈ aux_sym_187 '' aux_sym_7777 F
    · exact Or.inr hm
    · refine Or.inl ⟨?_, ?_, ?_, hm⟩
      · show -32 / a (aux_sym_71 j 3) * a (aux_sym_71 j 3) = -32
        exact div_mul_cancel₀ _ (hP.2.1 _)
      · show ∑ i, -32 / a (aux_sym_71 j 3) * a (aux_sym_71 j i) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp (aux_sym_71 j) a, hP.1, mul_zero]
      · simp only [φ, aux_eq_lem_9197, hO, mul_zero]
  · intro a ha b hb hab
    have h0 := congrFun hab 0
    simp only [φ, Pi.smul_apply, Function.comp_apply, aux_eq_zero_lem_317, ha.1, hb.1, smul_eq_mul,
      mul_one] at h0
    have hc : (-32 / a (aux_sym_71 j 3)) ≠ 0 := div_ne_zero (by norm_num) (ha.2.1.2.1 _)
    funext i
    have hi := congrFun hab ((aux_sym_71 j).symm i)
    simp only [φ, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul] at hi
    rw [← h0] at hi
    exact mul_left_cancel₀ hc hi

theorem forward (hA : numberFieldFinrankLogDef_2) (hD : AuxNs279) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (h : {a : Fin 4 → F | a 0 = 1 ∧ auxDef_210 a ∧ aux_sym_142 S a}.Infinite) : (aux_sym_7777 F).Infinite := by
  intro hC
  apply h
  refine ((aux_sym_4360 F (ack 13 28 * aux_decl_297 (· ∈ S) +
      ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|))).union
    (Set.finite_iUnion fun j => aux_eq_zero_lem_309 F hD hC j)).subset ?_
  rintro a ⟨h0, hP, hF⟩
  rcases hA F S hS a hP hF with ⟨j, hj⟩ | hb
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, h0, hP, hj⟩)
  · exact Or.inl ⟨h0, hb⟩

theorem aux_eq_lem_14901 {F : Type} [Field F] (c : F) : {y : F | y ^ 2 = c}.Finite := by
  classical
  exact ((Polynomial.nthRoots 2 c).toFinset.finite_toSet).subset fun y hy => by
    simpa [Polynomial.mem_nthRoots] using hy

theorem aux_mem_lem_214 {F : Type} [Field F] (X : Set F) (hX : X.Finite) :
    {P : F × F | P ∈ aux_sym_7777 F ∧ P.1 ∈ X}.Finite := by
  refine (hX.biUnion fun x _ =>
    (Set.finite_singleton x).prod (aux_eq_lem_14901 (x ^ 3 + x + 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hx⟩
  exact Set.mem_biUnion hx (Set.mk_mem_prod rfl hP)

theorem aux_eq_lem_12699 {F : Type} [Field F] (d : F) : {x : F | (x + 1) ^ 4 = d}.Finite := by
  classical
  refine (((Polynomial.nthRoots 4 d).toFinset.finite_toSet).image fun z => z - 1).subset ?_
  intro x hx
  refine ⟨x + 1, ?_, by ring⟩
  simpa [Polynomial.mem_nthRoots] using hx

def aux_sym_8494 {F : Type} [Field F] (x : F) : F :=
  (x - 1) * (x + 1) * ((x + 1) ^ 4 + 16) * ((x - 1) ^ 8 - 64 * (x + 1) ^ 4)

theorem aux_lem_30179 {F : Type} [Field F] [CharZero F] : {x : F | aux_sym_8494 x = 0}.Finite := by
  let q : Polynomial F := (Polynomial.X - 1) * (Polynomial.X + 1) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 8 - 64 * (Polynomial.X + 1) ^ 4)
  have aux_sym_398 : ∀ x, q.eval x = aux_sym_8494 x := by intro x; simp [q, aux_sym_8494]
  refine (aux_sym_5167.aux_sym_6426.Field.aux_sym_9806.eval_eq_zero_of_poly_lem_6 q ?_).subset ?_
  · rw [aux_sym_398]; norm_num [aux_sym_8494]
  · intro x hx
    show q.eval x = 0
    rw [aux_sym_398]
    exact hx

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem aux_le_lem_10423 (h2 : v.valuation F 2 = 1) : v.valuation F 3 ≤ 1 := by
  have h3 : (3 : F) = 1 + 2 := by norm_num
  rw [h3]
  exact Valuation.map_add_le _ (by rw [map_one]) h2.le

theorem aux_eq_lem_8567 (h2 : v.valuation F 2 = 1) : v.valuation F 4 = 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]

theorem exp_eq_lem_61 (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2) (h2 : v.valuation F 2 = 1)
    (hX : x + 1 ≠ 0) (hm : x ^ 2 + 3 - 2 * y ≠ 0) (hp : x ^ 2 + 3 + 2 * y ≠ 0) :
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 - 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 + 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x + 1) = WithZero.exp (2 * n)) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have h3 := aux_le_lem_10423 v h2
  have h4 := aux_eq_lem_8567 v h2
  have aux_sym_8200 : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hx1 : x - 1 ≠ 0 := fun h => mul_ne_zero hp hm (by rw [aux_sym_8200, h]; ring)
  have h_step_12337 : v.valuation F (2 * y) = v.valuation F y := by rw [Valuation.map_mul, h2, one_mul]
  rcases lt_or_ge 1 (v.valuation F x) with hA | hB
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hA
    obtain ⟨aux_sym_4128, hkx⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hx0
    have hk : 0 < aux_sym_4128 := by rw [hkx, e0, WithZero.exp_lt_exp] at hA; exact hA
    have h_step_7377 : v.valuation F (x + 1) = WithZero.exp aux_sym_4128 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hA), hkx]
    have hx3 : v.valuation F (x ^ 3) = WithZero.exp (3 * aux_sym_4128) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hx2 : v.valuation F (x ^ 2) = WithZero.exp (2 * aux_sym_4128) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hlt : v.valuation F (x + 2) < v.valuation F (x ^ 3) := by
      rw [hx3]
      refine lt_of_le_of_lt (Valuation.map_add_le _ hkx.le (h2.le.trans ?_)) ?_
      · rw [e0, WithZero.exp_le_exp]; omega
      · rw [WithZero.exp_lt_exp]; omega
    have h_step_6521 : v.valuation F (y ^ 2) = WithZero.exp (3 * aux_sym_4128) := by
      rw [hy, show x ^ 3 + x + 2 = x ^ 3 + (x + 2) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, hx3]
    have hy0 : y ≠ 0 := by rintro rfl; simp at h_step_6521; exact WithZero.exp_ne_zero h_step_6521.symm
    obtain ⟨aux_sym_10871, h_step_1474⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hy0
    have hyk : 2 * aux_sym_10871 = 3 * aux_sym_4128 := by
      rw [map_pow, h_step_1474, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at h_step_6521
      push_cast at h_step_6521
      exact h_step_6521
    have hsq : v.valuation F (x ^ 2 + 3) = WithZero.exp (2 * aux_sym_4128) := by
      rw [Valuation.map_add_eq_of_lt_left _
        (lt_of_le_of_lt h3 (by rw [hx2, e0, WithZero.exp_lt_exp]; omega)), hx2]
    have h_step_28252 : v.valuation F (2 * y) < v.valuation F (x ^ 2 + 3) := by
      rw [h_step_12337, h_step_1474, hsq, WithZero.exp_lt_exp]; omega
    have h_step_43823 : v.valuation F (-(2 * y)) < v.valuation F (x ^ 2 + 3) := by
      rwa [Valuation.map_neg]
    refine ⟨⟨aux_sym_4128 / 2, ?_⟩, ⟨aux_sym_4128 / 2, ?_⟩, ⟨aux_sym_4128 / 2, ?_⟩⟩
    · rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ h_step_43823, hsq, WithZero.exp_inj]; omega
    · rw [Valuation.map_add_eq_of_lt_left _ h_step_28252, hsq, WithZero.exp_inj]; omega
    · rw [h_step_7377, WithZero.exp_inj]; omega
  · have h_step_40394 : v.valuation F (x + 1) ≤ 1 := Valuation.map_add_le _ hB (by rw [map_one])
    have h_step_33460 : v.valuation F y ≤ 1 := by
      by_contra hc
      push Not at hc
      have hy0 : y ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨aux_sym_10871, h_step_1474⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hy0
      have hk : 0 < aux_sym_10871 := by rw [h_step_1474, e0, WithZero.exp_lt_exp] at hc; exact hc
      have hle : v.valuation F (x ^ 3 + x + 2) ≤ 1 :=
        Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 3) hB) h2.le
      rw [← hy, map_pow, h_step_1474, ← WithZero.exp_nsmul, e0, WithZero.exp_le_exp,
        nsmul_eq_mul] at hle
      push_cast at hle
      omega
    rcases lt_or_eq_of_le h_step_40394 with hX1 | hX1
    · obtain ⟨kX, h_step_723⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hX
      have hk : kX < 0 := by rw [h_step_723, e0, WithZero.exp_lt_exp] at hX1; exact hX1
      have hX2 : v.valuation F ((x + 1) ^ 2) < 1 := by
        rw [map_pow, h_step_723, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
        push_cast
        omega
      have h_step_31711 : ∀ c : F, v.valuation F c ≤ 1 → v.valuation F (c * (x + 1)) < 1 := by
        intro c hc
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hX1
      have hq : v.valuation F ((x + 1) ^ 2 + (-3) * (x + 1) + 4) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ hX2 (h_step_31711 _ (by rw [Valuation.map_neg]; exact h3))), h4]
      have hfac : y ^ 2 = (x + 1) * ((x + 1) ^ 2 + (-3) * (x + 1) + 4) := by
        linear_combination hy
      have hy2 : v.valuation F (y ^ 2) = WithZero.exp kX := by
        rw [hfac, Valuation.map_mul, hq, mul_one, h_step_723]
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact WithZero.exp_ne_zero hy2.symm
      obtain ⟨aux_sym_10871, h_step_1474⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hy0
      have hyk : 2 * aux_sym_10871 = kX := by
        rw [map_pow, h_step_1474, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy2
        push_cast at hy2
        exact hy2
      have hylt : v.valuation F (2 * y) < 1 := by
        rw [h_step_12337, h_step_1474, e0, WithZero.exp_lt_exp]; omega
      have hg : ∀ s : F, v.valuation F s < 1 →
          v.valuation F ((x + 1) ^ 2 + (-2) * (x + 1) + s + 4) = 1 := by
        intro s hs
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hX2
            (h_step_31711 _ (by rw [Valuation.map_neg]; exact h2.le))) hs), h4]
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨aux_sym_10871, ?_⟩⟩
      · rw [show x ^ 2 + 3 - 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + -(2 * y) + 4 by ring,
          hg _ (by rwa [Valuation.map_neg])]
        simp
      · rw [show x ^ 2 + 3 + 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + 2 * y + 4 by ring, hg _ hylt]
        simp
      · rw [h_step_723, WithZero.exp_inj]; omega
    · have h_step_2978 : ∀ s : F, v.valuation F s ≤ 1 → v.valuation F (x ^ 2 + 3 + s) ≤ 1 :=
        fun s hs => Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 2) h3) hs
      have h_step_30578 : v.valuation F (x ^ 2 + 3 - 2 * y) ≤ 1 := by
        rw [sub_eq_add_neg]; exact h_step_2978 _ (by rw [Valuation.map_neg, h_step_12337]; exact h_step_33460)
      have h_step_49394 : v.valuation F (x ^ 2 + 3 + 2 * y) ≤ 1 := h_step_2978 _ (by rw [h_step_12337]; exact h_step_33460)
      obtain ⟨aux_sym_5336, aux_sym_6640⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hx1
      have aux_sym_5406 : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) =
          WithZero.exp (4 * aux_sym_5336) := by
        rw [← Valuation.map_mul, aux_sym_8200, map_pow, aux_sym_6640, ← WithZero.exp_nsmul, nsmul_eq_mul]
        norm_num
      have aux_sym_3753 : v.valuation F (x ^ 2 + 3 + 2 * y) = 1 ∨
          v.valuation F (x ^ 2 + 3 - 2 * y) = 1 := by
        by_contra hc
        push Not at hc
        have h_step_54241 := lt_of_le_of_ne h_step_49394 hc.1
        have h_step_52370 := lt_of_le_of_ne h_step_30578 hc.2
        have hsum : v.valuation F (x ^ 2 + 3) < 1 := by
          have := Valuation.map_add_lt _ h_step_54241 h_step_52370
          rwa [show x ^ 2 + 3 + 2 * y + (x ^ 2 + 3 - 2 * y) = 2 * (x ^ 2 + 3) by ring,
            Valuation.map_mul, h2, one_mul] at this
        have h_step_12079 : aux_sym_5336 < 0 := by
          have : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' h_step_49394) h_step_52370
          rw [aux_sym_5406, e0, WithZero.exp_lt_exp] at this
          omega
        have h_step_50534 : v.valuation F ((x - 1) ^ 2) < 1 := by
          rw [map_pow, aux_sym_6640, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
          push_cast
          omega
        have aux_sym_8385 : v.valuation F (2 * (x - 1)) < 1 := by
          rw [Valuation.map_mul, h2, one_mul, aux_sym_6640, e0, WithZero.exp_lt_exp]; exact h_step_12079
        have h1 : v.valuation F ((x - 1) ^ 2 + 2 * (x - 1) + 4) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ (by
            rw [h4]; exact Valuation.map_add_lt _ h_step_50534 aux_sym_8385), h4]
        rw [show (x - 1) ^ 2 + 2 * (x - 1) + 4 = x ^ 2 + 3 by ring] at h1
        rw [h1] at hsum
        exact lt_irrefl _ hsum
      rcases aux_sym_3753 with h1 | h1
      · refine ⟨⟨aux_sym_5336, ?_⟩, ⟨0, by rw [h1]; simp⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, one_mul] at aux_sym_5406
        exact aux_sym_5406
      · refine ⟨⟨0, by rw [h1]; simp⟩, ⟨aux_sym_5336, ?_⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, mul_one] at aux_sym_5406
        exact aux_sym_5406

end Val

theorem aux_lem_17081 {F : Type} [Field F] {c : F} (hc : c ≠ 0) {s : Fin 4 → F} (hs : auxDef_210 s) :
    auxDef_210 (c • s) := by
  refine ⟨?_, fun i => mul_ne_zero hc (hs.2.1 i), fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.1, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_ne_zero hc (hs.2.2 i j hij)

theorem aux_sym_3819 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fin 4 → F)
    (h_step_21241 : ∀ v ∉ S, ∀ i, ∃ n : ℤ, v.valuation F (u i) = WithZero.exp (8 * n))
    {c : F} (hc : c ≠ 0) : aux_sym_142 S (c • u) := by
  intro v aux_sym_6589 k hk i
  obtain ⟨aux_sym_7974, hni⟩ := h_step_21241 v aux_sym_6589 i
  obtain ⟨aux_sym_2375, hnk⟩ := h_step_21241 v aux_sym_6589 k
  obtain ⟨aux_sym_5653, h_step_48542⟩ := aux_sym_9806.exp_eq_of_number_field_lem_3 v hc
  have hik := hk i
  simp only [Pi.smul_apply, smul_eq_mul, Valuation.map_mul] at hik
  rw [hni, hnk, h_step_48542, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp] at hik
  have hr : (c • u) i / (c • u) k = u i / u k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hr, map_div₀, hni, hnk, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le (show aux_sym_7974 ≤ aux_sym_2375 by omega) with h | h
  · left
    rw [h, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem aux_decl_173 {F : Type} [Field F] [NumberField F] (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2)
    (hb : aux_sym_8494 x ≠ 0) : auxDef_210 (aux_sym_187 (x, y)) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = 1 →
        ∀ i, ∃ n : ℤ, v.valuation F (aux_sym_187 (x, y) i) = WithZero.exp (8 * n) := by
  simp only [aux_sym_8494, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨hx1, hX⟩, h3⟩, h4⟩ := hb
  have e0 : aux_sym_187 (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have e1 : aux_sym_187 (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have e2 : aux_sym_187 (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have aux_sym_7858 : aux_sym_187 (x, y) 3 = -32 := rfl
  have aux_sym_8200 : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hm : x ^ 2 + 3 - 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← aux_sym_8200, h, mul_zero])
  have hp : x ^ 2 + 3 + 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← aux_sym_8200, h, zero_mul])
  refine ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun v h2 i => ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, aux_sym_7858]
    linear_combination 8 * hy
  · fin_cases i
    · exact pow_ne_zero 2 hm
    · exact pow_ne_zero 2 hp
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hX)
    · show (-32 : F) ≠ 0
      norm_num
  · have aux_sym_3145 : aux_sym_187 (x, y) 0 + aux_sym_187 (x, y) 1 ≠ 0 := by
      rw [e0, e1]; intro h; apply h3; linear_combination (1 / 2) * h - 4 * hy
    have h23 : aux_sym_187 (x, y) 2 + aux_sym_187 (x, y) 3 ≠ 0 := by
      rw [e2, aux_sym_7858]; intro h; apply h3; linear_combination (-1 / 2) * h
    have h_step_32407 : aux_sym_187 (x, y) 0 + aux_sym_187 (x, y) 2 ≠ 0 := by
      rw [e0, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 - 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 - 2 * y) ^ 2) * h
    have h13 : aux_sym_187 (x, y) 1 + aux_sym_187 (x, y) 3 ≠ 0 := by
      rw [e1, aux_sym_7858]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 - 2 * y) ^ 2 - 32) * h
    have h_step_12017 : aux_sym_187 (x, y) 0 + aux_sym_187 (x, y) 3 ≠ 0 := by
      rw [e0, aux_sym_7858]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 + 2 * y) ^ 2 - 32) * h
    have h12 : aux_sym_187 (x, y) 1 + aux_sym_187 (x, y) 2 ≠ 0 := by
      rw [e1, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 + 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 + 2 * y) ^ 2) * h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact aux_sym_3145 | exact h23 | exact h_step_32407 | exact h13 | exact h_step_12017 | exact h12
      | exact (add_comm _ _).trans_ne aux_sym_3145 | exact (add_comm _ _).trans_ne h23
      | exact (add_comm _ _).trans_ne h_step_32407 | exact (add_comm _ _).trans_ne h13
      | exact (add_comm _ _).trans_ne h_step_12017 | exact (add_comm _ _).trans_ne h12
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := exp_eq_lem_61 v x y hy h2 hX hm hp
    fin_cases i
    · refine ⟨a, ?_⟩
      show v.valuation F ((x ^ 2 + 3 - 2 * y) ^ 2) = _
      rw [map_pow, ha, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨b, ?_⟩
      show v.valuation F ((x ^ 2 + 3 + 2 * y) ^ 2) = _
      rw [map_pow, hb, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨c, ?_⟩
      show v.valuation F (-2 * (x + 1) ^ 4) = _
      rw [Valuation.map_mul, Valuation.map_neg, h2, one_mul, map_pow, hc, ← WithZero.exp_nsmul,
        WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      show v.valuation F (-32) = _
      rw [Valuation.map_neg, show (32 : F) = 2 ^ 5 by norm_num, map_pow, h2, one_pow]
      simp

theorem backward (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS2 : ∀ v ∉ S, v.valuation F 2 = 1) (h : (aux_sym_7777 F).Infinite) :
    {a : Fin 4 → F | a 0 = 1 ∧ auxDef_210 a ∧ aux_sym_142 S a}.Infinite := by
  let G : Set (F × F) := {P | P ∈ aux_sym_7777 F ∧ aux_sym_8494 P.1 ≠ 0}
  have hG : G.Infinite := by
    intro hGf
    apply h
    refine (hGf.union (aux_mem_lem_214 _ aux_lem_30179)).subset ?_
    intro P hP
    by_cases hb : aux_sym_8494 P.1 = 0
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl ⟨hP, hb⟩
  let f : F × F → Fin 4 → F := fun P => (aux_sym_187 P 0)⁻¹ • aux_sym_187 P
  have hmem : ∀ P ∈ G, f P ∈ {a : Fin 4 → F | a 0 = 1 ∧ auxDef_210 a ∧ aux_sym_142 S a} := by
    rintro ⟨x, y⟩ ⟨hP, hb⟩
    obtain ⟨hpr, h_step_21241⟩ := aux_decl_173 x y hP hb
    have hc : (aux_sym_187 (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    refine ⟨?_, aux_lem_17081 hc hpr, aux_sym_3819 S _ (fun v aux_sym_6589 => h_step_21241 v (hS2 v aux_sym_6589)) hc⟩
    show (aux_sym_187 (x, y) 0)⁻¹ * aux_sym_187 (x, y) 0 = 1
    exact inv_mul_cancel₀ (hpr.2.1 0)
  have h_step_23817 : ∀ a : Fin 4 → F, {P | P ∈ G ∧ f P = a}.Finite := by
    intro a
    refine (aux_mem_lem_214 _ (aux_eq_lem_12699 (16 * a 2 / a 3))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨hP, hb⟩, rfl⟩
    refine ⟨hP, ?_⟩
    obtain ⟨hpr, -⟩ := aux_decl_173 x y hP hb
    have hc : (aux_sym_187 (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    show (x + 1) ^ 4 = 16 * ((aux_sym_187 (x, y) 0)⁻¹ * (-2 * (x + 1) ^ 4)) /
      ((aux_sym_187 (x, y) 0)⁻¹ * -32)
    have h0 := hpr.2.1 0
    field_simp
    ring
  intro hA
  apply hG
  have h_step_5657 : (f '' G).Finite := hA.subset (by rintro _ ⟨P, hP, rfl⟩; exact hmem P hP)
  refine (h_step_5657.biUnion fun a _ => h_step_23817 a).subset ?_
  intro P hP
  exact Set.mem_biUnion (Set.mem_image_of_mem f hP) ⟨hP, rfl⟩

end AuxNs1865

theorem AuxNs1865 : auxDef_3326 := by
  intro hA hD F _ _ S hS hS2
  exact ⟨AuxNs1865.forward hA hD F S hS, AuxNs1865.backward F S hS2⟩

end aux_sym_5167.AuxNs2095
