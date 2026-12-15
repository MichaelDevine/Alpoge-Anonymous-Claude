module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart12

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι J : Type}

lemma SumStruct114 (S : Finset J) : ∀ {ι : Type} {a b : (ι → F) → J → F} {o : (ι → F) → F},
    (∀ j, LinearRecurrenceNs152 (a · j)) → (∀ j, LinearRecurrenceNs152 (b · j)) → LinearRecurrenceNs152 o →
    TensorLiouvilleNs122 (129 * #S + 1) fun x => propIndicator (o x = ∑ j ∈ S, a x j * b x j) := by
  induction S using Finset.induction_on with
  | empty => intro ι a b o ha hb ho; simpa using tensor_liouville_eq_lem_718 ho ho ho fun u _ _ => u = 0
  | insert t S ht ih =>
    intro ι a b o ha hb ho
    have h := tensor_liouville_eq_lem_780 (ih (a := fun y => a fun i => y (.inl i)) (b := fun y => b fun i => y (.inl i))
      (o := fun y : ι ⊕ Unit → F => y (.inr ())) (fun k => (ha k).core_arithmetic_eq_lem_22754 _) (fun k => (hb k).core_arithmetic_eq_lem_22754 _)
          (LinearRecurrenceNs152.polynomialRingsDef_42 _))
      (core_arithmetic_prop_lem_2562 (K := Fin 4) (g := fun y => ![o fun i => y (.inl i), a (fun i => y (.inl i)) t,
        b (fun i => y (.inl i)) t, y (.inr ())]) (fun k => by
          fin_cases k
          exacts [ho.core_arithmetic_eq_lem_22754 _, (ha t).core_arithmetic_eq_lem_22754 _, (hb t).core_arithmetic_eq_lem_22754 _, LinearRecurrenceNs152.polynomialRingsDef_42 _]) fun v => propIndicator (v 0 = v 1 * v 2 +
              v 3))
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 h (fun x _ => ∑ k ∈ S, a x k * b x k) fun x u => ?_)
      (by simp [card_insert_of_notMem ht]; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, sum_insert ht, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext fun _ => h1, by rw [h2, h1]⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
lemma core_arithmetic_eq_lem_1690 (S : Finset J) : ∀ {ι : Type} {a : (ι → F) → J → F} {o o' : (ι → F) → F},
    (∀ j, LinearRecurrenceNs152 (a · j)) → LinearRecurrenceNs152 o → LinearRecurrenceNs152 o' → TensorLiouvilleNs122 (258 * #S + 1) fun x =>
      propIndicator (o x = propIndicator (1 ≤ #{j ∈ S | a x j = 1}) ∧ o' x = propIndicator (2 ≤ #{j ∈ S | a x j = 1})) := by
  induction S using Finset.induction_on with
  | empty => intro ι a o o' ha ho ho'; simpa using tensor_liouville_eq_lem_718 ho ho' ho fun u v _ => u = 0 ∧ v = 0
  | insert t S ht ih =>
    intro ι a o o' ha ho ho'
    have h := tensor_liouville_eq_lem_780 (ih (a := fun y => a fun i => y (.inl i)) (o := fun y : ι ⊕ Bool → F => y
        (.inr true))
      (o' := fun y => y (.inr false)) (fun k => (ha k).core_arithmetic_eq_lem_22754 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _))
      (core_arithmetic_prop_lem_2562 (K := Fin 5) (g := fun y => ![o fun i => y (.inl i), o' fun i => y (.inl i),
        a (fun i => y (.inl i)) t, y (.inr true), y (.inr false)]) (fun k => by
          fin_cases k
          exacts [ho.core_arithmetic_eq_lem_22754 _, ho'.core_arithmetic_eq_lem_22754 _, (ha t).core_arithmetic_eq_lem_22754 _, LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.polynomialRingsDef_42 _])
        fun v => propIndicator (v 0 = propIndicator (v 3 = 1 ∨ v 2 = 1) ∧ v 1 = propIndicator (v 4 = 1 ∨ v 3 = 1 ∧ v 2 = 1)))
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 h (fun x b => propIndicator ((if b then 1 else 2) ≤ #{j ∈ S | a x j = 1})) fun x u
        => ?_)
      (by simp [card_insert_of_notMem ht]; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    have mvpoly_poly_eq_lem_1066 : #{j ∈ insert t S | a x j = 1} = #{j ∈ S | a x j = 1} + if a x t = 1 then 1 else 0 :=
        by
      by_cases hat : a x t = 1
      · rw [filter_insert, if_pos hat, if_pos hat, card_insert_of_notMem (by simp [ht])]
      · rw [filter_insert, if_neg hat, if_neg hat, add_zero]
    have linear_recurrence_eq_lem_486 : (propIndicator (propIndicator (1 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∨ a x t = 1) : F) =
        propIndicator (1 ≤ #{j ∈ insert t S | a x j = 1}) := by
      apply core_arithmetic_eq_lem_7614; rw [core_arithmetic_iff_lem_890, mvpoly_poly_eq_lem_1066]; by_cases hat : a x t = 1 <;> simp only [hat, if_true,
          if_false,
        true_iff, or_true, or_false, add_zero] <;> omega
    have linear_recurrence_eq_lem_500 : (propIndicator (propIndicator (2 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∨
        propIndicator (1 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∧ a x t = 1) : F) =
        propIndicator (2 ≤ #{j ∈ insert t S | a x j = 1}) := by
      apply core_arithmetic_eq_lem_7614; rw [core_arithmetic_iff_lem_890, core_arithmetic_iff_lem_890, mvpoly_poly_eq_lem_1066]; by_cases hat : a x t = 1 <;> simp only [hat,
        if_true, if_false, and_true, and_false, or_false, add_zero, ne_eq, not_false_eq_true] <;>
            omega
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨funext fun b => by cases b <;> assumption, ?_⟩
      rw [h3, h4, h1, h2]; exact ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩
    · rintro ⟨rfl, h3, h4⟩; exact ⟨⟨rfl, rfl⟩, h3.trans linear_recurrence_eq_lem_486.symm, h4.trans linear_recurrence_eq_lem_500.symm⟩

variable [Fintype J] {P : Type} [Fintype P] [DecidableEq P]
def suppSumDef (g : J → P) (A : Finset J) : Finset J := {j ∈ A | 2 ≤ #{i ∈ A | g i = g j}}
lemma abs_le_lem_1920 (g : J → P) {A B} (h : A ⊆ B) : suppSumDef g A ⊆ suppSumDef g B := fun j hj => by
  simp only [suppSumDef, mem_filter] at hj ⊢
  exact ⟨h hj.1, hj.2.trans (card_le_card (filter_subset_filter _ h))⟩
lemma abs_le_lem_554 (A : Finset J) (u : ℕ) :
    #{g : J → P | 2 * u ≤ #(suppSumDef g A) + 1} ≤ 2 ^ #A * (#A ^ u * card P ^ (card J - u)) := by
  have key : ∀ B ∈ powersetCard u A, #{g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r} ≤
      #A ^ u * card P ^ (card J - u) := by
    intro B hB
    rw [mem_powersetCard] at hB
    let f : (J → P) → J → J ⊕ P := fun g j =>
      if h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r then .inl h.2.choose else .inr (g j)
    calc _ ≤ #(Fintype.piFinset fun j => if j ∈ B then A.map .inl else (univ : Finset P).map .inr)
        := by
          refine card_le_card_of_injOn f (by
            intro g hg
            have hg := (mem_filter.1 hg).2
            rw [mem_coe, Fintype.mem_piFinset]
            intro j
            by_cases hj : j ∈ B
            · have h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r := ⟨hj, hg j hj⟩
              simp only [f, dif_pos h, if_pos hj, mem_map, Function.Embedding.inl_apply,
                  Sum.inl.injEq]
              exact ⟨_, h.2.choose_spec.1, rfl⟩
            · simp [f, hj]) ?_
          intro g hg g' hg' e
          have hg := (mem_filter.1 hg).2
          have hg' := (mem_filter.1 hg').2
          have off : ∀ j ∉ B, g j = g' j := fun j hj => by simpa [f, hj] using congrFun e j
          funext j
          by_cases hj : j ∈ B
          · have h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r := ⟨hj, hg j hj⟩
            have h' : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g' j = g' r := ⟨hj, hg' j hj⟩
            have e1 := congrFun e j
            simp only [f, dif_pos h, dif_pos h', Sum.inl.injEq] at e1
            rw [h.2.choose_spec.2.2, h'.2.choose_spec.2.2, ← e1, off _ h.2.choose_spec.2.1]
          · exact off j hj
      _ = _ := by
          rw [Fintype.card_piFinset]
          rw [prod_congr rfl fun j _ => (apply_ite card _ _ _).trans (by simp : ite (j ∈ B) #(A.map
            Function.Embedding.inl) #((univ : Finset P).map Function.Embedding.inr) = ite (j ∈ B)
                #A (card P)),
            prod_ite, prod_const, prod_const]
          have h1 : filter (· ∈ B) univ = B := by ext; simp
          have h2 : filter (· ∉ B) univ = Bᶜ := by ext; simp
          rw [h1, h2, card_compl, hB.2]
  calc _ ≤ #((powersetCard u A).biUnion fun B => {g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r})
      := by
        refine card_le_card fun g hg => ?_
        have hu := (mem_filter.1 hg).2
        have hC : suppSumDef g A ⊆ A := filter_subset _ _
        obtain ⟨R, h_step_hyp_58062, h_integrable_hyp_56, h_step_hyp_58844⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (↑(suppSumDef g A))
          ((suppSumDef g A).image g) (by rw [coe_image]; exact Set.surjOn_image _ _)
        have hR : 2 * #R ≤ #(suppSumDef g A) := by
          rw [← card_image_of_injOn h_integrable_hyp_56, h_step_hyp_58844]
          refine mul_card_image_le_card _ _ fun p hp => ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          have hj2 := (mem_filter.1 hj).2
          refine hj2.trans (card_le_card fun i hi => ?_)
          have hi' := mem_filter.1 hi
          refine mem_filter.2 ⟨mem_filter.2 ⟨hi'.1, ?_⟩, hi'.2⟩
          have : filter (fun k => g k = g i) A = filter (fun k => g k = g j) A := by rw [hi'.2]
          rwa [this]
        obtain ⟨B, hB, h_ne_zero_hyp_2002⟩ := exists_subset_card_eq (s := suppSumDef g A \ R) (n := u) (by
          rw [card_sdiff_of_subset (by exact_mod_cast h_step_hyp_58062)]; omega)
        refine mem_biUnion.2 ⟨B, mem_powersetCard.2 ⟨(hB.trans sdiff_subset).trans hC, h_ne_zero_hyp_2002⟩,
          mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩⟩
        have h_step_hyp_21996 := (mem_sdiff.1 (hB hj)).1
        have : g j ∈ R.image g := h_step_hyp_58844 ▸ mem_image_of_mem g h_step_hyp_21996
        obtain ⟨r, hr, e⟩ := mem_image.1 this
        exact ⟨r, hC (by exact_mod_cast h_step_hyp_58062 hr), fun h_step_hyp_18696 => (mem_sdiff.1 (hB h_step_hyp_18696)).2 hr, e.symm⟩
    _ ≤ ∑ B ∈ powersetCard u A, #A ^ u * card P ^ (card J - u) := card_biUnion_le.trans (sum_le_sum
        key)
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

private lemma combinatorics_graph_le_lem_884 {m i a s : ℕ} (matrix_eq_zero_lem_168 : m ≤ 2 ^ i * a) (hs : s < a) :
    m.choose (s + 1) * (2 ^ (s + 1) * (s + 1) ^ (s / 4 + 1)) ^ (i + 4) * 2 ^ (s + 2) ≤
      ((256 * a) ^ (s / 4 + 1)) ^ (i + 4) := by
  have hf : (s + 1) ^ (s + 1) ≤ 3 ^ (s + 1) * (s + 1).factorial := by
    have h := Real.pow_div_factorial_le_exp (x := ((s + 1 : ℕ) : ℝ)) (by positivity) (s + 1)
    rw [div_le_iff₀ (by positivity)] at h
    have h3 : Real.exp ((s + 1 : ℕ) : ℝ) ≤ 3 ^ (s + 1) := by
      rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have prop_fld_2238 : (s + 1) ^ (s + 1) * m.choose (s + 1) ≤ 3 ^ (s + 1) * (2 ^ i * a) ^ (s + 1) := by
    calc _ ≤ 3 ^ (s + 1) * ((s + 1).factorial * m.choose (s + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hf
      _ ≤ _ := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left matrix_eq_zero_lem_168
              _))
  have hL : s + 1 ≤ (s / 4 + 1) * (i + 4) :=
    (show s + 1 ≤ (s / 4 + 1) * 4 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have han : a ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) ≤
      (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) := by
    calc _ = a ^ (s + 1) * ((s + 1) ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4) - (s + 1))) := by
          rw [← pow_add, Nat.add_sub_cancel' hL]
      _ ≤ a ^ (s + 1) * ((s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4) - (s + 1))) := by
          gcongr; omega
      _ = _ := by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hL]
  have h_dvd_hyp_98 : 2 * (s + 1) ≤ 8 * (s / 4 + 1) := by omega
  have matrix_linear_eq_lem_5150 : 2 * (s + 1) + i * (s + 1) + (s + 1) * (i + 4) + (s + 2) ≤ 8 * ((s / 4 + 1) * (i + 4))
      := by
    nlinarith [Nat.mul_le_mul_right (i + 4) h_dvd_hyp_98]
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < s + 1) (s + 1))
  calc _ = (s + 1) ^ (s + 1) * m.choose (s + 1) *
        (2 ^ ((s + 1) * (i + 4)) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (s + 2)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ 3 ^ (s + 1) * (2 ^ i * a) ^ (s + 1) *
        (2 ^ ((s + 1) * (i + 4)) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (s + 2)) :=
        Nat.mul_le_mul_right _ prop_fld_2238
    _ = 3 ^ (s + 1) * 2 ^ (i * (s + 1)) * 2 ^ ((s + 1) * (i + 4)) * 2 ^ (s + 2) *
        (a ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4))) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ 4 ^ (s + 1) * 2 ^ (i * (s + 1)) * 2 ^ ((s + 1) * (i + 4)) * 2 ^ (s + 2) *
        ((s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4))) := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _))))
              han
    _ = (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) *
        2 ^ (2 * (s + 1) + i * (s + 1) + (s + 1) * (i + 4) + (s + 2)) := by
        rw [show (4 : ℕ) ^ (s + 1) = 2 ^ (2 * (s + 1)) by rw [pow_mul]; norm_num]; ring
    _ ≤ (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (8 * ((s / 4 + 1) * (i + 4))) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150)
    _ = _ := by rw [← pow_mul, pow_mul 2 8, mul_pow, show (2 : ℕ) ^ 8 = 256 by norm_num]; ring

lemma combinatorics_graph_exists_lem_336 {i a : ℕ} (a0 : 0 < a) (matrix_eq_zero_lem_168 : card J ≤ 2 ^ i * a) :
    ∃ g : Fin (i + 4) → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(suppSumDef (g r) A) ≤ #A :=
        by
  by_contra hno
  push_neg at hno
  have term : ∀ s < a, (card J).choose (s + 1) * (2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) *
      (256 * a) ^ (card J - (s / 4 + 1)))) ^ (i + 4) * 2 ^ (s + 2) ≤ ((256 * a) ^ card J) ^ (i + 4)
          := by
    intro s hs
    rcases lt_or_ge (card J) (s + 1) with hm | hm
    · simp [Nat.choose_eq_zero_of_lt hm]
    have core := combinatorics_graph_le_lem_884 (s := s) matrix_eq_zero_lem_168 hs
    have hu : s / 4 + 1 ≤ card J := by omega
    calc _ = ((256 * a) ^ (card J - (s / 4 + 1))) ^ (i + 4) * ((card J).choose (s + 1) *
          (2 ^ (s + 1) * (s + 1) ^ (s / 4 + 1)) ^ (i + 4) * 2 ^ (s + 2)) := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ ((256 * a) ^ (card J - (s / 4 + 1))) ^ (i + 4) * ((256 * a) ^ (s / 4 + 1)) ^ (i + 4) :=
          Nat.mul_le_mul_left _ core
      _ = _ := by rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hu]
  have cover : (univ : Finset (Fin (i + 4) → J → Fin (256 * a))) ⊆ (range a).biUnion fun s =>
      (powersetCard (s + 1) univ).biUnion fun A =>
        Fintype.piFinset fun _ => {h : J → Fin (256 * a) | 2 * (s / 4 + 1) ≤ #(suppSumDef h A) + 1} := by
    intro g _
    obtain ⟨A, hA, hr⟩ := hno g
    obtain ⟨s, hs⟩ : ∃ s, #A = s + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have := hr 0; have : #(suppSumDef (g 0) A) ≤ #A := card_le_card (filter_subset _ _); omega
    exact mem_biUnion.2 ⟨s, mem_range.2
        (by omega), mem_biUnion.2 ⟨A, mem_powersetCard.2 ⟨subset_univ _, hs⟩,
      Fintype.mem_piFinset.2 fun r => mem_filter.2 ⟨mem_univ _, by have := hr r; omega⟩⟩⟩
  have hA : ∀ s, ∀ A ∈ powersetCard (s + 1) (univ : Finset J), #(Fintype.piFinset fun _ : Fin (i +
      4) =>
      {h : J → Fin (256 * a) | 2 * (s / 4 + 1) ≤ #(suppSumDef h A) + 1}) ≤
      (2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) * (256 * a) ^ (card J - (s / 4 + 1)))) ^ (i + 4) := by
    intro s A hA
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have := abs_le_lem_554 (P := Fin (256 * a)) A (s / 4 + 1)
    rwa [(mem_powersetCard.1 hA).2, Fintype.card_fin] at this
  have h2 := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun s _ =>
    card_biUnion_le.trans (sum_le_sum (hA s))))
  simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin] at h2
  set M := ((256 * a) ^ card J) ^ (i + 4) with h_log_hyp_324
  have h3 : (M : ℝ) ≤ ∑ s ∈ range a, (M : ℝ) / 2 ^ (s + 2) := by
    refine ((Nat.cast_le (α := ℝ)).2 h2).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun s hs => ?_
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast term s (mem_range.1 hs)
  have h4 : ∑ s ∈ range a, (M : ℝ) / 2 ^ (s + 2) = (M : ℝ) / 4 * ∑ s ∈ range a, (1 / 2 : ℝ) ^ s :=
      by
    rw [mul_sum]; refine sum_congr rfl fun s _ => ?_; rw [pow_add, one_div_pow]; ring
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (pow_pos (pow_pos (by omega) _) _)
  nlinarith [sum_geometric_two_le a]

theorem convex_measure_le_lem_46 : IsTensorLiouvilleEqPred := by
  refine ⟨10 ^ 4, fun J Kv _ _ i a k matrix_eq_zero_lem_168 hak => ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · haveI : IsEmpty J := Fintype.card_eq_zero_iff.1 (by simpa using matrix_eq_zero_lem_168)
    exact ⟨Empty, inferInstance, fun _ j => isEmptyElim j, by simp, fun _ _ j => isEmptyElim j,
      tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => core_arithmetic_eq_zero_lem_194 ⟨by simp [wt], fun p => p.elim⟩⟩
  obtain ⟨D, hD⟩ : ∃ D, D = i + 4 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin D → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(suppSumDef (g r)
      A) ≤ #A := by
    subst hD; exact combinatorics_graph_exists_lem_336 a0 matrix_eq_zero_lem_168
  have CoreArithmeticNs646 : 0 < D := by omega
  set T := D * (k + 1) with hT
  have MatrixLinearNs2180 : 0 < T := Nat.mul_pos CoreArithmeticNs646 k.succ_pos
  let G : ℕ → J → Fin (256 * a) := fun t => g ⟨t % D, Nat.mod_lt _ CoreArithmeticNs646⟩
  let A : (J → F) → ℕ → Finset J := fun S t => Nat.rec {j | S j = 1} (fun t B => suppSumDef (G t) B) t
  have As : ∀ S t, A S (t + 1) = suppSumDef (G t) (A S t) := fun _ _ => rfl
  have PolynomialRingsNs498 : ∀ S j, j ∈ A S 0 ↔ S j = 1 := fun S j => by simp [A]
  have h_le_hyp_9618 : ∀ S t t', t ≤ t' → A S t' ⊆ A S t := fun S t t' h => by
    induction h with
    | refl => exact subset_rfl
    | step _ ih => rw [As]; exact (filter_subset _ _).trans ih
  have det_eq_lem_278 : ∀ S, wt S ≤ a → ∀ q, 2 ^ q * #(A S (D * q)) ≤ wt S := by
    intro S hS q
    induction q with
    | zero => simp [A, wt]
    | succ q ih =>
      obtain ⟨r, hr⟩ := hg (A S (D * q)) ((Nat.le_mul_of_pos_left _ (by positivity)).trans
          (ih.trans hS))
      have e : G (D * q + r) = g r := congrArg g (Fin.ext (show (D * q + r) % D = r by
        rw [Nat.mul_comm, Nat.mul_add_mod_of_lt r.2]))
      have h1 : A S (D * (q + 1)) ⊆ suppSumDef (g r) (A S (D * q)) := by
        refine (h_le_hyp_9618 S (D * q + r + 1) (D * (q + 1))
            (by have := r.2; rw [mul_add_one]; omega)).trans ?_
        rw [As, e]; exact abs_le_lem_1920 _ (h_le_hyp_9618 _ _ _ (by omega))
      calc _ ≤ 2 ^ q * (2 * #(suppSumDef (g r) (A S (D * q)))) := by
            rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (card_le_card h1))
        _ ≤ _ := (Nat.mul_le_mul_left _ hr).trans ih
  have matrix_abs_le_lem_10 : ∀ S, wt S ≤ a → A S T = ∅ := fun S hS => card_eq_zero.1 (by
    have h1 : 2 ^ (k + 1) * #(A S T) ≤ wt S := det_eq_lem_278 S hS (k + 1)
    have h2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_contra h0
    have := Nat.le_mul_of_pos_right (2 ^ (k + 1)) (Nat.pos_of_ne_zero h0)
    omega)
  let τ : (J → F) → J → ℕ := fun S j => if h : ∃ t, j ∉ A S (t + 1) then Nat.find h else 0
  have h_le_hyp_8014 : ∀ S j, wt S ≤ a → S j = 1 → j ∈ A S (τ S j) ∧ j ∉ A S (τ S j + 1) ∧ τ S j < T := by
    intro S j hS hj
    have ex : ∃ t, j ∉ A S (t + 1) := ⟨T - 1, by rw [Nat.sub_add_cancel MatrixLinearNs2180, matrix_abs_le_lem_10 S hS]; simp⟩
    simp only [τ, dif_pos ex]
    refine ⟨?_, Nat.find_spec ex, (Nat.find_min' ex (show j ∉ A S (T - 1 + 1) by
      rw [Nat.sub_add_cancel MatrixLinearNs2180, matrix_abs_le_lem_10 S hS]; simp)).trans_lt (by omega)⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h, PolynomialRingsNs498]; exact hj
    · have := Nat.find_min ex (Nat.sub_lt h one_pos)
      rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find ex from h), not_not] at this
  have mem : ∀ S j, wt S ≤ a → ∀ t, (j ∈ A S t ↔ S j = 1 ∧ t ≤ τ S j) := by
    intro S j hS t
    by_cases hj : S j = 1
    · obtain ⟨h1, h2, -⟩ := h_le_hyp_8014 S j hS hj
      refine ⟨fun h => ⟨hj, not_lt.1 fun h' => h2 (h_le_hyp_9618 _ _ _ h' h)⟩, fun h => h_le_hyp_9618 _ _ _ h.2 h1⟩
    · exact ⟨fun h => (hj ((PolynomialRingsNs498 S j).1 (h_le_hyp_9618 _ _ _ (Nat.zero_le t) h))).elim, fun h => (hj h.1).elim⟩
  let ν : (J → F) → J → Fin D × Fin (256 * a) := fun S j => (⟨τ S j % D, Nat.mod_lt _ CoreArithmeticNs646⟩, G (τ S
      j) j)
  refine ⟨Fin D × Fin (256 * a), inferInstance, ν,
    by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith, fun S hS => ?_, ?_⟩
  · have key : ∀ j j', S j = 1 → S j' = 1 → τ S j ≤ τ S j' → ν S j = ν S j' → j = j' := by
      intro j j' hj hj' hle he
      obtain ⟨a1, a2, -⟩ := h_le_hyp_8014 S j hS hj
      have mvpoly_poly_eq_lem_1986 := (h_le_hyp_8014 S j' hS hj').1
      simp only [ν, Prod.mk.injEq, Fin.mk.injEq] at he
      have h_le_hyp_10430 : G (τ S j') = G (τ S j) := congrArg g (Fin.ext he.1.symm)
      by_contra coeff_ne_zero_of_val_lem
      apply a2
      rw [As, suppSumDef, mem_filter]
      refine ⟨a1, (card_pair coeff_ne_zero_of_val_lem).symm.le.trans (card_le_card ?_)⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨a1, rfl⟩
      · rw [mem_singleton.1 hx]
        exact mem_filter.2 ⟨h_le_hyp_9618 _ _ _ hle mvpoly_poly_eq_lem_1986, (congrFun h_le_hyp_10430 j').symm.trans he.2.symm⟩
    intro j hj j' hj' he
    rcases le_total (τ S j) (τ S j') with h | h
    exacts [key j j' hj hj' h he, (key j' j hj' hj h he.symm).symm]
  have h_step_hyp_57426 : ∀ r : Fin D, #{t : Fin T | (t : ℕ) % D = r} ≤ k + 1 := fun r => by
    refine (card_le_card_of_injOn (fun t : Fin T => (⟨(t : ℕ) / D, Nat.div_lt_of_lt_mul t.2⟩ : Fin
        (k + 1)))
      (by intro t _; exact mem_coe.2 (mem_univ _)) ?_).trans (by simp)
    intro t ht t' ht' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Fin.mk.injEq] at ht ht' e
    have h1 := Nat.div_add_mod (t : ℕ) D
    have h2 := Nat.div_add_mod (t' : ℕ) D
    rw [e, ht.trans ht'.symm] at h1
    exact Fin.ext (by omega)
  have h_lt_hyp_1398 : card J < 2 ^ (i + k + 1) := (matrix_eq_zero_lem_168.trans (Nat.mul_le_mul_left _ hak)).trans_lt
    (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have haw : a < 2 ^ (i + k + 1) := hak.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  let V := (J ⊕ (J ⊕ Fin D × Fin (256 * a)) × Kv) ⊕
    ((Fin (T + 1) × J) ⊕ ((Fin T × Fin (256 * a)) × Bool) ⊕ (J × Fin D))
  have C0 : TensorLiouvilleNs122 (card J * 1) fun y : V → F => propIndicator (∀ j, y (.inr (.inl (0, j))) = y (.inl (.inl j)))
      :=
    card_eq_lem_458 fun j => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (ι := V) (.inr (.inl (0, j)))) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (LinearRecurrenceNs152.polynomialRingsDef_42 (ι := V) (.inr (.inl (0, j)))) fun u v _ => u = v
  have C1 : TensorLiouvilleNs122 (∑ artin_galois_eq_lem_1714 : Fin T × Fin (256 * a), (258 * #{j | G artin_galois_eq_lem_1714.1 j = artin_galois_eq_lem_1714.2} + 1)) fun y : V → F =>
      propIndicator (∀ artin_galois_eq_lem_1714 : Fin T × Fin (256 * a),
        y (.inr (.inr (.inl (artin_galois_eq_lem_1714, true)))) = propIndicator (1 ≤ #{j ∈ {j | G artin_galois_eq_lem_1714.1 j = artin_galois_eq_lem_1714.2} | y (.inr (.inl
            (artin_galois_eq_lem_1714.1.castSucc, j))) = 1}) ∧
        y (.inr (.inr (.inl (artin_galois_eq_lem_1714, false)))) = propIndicator (2 ≤ #{j ∈ {j | G artin_galois_eq_lem_1714.1 j = artin_galois_eq_lem_1714.2} | y (.inr (.inl
            (artin_galois_eq_lem_1714.1.castSucc, j))) = 1})) :=
    tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun artin_galois_eq_lem_1714 => core_arithmetic_eq_lem_1690 _ (a := fun (y : V → F) (j : J) => y (.inr (.inl
        (artin_galois_eq_lem_1714.1.castSucc, j))))
      (o := fun y : V → F => y (.inr (.inr (.inl (artin_galois_eq_lem_1714, true))))) (o' := fun y => y (.inr (.inr (.inl
          (artin_galois_eq_lem_1714, false)))))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _)) fun _ => sum_prod_iff_lem_12 _
  have ArtinGaloisNs674 : TensorLiouvilleNs122 (card (Fin T × J) * 1) fun y : V → F => propIndicator (∀ norm_abs_exists_lem_4 : Fin T × J, y (.inr (.inl
      (norm_abs_exists_lem_4.1.succ, norm_abs_exists_lem_4.2))) =
      y (.inr (.inl (norm_abs_exists_lem_4.1.castSucc, norm_abs_exists_lem_4.2))) * y (.inr (.inr (.inl ((norm_abs_exists_lem_4.1, G norm_abs_exists_lem_4.1 norm_abs_exists_lem_4.2), false)))))
          :=
    card_eq_lem_458 fun norm_abs_exists_lem_4 => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) fun u v w => u = v * w
  have MatrixLinearNs1582 : TensorLiouvilleNs122 (card (J × Fin D) * (129 * (k + 1) + 1)) fun y : V → F => propIndicator (∀ IsCardProdExistsPred12 : J × Fin D,
      y (.inr (.inr (.inr IsCardProdExistsPred12))) = ∑ t ∈ {t : Fin T | (t : ℕ) % D = IsCardProdExistsPred12.2},
        y (.inr (.inl (t.castSucc, IsCardProdExistsPred12.1))) * (1 + y (.inr (.inl (t.succ, IsCardProdExistsPred12.1))))) :=
    card_eq_lem_458 fun IsCardProdExistsPred12 => tensor_liouville_eq_lem_548 (SumStruct114 _ (a := fun (y : V → F) (t : Fin T) => y (.inr (.inl
        (t.castSucc, IsCardProdExistsPred12.1))))
      (b := fun (y : V → F) (t : Fin T) => 1 + y (.inr (.inl (t.succ, IsCardProdExistsPred12.1)))) (o := fun y : V → F
          => y (.inr (.inr (.inr IsCardProdExistsPred12))))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (1 + ·)) (LinearRecurrenceNs152.polynomialRingsDef_42 _))
          (by have := h_step_hyp_57426 IsCardProdExistsPred12.2; omega)
  have PolynomialRingsNs1868 : TensorLiouvilleNs122 (20 * (card J + 1) * (i + k + 1)) fun y : V → F => propIndicator (wt (fun j => y (.inl (.inl
      j))) ≤ a) :=
    tensor_liouville_eq_lem_960 (core_arithmetic_le_lem_6278 (act := fun y : V → F => fun j => y (.inl (.inl j))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
        h_lt_hyp_1398 haw)
      fun y => by rw [abs_eq_lem_686]; unfold wt; congr!
  have PolynomialRingsNs2338 : TensorLiouvilleNs122 (∑ core_arithmetic_ne_zero_lem_632 : (Fin D × Fin (256 * a)) × Kv, (129 * #{j | g core_arithmetic_ne_zero_lem_632.1.1 j = core_arithmetic_ne_zero_lem_632.1.2} + 1)) fun y
      : V → F =>
      propIndicator (∀ core_arithmetic_ne_zero_lem_632 : (Fin D × Fin (256 * a)) × Kv, y (.inl (.inr (.inr core_arithmetic_ne_zero_lem_632.1, core_arithmetic_ne_zero_lem_632.2))) =
        ∑ j ∈ {j | g core_arithmetic_ne_zero_lem_632.1.1 j = core_arithmetic_ne_zero_lem_632.1.2}, y (.inr (.inr (.inr (j, core_arithmetic_ne_zero_lem_632.1.1)))) * y (.inl (.inr (.inl
            j, core_arithmetic_ne_zero_lem_632.2)))) :=
    tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun core_arithmetic_ne_zero_lem_632 => SumStruct114 _ (a := fun (y : V → F) (j : J) => y (.inr (.inr (.inr (j,
        core_arithmetic_ne_zero_lem_632.1.1)))))
      (b := fun (y : V → F) (j : J) => y (.inl (.inr (.inl j, core_arithmetic_ne_zero_lem_632.2)))) (o := fun y : V → F => y
          (.inl (.inr (.inr core_arithmetic_ne_zero_lem_632.1, core_arithmetic_ne_zero_lem_632.2))))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _)) fun _ => sum_prod_iff_lem_12 _
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 C0 C1) ArtinGaloisNs674) MatrixLinearNs1582) PolynomialRingsNs1868) PolynomialRingsNs2338)
    (fun x => Sum.elim (fun norm_abs_exists_lem_4 => propIndicator (norm_abs_exists_lem_4.2 ∈ A (fun j => x (.inl j)) norm_abs_exists_lem_4.1))
      (Sum.elim (fun h_step_hyp_60326 => propIndicator ((if h_step_hyp_60326.2 then 1 else 2) ≤ #{j ∈ {j | G h_step_hyp_60326.1.1 j = h_step_hyp_60326.1.2} |
          (propIndicator (j ∈ A (fun j => x (.inl j)) h_step_hyp_60326.1.1) : F) = 1}))
        fun IsCardProdExistsPred12 => propIndicator (x (.inl IsCardProdExistsPred12.1) = 1 ∧ τ (fun j => x (.inl j)) IsCardProdExistsPred12.1 % D = IsCardProdExistsPred12.2))) fun x b =>
            ?_) ?_
  · have matrixLinearDef_1086 : ∀ j, (propIndicator (j ∈ A (fun j => x (.inl j)) 0) : F) = x (.inl j) := fun j => by
      rw [core_arithmetic_eq_lem_7614 (PolynomialRingsNs498 _ j), sum_prod_iff_lem]
    have polynomialRingsDef_1182 : ∀ (t : ℕ) j, (propIndicator (j ∈ A (fun j => x (.inl j)) (t + 1)) : F) = propIndicator (j ∈ A (fun j => x
        (.inl j)) t) *
        propIndicator (2 ≤ #{i ∈ {i | G t i = G t j} | (propIndicator (i ∈ A (fun j => x (.inl j)) t) : F) = 1}) := fun
                t j => by
      rw [tensor_liouville_eq_zero_lem_10]; apply core_arithmetic_eq_lem_7614; rw [As, suppSumDef, mem_filter]
      exact and_congr_right fun _ => iff_of_eq (congrArg (2 ≤ ·) (congrArg card
          (by ext i; simp [core_arithmetic_iff_lem_890, and_comm])))
    have coreArithmeticDef_2008 : wt (fun j => x (.inl j)) ≤ a → ∀ j (r : Fin D), (propIndicator (x (.inl j) = 1 ∧ τ (fun j => x
        (.inl j)) j % D = r) : F) =
        ∑ t ∈ {t : Fin T | (t : ℕ) % D = r}, propIndicator (j ∈ A (fun j => x (.inl j)) t) *
          (1 + propIndicator (j ∈ A (fun j => x (.inl j)) (t + 1))) := fun hw j r => by
      by_cases h1 : x (.inl j) = 1
      · have hτ := (h_le_hyp_8014 _ j hw h1).2.2
        have term : ∀ t : ℕ, (propIndicator (j ∈ A (fun j => x (.inl j)) t) : F) * (1 + propIndicator (j ∈ A (fun j =>
            x (.inl j)) (t + 1))) =
            propIndicator (t = τ (fun j => x (.inl j)) j) := fun t => by
          simp only [mem _ j hw, h1, true_and]
          unfold propIndicator; split_ifs <;> first | decide | omega
        simp only [term]
        rw [sum_filter, sum_eq_single (⟨_, hτ⟩ : Fin T) (fun t _ ht => by
          split_ifs; exacts [core_arithmetic_eq_zero_lem_742 fun h => ht (Fin.ext h), rfl]) (fun h => (h (mem_univ
              _)).elim)]
        simp only [h1, true_and]; split_ifs with h <;> simp [h]
      · have : ∀ t, j ∉ A (fun j => x (.inl j)) t := fun t h => h1 ((mem _ j hw t).1 h).1
        simp [this, h1]
    have h_step_hyp_18516 : wt (fun j => x (.inl j)) ≤ a → ∀ (p : Fin D × Fin (256 * a)) k,
        ∑ j ∈ {j | g p.1 j = p.2}, (propIndicator (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j % D = p.1) : F)
            * x (.inr (.inl j, k)) =
          ∑ j, propIndicator (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) * x (.inr (.inl j, k)) := fun
              hw p k => by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      have e : (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) ↔
          (g p.1 j = p.2 ∧ (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j % D = p.1)) := by
        obtain ⟨r, q⟩ := p
        simp only [ν, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩; subst h2; exact ⟨h3, h1, rfl⟩
        · rintro ⟨h3, h1, h2⟩
          obtain rfl : (⟨_, Nat.mod_lt _ CoreArithmeticNs646⟩ : Fin D) = r := Fin.ext h2
          exact ⟨h1, rfl, h3⟩
      by_cases hq : g p.1 j = p.2 <;> simp [hq, core_arithmetic_eq_lem_7614 e]
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      have matrix_linear_ne_zero_lem_686 : ∀ (t : Fin (T + 1)) j, b (.inl (t, j)) = propIndicator (j ∈ A (fun j => x (.inl j)) t) := by
        intro t
        induction t using Fin.induction with
        | zero => intro j; rw [h0 j, Fin.val_zero, matrixLinearDef_1086]
        | succ t ih =>
          intro j
          rw [h2 (t, j), ih, (h1 (t, G t j)).2]
          simp only [ih, Fin.val_succ, Fin.coe_castSucc]
          exact (polynomialRingsDef_1182 t j).symm
      refine ⟨funext fun v => ?_, h4, fun p k => ?_⟩
      · rcases v with norm_abs_exists_lem_4 | ⟨⟨t, q⟩, _ | _⟩ | IsCardProdExistsPred12
        · exact matrix_linear_ne_zero_lem_686 norm_abs_exists_lem_4.1 norm_abs_exists_lem_4.2
        · simp only [Sum.elim_inl, Sum.elim_inr, (h1 (t, q)).2, matrix_linear_ne_zero_lem_686, Fin.coe_castSucc,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [Sum.elim_inl, Sum.elim_inr, (h1 (t, q)).1, matrix_linear_ne_zero_lem_686, Fin.coe_castSucc, ↓reduceIte]
        · simp only [Sum.elim_inl, Sum.elim_inr, h3 IsCardProdExistsPred12, matrix_linear_ne_zero_lem_686, Fin.coe_castSucc, Fin.val_succ]
          exact (coreArithmeticDef_2008 h4 IsCardProdExistsPred12.1 IsCardProdExistsPred12.2).symm
      · rw [h5 (p, k)]
        have hex : ∀ j r, b (.inr (.inr (j, r))) = propIndicator (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j
            % D = r) := fun j r => by
          rw [h3 (j, r)]; simp only [matrix_linear_ne_zero_lem_686, Fin.coe_castSucc, Fin.val_succ]; exact (coreArithmeticDef_2008 h4 j r).symm
        simp only [hex]; exact h_step_hyp_18516 h4 p k
    · rintro ⟨rfl, hw, hout⟩
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.coe_castSucc, Fin.val_succ,
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨⟨⟨⟨fun j => matrixLinearDef_1086 j, fun artin_galois_eq_lem_1714 => ⟨rfl, rfl⟩⟩, fun norm_abs_exists_lem_4 => polynomialRingsDef_1182 _ _⟩, fun IsCardProdExistsPred12 => coreArithmeticDef_2008 hw IsCardProdExistsPred12.1
          IsCardProdExistsPred12.2⟩, hw⟩,
        fun core_arithmetic_ne_zero_lem_632 => (hout core_arithmetic_ne_zero_lem_632.1 core_arithmetic_ne_zero_lem_632.2).trans (h_step_hyp_18516 hw core_arithmetic_ne_zero_lem_632.1 core_arithmetic_ne_zero_lem_632.2).symm⟩
  · have fib : ∀ h : J → Fin (256 * a), ∑ q, #{j | h j = q} = card J := fun h => by
      rw [← card_univ]; exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    have s0 : ∀ (c : ℕ) (h : J → Fin (256 * a)), ∑ q, (c * #{j | h j = q} + 1) = c * card J + 256 *
        a :=
      fun c h => by
          rw [sum_add_distrib, ← mul_sum, fib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]
    have s1 : ∑ artin_galois_eq_lem_1714 : Fin T × Fin (256 * a), (258 * #{j | G artin_galois_eq_lem_1714.1 j = artin_galois_eq_lem_1714.2} + 1) = T * (258 * card J
        + 256 * a) := by
      rw [Fintype.sum_prod_type]; simp only [s0, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    have s2 : ∑ core_arithmetic_ne_zero_lem_632 : (Fin D × Fin (256 * a)) × Kv, (129 * #{j | g core_arithmetic_ne_zero_lem_632.1.1 j = core_arithmetic_ne_zero_lem_632.1.2} + 1) =
        card Kv * (D * (129 * card J + 256 * a)) := by
      rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, smul_eq_mul]
      rw [← mul_sum, Fintype.sum_prod_type]; simp only [s0, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    have val_fld_588 : 1 ≤ 2 ^ i * a := Nat.one_le_iff_ne_zero.2 (by positivity)
    have ha' : a ≤ 2 ^ i * a := Nat.le_mul_of_pos_left _ (by positivity)
    rw [s1, s2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [hT, hD]
    nlinarith [Nat.mul_le_mul_right (i * k) matrix_eq_zero_lem_168, Nat.mul_le_mul_right i matrix_eq_zero_lem_168, Nat.mul_le_mul_right k
        matrix_eq_zero_lem_168,
      Nat.mul_le_mul_right (card Kv * i) matrix_eq_zero_lem_168, Nat.mul_le_mul_right (card Kv) matrix_eq_zero_lem_168,
          Nat.mul_le_mul_right (i * k) ha',
      Nat.mul_le_mul_right i ha', Nat.mul_le_mul_right k ha', Nat.mul_le_mul_right (card Kv * i)
          ha',
      Nat.mul_le_mul_right (card Kv) ha', Nat.mul_le_mul_right i val_fld_588, Nat.mul_le_mul_right k val_fld_588]

end
end PlacedTensorLiouville.PlaquetteModels
