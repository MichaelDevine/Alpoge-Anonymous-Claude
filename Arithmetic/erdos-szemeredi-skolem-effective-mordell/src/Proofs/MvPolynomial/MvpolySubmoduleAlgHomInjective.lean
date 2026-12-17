import Proofs.MvPolynomial.MvpolyDetLinearMap2
import Proofs.WittVector.WittMvpolyFinrankLt

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem aux_injective_lem_373 {d n : ℕ} (l : Fin d) : Function.Injective (aux_sym_6013 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have h_step_34372 : j = j' := congrArg (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.2) h
  subst h_step_34372
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem aux_eq_lem_9674 {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : aux_sym_87 (auxDef_2553 1 n)) :
    aux_sym_8248 p (mapDomain (aux_sym_6013 l) J) l' = if l' = l then aux_sym_8248 p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [aux_sym_8248]
  | add J J' aux_sym_5952 hJ' =>
    rw [mapDomain_add]
    simp only [aux_sym_8248, map_add] at aux_sym_5952 hJ' ⊢
    rw [aux_sym_5952, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, aux_sym_8248, aux_sym_8248, Finsupp.weight_single, Finsupp.weight_single]
    have aux_sym_6589 : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [aux_sym_6013, h, aux_sym_6589]
    · simp [aux_sym_6013, h, Ne.symm h]

private theorem aux_eq_zero_lem_1050 {d n : ℕ} (p : ℕ) (l : Fin d) (b : aux_sym_87 (auxDef_2553 d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : aux_sym_8248 p b l = 0 := by
  rw [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v aux_sym_6589 => by simp [hb v aux_sym_6589]

private theorem sum_eq_of_prime_lem {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : aux_sym_87 (auxDef_2553 d n)) :
    aux_sym_377 p 1 a = ∑ l, (aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [sum_eq_lem_677]
  simp

theorem aux_lem_20967 : auxDef_4284 := by
  intro aux_sym_6077 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ h_step_27836
  by_contra h_step_17208
  have aux_sym_8921 : ∀ (z : Fin d → ℤ) a, a ∈ (aux_sym_79 _ K (wittDef_21 p K z) Q).support → aux_sym_377 p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := aux_lem_22578 ha
    refine le_trans ?_ (aux_sym_6919.1 hQ q hq)
    rw [sum_eq_of_prime_lem, sum_eq_of_prime_lem]
    gcongr with l
    exact_mod_cast hle l
  have h_step_47542 : ∀ (x y : aux_sym_87 (auxDef_2553 d n)) l, aux_sym_8248 p (x + y) l = aux_sym_8248 p x l + aux_sym_8248 p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ aux_sym_9927 d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (aux_sym_79 _ K (wittDef_21 p K z) Q).support,
        ∀ l ∈ S, (aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : wittDef_21 p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [wittDef_21]
      rw [h0, aux_eq_lem_9178, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 h_step_17208
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, h_step_31160, h_step_18726, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := aux_sym_79 _ K (wittDef_21 p K z) Q with hP
      set b : aux_sym_87 (auxDef_2553 d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : aux_sym_87 (auxDef_2553 1 n) := a.comapDomain (aux_sym_6013 l) (aux_injective_lem_373 l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v aux_sym_6589 => by
        rw [hb, Finsupp.support_filter] at aux_sym_6589
        exact (Finset.mem_filter.1 aux_sym_6589).2
      have hab : a = b + mapDomain (aux_sym_6013 l) I := by
        ext v
        by_cases aux_sym_6589 : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (aux_sym_6013 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext aux_sym_6589.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.1 ≠ l) a (not_not.2 aux_sym_6589),
            zero_add, mapDomain_apply_of_injective (aux_injective_lem_373 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.1 ≠ l) a aux_sym_6589,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact aux_sym_6589 (congrArg (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.1) hw).symm
      obtain ⟨c, hc, aux_sym_6778⟩ := aux_sym_6077 p K d n l b hbl
      have h_step_3082 : ∀ J : aux_sym_87 (auxDef_2553 1 n), aux_sym_8248 p (mapDomain (aux_sym_6013 l) J) l = aux_sym_8248 p J 0 := fun J => by
        rw [aux_eq_lem_9674]
        simp
      have h_step_97 : ∀ (J : aux_sym_87 (auxDef_2553 1 n)) (l' : Fin d), l' ≠ l → aux_sym_8248 p (mapDomain (aux_sym_6013 l) J) l' = 0 :=
        fun J l' h => by
          rw [aux_eq_lem_9674]
          simp [h]
      have h_step_48520 : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ submoduleDef_45 p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine aux_sym_6919.2 fun J aux_sym_5952 => ?_
        have hJ' : b + mapDomain (aux_sym_6013 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 aux_sym_5952
        have h1 := aux_sym_8921 z _ hJ'
        rw [sum_eq_of_prime_lem] at h1
        rw [sum_eq_of_prime_lem, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (aux_sym_8248 p (b + mapDomain (aux_sym_6013 l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [h_step_47542, aux_eq_zero_lem_1050 p l b hbl, h_step_3082, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : aux_sym_9927 1 n (d * M) = aux_sym_9927 d n M := by
        simp only [aux_sym_9927]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_9927 1 n (d * M)) ∧
          c P ∉ submoduleComapDef _ K (wittDef_21 p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact h_step_48520 (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have h_step_2164 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h_step_2164, submoduleComapDef, Submodule.mem_comap, AlgHom.toLinearMap_apply, aux_iff_lem_549, ← aux_sym_6778] at hnot
      push Not at hnot
      obtain ⟨J, aux_sym_5952, h_step_39870⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (aux_sym_6013 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases aux_sym_5033 : i = l
        · rw [aux_sym_5033, Pi.add_apply, Pi.single_eq_same, h_step_18726 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne aux_sym_5033, add_zero]
          exact h_step_31160 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, h_step_18726 i hi.2]
      · have e : wittDef_21 p K (z + Pi.single l (ω 0)) = wittDef_21 p K (Pi.single l (ω 0)) + wittDef_21 p K z := by
          funext i
          simp [wittDef_21, add_comm]
        rw [e, aux_eq_lem_2881, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 aux_sym_5952
      · rw [h_step_47542]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, aux_eq_zero_lem_1050 p l b hbl, zero_add, h_step_3082]
          rw [sum_eq_of_prime_lem, Fin.sum_univ_one] at h_step_39870
          exact h_step_39870
        · have aux_sym_8036 : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => aux_sym_8248 p x l') hab
          simp only [h_step_47542, h_step_97 _ l' aux_sym_8036, add_zero] at e
          rw [h_step_97 _ l' aux_sym_8036, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, h_step_31160, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < aux_sym_377 p 1 a := aux_iff_lem_549.1 (h_step_27836 z h_step_31160) a ha
  rw [sum_eq_of_prime_lem] at h2
  have h3 : ∑ l, (aux_sym_8248 p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end aux_sym_5167.aux_sym_9444
