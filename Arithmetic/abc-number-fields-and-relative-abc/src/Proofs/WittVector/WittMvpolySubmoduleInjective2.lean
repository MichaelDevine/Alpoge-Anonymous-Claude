import Proofs.MvPolynomial.MvpolyDetLinearMap4
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2
import Proofs.WittVector.WittMvpolyMatrix86

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem aux_injective_lem_373 {d n : ℕ} (l : Fin d) :
    Function.Injective (aux_sym_6013 (n := n) l) := by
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
  have h_step_47542 : ∀ (x y : aux_sym_87 (auxDef_2553 d n)) l, aux_sym_8248 p (x + y) l = aux_sym_8248 p x l + aux_sym_8248 p y l :=
      fun _ _ _ => map_add _ _ _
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
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.1 ≠ l) a (not_not.2 aux_sym_6589),
            zero_add, mapDomain_apply_of_injective (aux_injective_lem_373 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.1 ≠ l) a aux_sym_6589,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact aux_sym_6589 (congrArg (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.1) hw).symm
      obtain ⟨c, hc, aux_sym_6778⟩ := aux_sym_6077 p K d n l b hbl
      have h_step_3082 : ∀ J : aux_sym_87 (auxDef_2553 1 n), aux_sym_8248 p (mapDomain (aux_sym_6013 l) J) l = aux_sym_8248 p J 0 := fun J => by
        rw [aux_eq_lem_9674]
        simp
      have h_step_97 : ∀ (J : aux_sym_87 (auxDef_2553 1 n)) (l' : Fin d), l' ≠ l →
          aux_sym_8248 p (mapDomain (aux_sym_6013 l) J) l' = 0 :=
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

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_lem_31277 : auxDef_8127 := by
  intro h_step_27836 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_53136 hθ hN hQ hω z
  refine aux_iff_lem_394.2 fun I hI => ?_
  have aux_sym_8921 : D p K I Q ∈ submoduleDef_45 p dep K 1 N := aux_sym_6919.2 fun a ha =>
    (aux_sym_6919.1 (aux_mem_lem_2196 I hQ) a ha).trans (sub_le_self _ (aux_le_lem_931 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_9927 d n M) →
      D p K I Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => aux_iff_lem_549.2 fun a ha => by
    have h1 := aux_iff_lem_549.1 (aux_mem_lem_270 I (hω ω h)) a ha
    have h2 : aux_sym_377 p (aux_sym_5845 T) a ≤ aux_sym_377 p 1 a :=
        aux_lem_31732 (fun l => by unfold aux_sym_5845; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (AuxNs4345.aux_sym_6817 p n K dep Ξ) (D p K I Q) ∈ submoduleDef_45 p (auxDef_2553 d n) K 1 (M * θ) :=
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (AuxNs4345.mem_of_mvpoly_lem_35 hn h_step_53136 aux_sym_8921) a ha).trans hN
  have h0 := h_step_27836 d n M p hp K θ _ hθ hsub fun ω h => AuxNs4345.mem_of_eval_lem hn ω (hind ω h)
  rw [← AuxNs4345.eval_lem_8 hn z, h0, map_zero]

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem card_eq_lem_148 (r n : ℕ) : Fintype.card (aux_sym_384 (auxDef_2553 r n)) = r * n := by
  let e : aux_sym_384 (auxDef_2553 r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem aux_eq_lem_12504 (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : aux_sym_87 (auxDef_2553 r (m + 1))) :
    (weight (fun v : aux_sym_384 (auxDef_2553 r (m + 1)) => p ^ v.1.2) a : ℝ) = aux_sym_377 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, aux_sym_3308, Pi.one_apply, one_mul, auxDef_2553]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem aux_lem_1415 : auxDef_12985 := by
  intro aux_sym_1389 aux_sym_484 low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_step_3007
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_step_2030 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold aux_decl_936
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h_step_12739 : Q ∈ submoduleDef_45 p _ K 1 (N : ℕ) := aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hγ a ha).le.trans h_step_3007
  obtain ⟨ρ, R, hρ, h_step_12408, hRs, h_step_45480, h_step_31068⟩ :=
    aux_sym_1389 p K r m Q N 1 (N + 1) hQ h_step_12739 Nat.one_pos hN (by rw [mul_one]) h_step_2030
  set w : aux_sym_384 (auxDef_2553 r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_step_38055 : AuxNs4017 w R (c * ρ) := by
    intro a ha
    have h1 := aux_sym_6919.1 h_step_31068 a ha
    have h2 := aux_eq_lem_12504 p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, h_step_41509, h_step_22058, h_step_48072, h_step_4985⟩ := aux_sym_484 p (aux_sym_384 (auxDef_2553 r (m + 1))) K w _ _ R ρ c hρ h_step_12408 hRs h_step_45480 h_step_38055
  have h_step_53182 : ∀ a ∈ G.support, aux_sym_377 p 1 a ≤ aux_decl_936 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (aux_sym_384 (auxDef_2553 r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_step_4985 a ha)
    rw [aux_eq_lem_12504 p a, card_eq_lem_148, hc] at h1
    unfold aux_decl_936
    push_cast at h1 ⊢
    have h2 : aux_sym_377 p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 h_step_41509
  set G' := aux_sym_9444.comp p _ K (aux_sym_377 p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if aux_sym_377 p 1 a = aux_sym_377 p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', aux_sym_9444.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_step_20820 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_step_7921 : G' ∈ submoduleDef_85 p _ K 1 (aux_sym_377 p 1 a₀) := by
    refine aux_iff_lem_956.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_step_18300 : G' ∈ supported K {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_step_22058 ⊢
    intro v aux_sym_6589
    obtain ⟨d, hd, h_step_35170⟩ := (mem_vars_iff_mem_support v).1 aux_sym_6589
    exact h_step_22058 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_step_35170⟩)
  have h_step_20798 : G' ∈ aux_sym_7393 p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := aux_sym_9444.submodule_lem_16 (δ := aux_sym_377 p 1 a₀) hγ h_step_48072 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (aux_sym_7393 p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (aux_sym_9444.aux_sym_6734 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h_step_36098⟩ := low p K r m G' (aux_sym_377 p 1 a₀) h_step_20820 h_step_18300 h_step_7921
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h_step_53182 a₀ ha₀)
  · rw [h_step_36098]
    refine aux_sym_9444.aux_le_lem_5763 ?_ Q (aux_sym_9444.aux_mem_lem_2395 h_step_20798 I)
    push_cast
    linarith

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

section aux_sym_1286
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def aux_sym_1286 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_eq_lem_146 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (aux_sym_1286 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [aux_sym_1286, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem aux_sym_1744 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    aux_sym_1286 ℓ (F + G) = aux_sym_1286 ℓ F + aux_sym_1286 ℓ G := by
  ext b
  simp [coeff_eq_lem_146]

private theorem eq_of_linear_map_lem_53 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    aux_sym_1286 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_eq_lem_146, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem alg_hom_eq_of_mvpoly_linear_map_lem_3 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    aux_sym_1286 ℓ (map (algebraMap K L) F * G) = F * aux_sym_1286 ℓ G := by
  classical
  ext b
  rw [coeff_eq_lem_146, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_eq_lem_146, ← Algebra.smul_def, map_smul, smul_eq_mul]

end aux_sym_1286

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem aux_lem_7092 (R : Type) [Field R] (c : R) : aux_sym_2528 p dep R (C c) = C c := by
  rw [aux_sym_2528, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem alg_hom_coeff_eq_lem_5 (l : ι) :
    map (algebraMap K L) ((aux_sym_3790 p dep K l).coeff 0) = (aux_sym_3790 p dep L l).coeff 0 := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem alg_hom_eq_of_mvpoly_lem_2 (g : MvPolynomial ι K) :
    map (algebraMap K L) (aux_sym_2528 p dep K g) = aux_sym_2528 p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [aux_sym_2528, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [aux_sym_2528, aeval_X, map_pow, alg_hom_coeff_eq_lem_5]

omit [Fact p.Prime] in
private theorem eq_of_mvpoly_linear_map_lem_4 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    aux_sym_1286 ℓ (aux_sym_2528 p dep L h) = aux_sym_2528 p dep K (aux_sym_1286 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [eq_of_linear_map_lem_53, e L c, e K (ℓ c), map_mul, map_mul, aux_lem_7092, aux_lem_7092]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← alg_hom_eq_of_mvpoly_lem_2, mul_comm, alg_hom_eq_of_mvpoly_linear_map_lem_3, ← monomial_zero', eq_of_linear_map_lem_53,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, aux_sym_1744, hf, hg, aux_sym_1744, map_add]

private theorem mem_of_linear_map_alg_hom_lem (ℓ : L →ₗ[K] K) {c : ℝ} {Q : AuxStruct4 K dep} {x : AuxStruct4 L dep}
    (hx : x ∈ aux_sym_7393 p c (map (algebraMap K L) Q)) : aux_sym_1286 ℓ x ∈ aux_sym_7393 p c Q := by
  suffices h : ∀ G : AuxStruct4 L dep, aux_sym_1286 ℓ (G * x) ∈ aux_sym_7393 p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [aux_lem_10795, mul_comm, alg_hom_eq_of_mvpoly_linear_map_lem_3]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show aux_sym_1286 ℓ (0 : AuxStruct4 L dep) = 0 by ext b; simp [coeff_eq_lem_146]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, aux_sym_1744]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem aux_lem_32418 : auxDef_11722 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_step_3007
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleDef_85 p _ L 1 γ := by
    rw [submoduleDef_85, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_step_3007
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨aux_sym_1286 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_eq_lem_146, e]
    rfl
  · rw [coeff_eq_lem_146, e, map_zero]
  · rw [← eq_of_mvpoly_linear_map_lem_4]
    exact mem_of_linear_map_alg_hom_lem ℓ hmem

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp aux_sym_4249.AuxNs4096.aux_sym_9450
noncomputable section
namespace aux_sym_5167.aux_sym_9444

theorem aux_lem_5796 : auxDef_13185 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := aux_ne_zero_lem_226 hP hP0
  have h_step_3007 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := aux_sym_6919.1 (aux_le_lem_4791 h1) a ha
    rw [aux_iff_lem_956.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_step_3007
  refine ⟨h, δ, aux_sym_8602, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_le_lem_8 hγ (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := aux_mem_lem_893 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end aux_sym_5167.aux_sym_9444

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

theorem aux_lem_23797 : auxDef_13142 := by
  intro hc l
  have hpc : E.AuxNs306.primeDef_40 (E.AuxNs306.aux_sym_10311 + 2) (E.AuxNs306.auxDef_1065 l) l :=
    E.AuxNs306.aux_sym_8188.aux_lem_26480 _ _ _ (E.AuxNs306.aux_sym_8188.aux_lem_5853 2 3 _ _ _ (E.AuxNs306.aux_sym_8188.aux_decl_530 2 4 E.AuxNs306.aux_sym_10347 E.AuxNs306.aux_sym_6769
      (by norm_num [E.AuxNs306.aux_sym_10347]) (by norm_num [E.AuxNs306.aux_sym_10347, E.AuxNs306.aux_sym_6769]) l))
  refine hc (E.AuxNs306.aux_sym_10311 + 2) (E.AuxNs306.auxDef_1065 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end aux_sym_5167.aux_sym_9444

end

end
