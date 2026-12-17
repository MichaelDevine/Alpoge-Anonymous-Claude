import Proofs.Integration.IntegralNumberFieldPlace
import Proofs.NumberField.NumberFieldPlaceValuationIff4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace AuxNs6400

theorem aux_lem_504 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → aux_sym_7787)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_6589 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem aux_lem_5778 {s : ℕ} (b u : Fin s → aux_sym_7787) (c : aux_sym_7787) (π : Fin s × Fin s) :
    aux_sym_326 b (fun i => c * u i) π = c * aux_sym_326 b u π := by
  unfold aux_sym_326; ring

theorem aux_eq_lem_11937 {K : Type} [Field K] [Algebra aux_sym_7787 K] (X : Frame aux_sym_7787 K) {s : ℕ} (b u : Fin s → aux_sym_7787) (c : aux_sym_7787)
    (η : K) : aux_sym_352 X b (fun i => c * u i) η = c * aux_sym_352 X b u η := by
  unfold aux_sym_352; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem aux_decl_391 {s : ℕ} (v : AbsoluteValue aux_sym_7787 ℝ) (b : Fin s → aux_sym_7787) (hb : Function.Injective b) (w : Fin s → aux_sym_7787)
    (p : aux_sym_7787) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (aux_sym_326 b w (i, j) - aux_sym_326 b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (aux_sym_326 b (fun t => p * w t) (i, j) - aux_sym_326 b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [aux_lem_5778, aux_lem_5778, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end AuxNs6400

theorem aux_lem_4205 : AuxNs6400 := by
  intro V hPL h_step_33053 aux_sym_7773 hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u h_step_44861 G q v β l hP hM hn₀ hn₁ hA aux_sym_6589 hq hlq h_step_44704 hG
  have h_step_35148 : ∀ x, v x = (β x : ℝ) := fun x => congrFun aux_sym_6589 x
  have hna : IsNonarchimedean v := hA.1
  have aux_sym_10764 : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have h_step_6006 : β (up q) < 1 := by
    have := (hA.aux_lem_166 q).2 hlq
    rw [h_step_35148] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have aux_sym_5293 : P.π l ≠ 0 := fun h => by
    have := P.aux_sym_233 l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero aux_sym_5293 hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have aux_sym_7774 := hM.fin v hna (P.p l) (P.prime l) (hA.aux_lt_lem_25 (P.lt l))
  have h_step_54536 := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero aux_sym_7774
  have hsub : ∀ φ ∈ aux_decl_334 v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ aux_sym_7356 (aux_decl_53 β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact aux_sym_7773 K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ h_step_6006 hG φ (by rw [← aux_sym_6589]; exact hφ)
  refine ⟨aux_sym_10764, fun w hw => ?_, fun η' aux_sym_600 a => ?_⟩
  · rw [aux_sym_6589]; exact hG.aux_sym_3679 w hw
  · rw [Real.exp_log hB]
    have h_step_29774 := (hsub _ aux_sym_600).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA h_step_44704 η' aux_sym_600
    obtain ⟨ξ, hξ⟩ := (V.aux_sym_5589 aux_sym_7787 K X s b hP.branch).1 (u a)
    rw [← hξ _ h_step_29774, map_sum]
    refine AuxNs6400.aux_lem_504 v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨h_step_2433, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ h_step_2433]
    obtain ⟨d, hd⟩ := h_step_33053 F K n C X s N b (u a) hP (fun γ i j h => hM.aux_sym_2144 γ i j h a) (q' i) h_step_2433 (hq' i).1.2
    have hlt := V.aux_sym_1841 aux_sym_7787 K X s b hP.branch β (q' i) h_step_2433 (fun t => ((P.p l : ℕ) : aux_sym_7787) * u a t) hgs
      (fun π => by
        rw [AuxNs6400.aux_lem_5778]
        have := h_step_54536.2 a π
        rw [h_step_35148] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := AuxNs6400.aux_decl_391 v b hP.points.inj (u a) _ (aux_sym_7774.ratio a) i' j l'
          (by rw [h_step_35148, h_step_35148]; exact_mod_cast h)
        rw [h_step_35148] at this; exact_mod_cast this)
    rw [AuxNs6400.aux_eq_lem_11937, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : aux_sym_7787) * up d) < 1 := by rw [h_step_35148]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : aux_sym_7787) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have aux_sym_1538 : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.aux_sym_85 _ _).2 (P.top l _ ((hA.aux_lem_166 _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 aux_sym_1538 (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end aux_sym_5167.AuxNs6225.AuxNs9
