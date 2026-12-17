module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial

namespace MvpolyPolyNs59

noncomputable def algHomDef_163 : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

theorem aux_eq_lem_16192 : aux_sym_3472 algHomDef_163 = Prod.swap := by
  funext z
  simp [aux_sym_3472, algHomDef_163, ev]
  rfl

theorem mvpoly_eq_lem_124 (f : aux_sym_3199) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h : rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
    rw [rename_rename]
    convert rename_id_apply f using 3
    funext i
    simp
  calc f.totalDegree = _ := by rw [h]
    _ ≤ _ := totalDegree_rename_le _ _

theorem aux_eq_lem_8287 (f : aux_sym_3199) :
    (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at h

theorem aux_lem_3867 {f : aux_sym_3199} {S T : Set (ℚ × ℚ)} (h : S ⊆ T) : AuxNs1162 f T → AuxNs1162 f S := by
  rintro ⟨M, b, hM, hb⟩
  exact ⟨M, b, hM, fun z hz => hb z (h hz)⟩

theorem aux_lem_8887 (hEven : auxDef_8096) {f : aux_sym_3199} {lam μ : ℚ} {a : ℝ}
    {S : Set (ℚ × ℚ)} (hf : AuxNs103 f lam μ) (aux_sym_6910 : 0 < lam) (ha : 0 < a) (hk : aux_sym_199 f lam μ a = 1)
    (hS : AuxNs3832 (auxDef_6577 lam a) (· ⊆ S)) : ¬ AuxNs1162 f S := by
  obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
  intro hB
  have h := hEven f lam μ a κ c hf aux_sym_6910 ha hκ hc (aux_lem_3867 hsub hB)
  rw [hk] at h
  exact Nat.not_even_one h

theorem aux_lem_3454 (hT : auxDef_181) {f : aux_sym_3199} {S : Set (ℚ × ℚ)}
    (h : AuxNs5216 (rename (Equiv.swap (0 : Fin 2) 1) f) (Prod.swap ⁻¹' S)) : AuxNs5216 f S := by
  have hp := aux_eq_lem_16192
  have h' := (hT algHomDef_163 f S (by rw [hp]; rfl)).2.2.2.2.2.1
  rw [hp] at h'
  exact h' h

theorem aux_lem_23183 (hT : auxDef_181) {f : aux_sym_3199} {T : Set (ℚ × ℚ)}
    (h : auxDef_10555 (rename (Equiv.swap (0 : Fin 2) 1) f) T) : auxDef_10555 f (Prod.swap ⁻¹' T) := by
  have hp := aux_eq_lem_16192
  have h' := (hT algHomDef_163 f T (by rw [hp]; rfl)).2.2.2.2.2.2
  rw [hp, Set.image_swap_eq_preimage_swap] at h'
  exact h' (fun z => ⟨z.swap, rfl⟩) h

theorem of_mvpoly_lem_417 (h_step_5485 : mvpolyDef_261) {f : aux_sym_3199} {n : ℕ} {μ r : ℚ} {S : Set (ℚ × ℚ)}
    (hf : AuxNs103 f n μ) (hn : (0 : ℚ) < n) (hS : AuxNs3832 (auxDef_6577 n (r : ℝ)) (· ⊆ S))
    (h3 : 3 ≤ f.totalDegree) (aux_sym_6910 : (n : ℚ) ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (IH : ∀ g : aux_sym_3199, AuxNs103 g n μ → (aux_decl_391 g n μ).natTrailingDegree = aux_sym_199 f n μ r → mvpolyDef_256 g n) :
    AuxNs3832 (auxDef_6577 n (r : ℝ)) (auxDef_10555 f) ∨ AuxNs5216 f S := by
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn
  refine h_step_5485 f n μ r S hf hn1 hS h3 ?_ IH
  rcases aux_sym_6910 with h | h
  · exact Or.inl (le_antisymm (by exact_mod_cast h) hn1)
  · exact Or.inr h

theorem of_mvpoly_poly_lem_86 (h_step_4500 : auxDef_6153) (hT : auxDef_181) (h_step_5485 : mvpolyDef_261) (hSM : auxDef_1494)
    (hST : auxDef_4371) (hRS : polyDef_90) {f : aux_sym_3199} {q : ℕ} {μ r : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)}
    (hq : 2 ≤ q) (hr : a ^ q = r) (hf : AuxNs103 f (1 / q) μ) (ha : 0 < a)
    (hk : 1 ≤ aux_sym_199 f (1 / q) μ a) (hS : AuxNs3832 (auxDef_6577 (1 / q) a) (· ⊆ S)) (h3 : 3 ≤ f.totalDegree)
    (h2 : 2 ≤ f.degreeOf 1)
    (IH : ∀ (g : aux_sym_3199) (n : ℕ) (ν : ℚ), AuxNs103 g n ν → 1 ≤ n →
      (aux_decl_391 g n ν).natTrailingDegree = aux_sym_199 f (1 / q) μ a →
      ((n : ℚ) = 1 / q ∨ aux_sym_199 f (1 / q) μ a < (aux_decl_391 f (1 / q) μ).natDegree) → mvpolyDef_256 g n) :
    AuxNs3832 (auxDef_6577 (1 / q) a) (auxDef_10555 f) ∨ AuxNs5216 f S := by
  have aux_sym_2439 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have aux_sym_6910 : (0 : ℚ) < 1 / q := by positivity
  have hinv : (1 : ℚ) / (1 / q) = q := one_div_one_div _
  have aux_sym_4200 : (1 / (((1 : ℚ) / q : ℚ) : ℝ)) = q := by push_cast; exact one_div_one_div _
  have aux_sym_5102 : a ^ (-(q : ℝ)) = ((r⁻¹ : ℚ) : ℝ) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, hr, Rat.cast_inv]
  have h_step_54435 : (0 : ℝ) < ((r⁻¹ : ℚ) : ℝ) := by rw [← aux_sym_5102]; positivity
  have h_step_14939 : ((r⁻¹ : ℚ) : ℝ) ^ (-(1 / ((q : ℚ) : ℝ))) = a := by
    rw [← aux_sym_5102, ← Real.rpow_mul ha.le, Rat.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show -(q : ℝ) * -(1 / (q : ℝ)) = 1 by field_simp, Real.rpow_one]
  obtain ⟨h_step_32622, h_step_17254⟩ := hSM f (1 / q) μ a hf aux_sym_6910 ha
  rw [hinv] at h_step_32622 h_step_17254
  rw [aux_sym_4200, aux_sym_5102] at h_step_17254
  have hlt : aux_sym_199 f (1 / q) μ a < (aux_decl_391 f (1 / q) μ).natDegree := by
    have h := hRS f q μ a hf (by omega) ha
    calc aux_sym_199 f (1 / q) μ a < 2 * aux_sym_199 f (1 / q) μ a := by omega
      _ ≤ q * aux_sym_199 f (1 / q) μ a := Nat.mul_le_mul_right _ hq
      _ ≤ _ := h
  have hS' : AuxNs3832 (auxDef_6577 q ((r⁻¹ : ℚ) : ℝ)) (· ⊆ Prod.swap ⁻¹' S) := by
    obtain ⟨κ, c, hκ, hc, hsub⟩ := hS
    obtain ⟨κ', c', hκ', hc', h_step_6494⟩ := hST q _ κ c aux_sym_2439 h_step_54435 hκ
    rw [h_step_14939] at h_step_6494
    exact ⟨κ', c', hκ', hc', h_step_6494.trans (Set.preimage_mono hsub)⟩
  have h_step_54981 : 3 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).totalDegree := by
    rw [mvpoly_eq_lem_124]; exact h3
  have h2' : 2 ≤ (rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
    rw [aux_eq_lem_8287]; exact h2
  rcases h_step_5485 _ q _ r⁻¹ (Prod.swap ⁻¹' S) h_step_32622 (by omega) hS' h_step_54981 (Or.inr h2')
      (fun g hg ht => IH g q _ hg (by omega) (ht.trans h_step_17254) (Or.inr hlt)) with h | h
  · left
    obtain ⟨κ, c, hκ, hc, aux_sym_2720⟩ := h
    obtain ⟨κ', c', hκ', hc', hsub⟩ := hST (1 / q) a κ c aux_sym_6910 ha hκ
    rw [hinv, aux_sym_4200, aux_sym_5102] at hsub
    exact ⟨κ', c', hκ', hc', (h_step_4500 f).1 _ _ hsub (aux_lem_23183 hT aux_sym_2720)⟩
  · exact Or.inr (aux_lem_3454 hT h)

end MvpolyPolyNs59

open MvpolyPolyNs59 in
theorem aux_sym_817 : auxDef_4980 := by
  intro h_step_4500 hT hEven h_step_1296 h_step_5485 hSM hST hRS f lam μ a S hf aux_sym_6910 ha hk hS h3 h2 h_step_32984 IH
  by_cases hA : lam.den = 1 ∧ ∃ r : ℚ, a = r
  · obtain ⟨hden, r, rfl⟩ := hA
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, lam = n := by
      refine ⟨lam.num.toNat, ?_⟩
      have h1 := (Rat.den_eq_one_iff lam).mp hden
      have h2 : (lam.num.toNat : ℤ) = lam.num := Int.toNat_of_nonneg (Rat.num_pos.mpr aux_sym_6910).le
      rw [← Int.cast_natCast, h2, h1]
    exact of_mvpoly_lem_417 h_step_5485 hf aux_sym_6910 hS h3 h_step_32984
      (fun g hg ht => IH g n μ hg (Nat.cast_pos.mp aux_sym_6910) ht (Or.inl rfl))
  by_cases hB : lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r
  · obtain ⟨hnum, r, hr⟩ := hB
    have aux_sym_5010 : 2 ≤ lam.den := by
      by_contra hlt
      have h1 : lam.den = 1 := by have := lam.den_pos; omega
      exact hA ⟨h1, r, by rw [h1, pow_one] at hr; exact hr⟩
    have hlq : lam = 1 / (lam.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den lam]
      rw [hnum, Int.cast_one]
    generalize lam.den = q at aux_sym_5010 hr hlq
    subst hlq
    exact of_mvpoly_poly_lem_86 h_step_4500 hT h_step_5485 hSM hST hRS aux_sym_5010 hr hf ha hk hS h3 h2 IH
  rcases h_step_1296 f lam μ a hf aux_sym_6910 ha hk hA hB with h | h | ⟨hq, h1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hq, aux_lem_8887 hEven hf aux_sym_6910 ha h1 hS⟩))

end aux_sym_5167.AuxNs288.AuxNs4518
