import Proofs.NumberField.NumberFieldMatrixFinrankMem4
import Proofs.NumberField.NumberFieldFinrank18

set_option autoImplicit false
noncomputable section
namespace AuxNs893.L
open Matrix Complex aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_6662
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_638 aux_sym_7939 AuxStruct196 auxDef_6 aux_sym_10014 aux_sym_7848 aux_sym_9930)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def auxDef_6566 : Prop := auxDef_9514 7 fun g r _ 𝔲 D R => ∀ p ∈ aux_sym_10858 g r, ∀ d (t : ℝ), aux_sym_6599 (aux_sym_638 (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ aux_sym_3620.E 45 R ∧ ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p, aux_sym_2832.aux_sym_1601 (aux_decl_215 g 𝔲 ⊔ aux_sym_10014 ⊥ T) N
theorem aux_lem_21821 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (X : aux_sym_2594.Ext) (h0 : auxDef_6) (aux_sym_7426 : auxDef_9242) (lc : numberFieldFinrankDef_91) : auxDef_6566 := by
  classical
  intro g M lv r 𝔲 D R ⟨aux_sym_8806, hn, hα, sp⟩
  have hM : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  have hR : aux_sym_3620.aux_sym_6058 R := le_trans (Nat.le_add_left _ g) ((aux_sym_3620.aux_le_lem_6896 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans aux_sym_8806.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans aux_sym_8806.2
  have aux_sym_6736 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, aux_sym_4565⟩ := aux_sym_7288.aux_lem_5195 G l b
    (aux_sym_7426 g M ⟨lv.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, aux_sym_9096⟩ := aux_sym_6390.aux_lem_22248 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R aux_sym_8806
  have h_step_33566 := le_refl R
  have aux_sym_2622 := le_refl (aux_sym_3620.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, aux_sym_2158⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (aux_sym_3063 g r M)) +
    Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, aux_sym_10091, hc⟩ := ((((AuxNs6062.const C).mul AuxNs6062.aux_decl_6).pow (aux_sym_3620.E 40 R)).add (AuxNs6062.const R)).aux_sym_249 (c' := aux_sym_3620.E 45 R) (by
    rw [← aux_sym_2158, ← eB]; exact (aux_sym_3620.aux_sym_302 (k := 44) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))))
  have M0 := lv.1
  generalize aux_sym_3620.E 40 R = c₁ at lc hc
  generalize aux_sym_3620.E 45 R = c₂ at aux_sym_10091
  clear aux_sym_2622 be hR aux_sym_8806 lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, aux_sym_6157, ⟨s, cc, hs, x0, x1⟩, -⟩ := aux_sym_4565 p pm
  clear aux_sym_4565
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T aux_sym_6157.1)
  have t0 := (aux_sym_6339 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : aux_sym_3063 g r M → ℂ, ∀ k, aux_sym_2832.co M T k = aux_sym_2832.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, aux_sym_2832.co M T k = aux_sym_2832.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have aux_sym_5344 : ∀ i, aux_sym_2832.aux_sym_176 D.α (aux_sym_2832.co M T) i = aux_sym_2832.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [aux_sym_2832.aux_sym_176, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, AuxNs462.θ, ← aux_sym_6662.eq_of_complex_lem_200 ((D.sep p pm T aux_sym_6157.1).2 ⟨1, one_mem _, T, aux_sym_6157, (aux_sym_2832.aux_sym_324 T).symm⟩), aux_sym_638, aux_sym_5344, aux_sym_5344,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ aux_decl_106 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := aux_sym_6363 h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, aux_sym_3262, hβ⟩ := eq_zero_of_finset_lem_3 hs cc j
    obtain ⟨γ, f, aux_sym_6713, hf⟩ := D.gen T aux_sym_6157.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, aux_sym_3262⟩, ⟨aux_sym_3262.1.symm, fun S x => (aux_sym_3262.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, aux_sym_6438⟩ := prod_le_of_complex_sum_lem (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (aux_sym_9096 ι R A a x).2) aux_sym_6736
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (aux_sym_5344 i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => aux_sym_6713 k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at aux_sym_6438
    refine ⟨q, a1, a2, aux_sym_6438 ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [aux_sym_6438]
    refine (prod_of_complex_finset_lem h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [aux_eq_lem_15254 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((aux_sym_10306 h0 y _).trans hh) (aux_le_lem_4734 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, aux_sym_7216, aux_sym_2718⟩ := finrank_card_le_of_complex_lem k (x := fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (aux_sym_6091.aux_sym_5345.aux_eq_lem_1395 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := aux_sym_1319 K
  have hU : ∀ j, aux_decl_106 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (aux_lem_31490 h0 K (aux_sym_2718 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (aux_sym_2718 (some _)) (zpow_mem (aux_sym_2718 (some _)) _)⟩)
    ⟨aux_sym_6157.1, aux_sym_2718 none, fun i => by rw [aux_sym_638, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, aux_sym_6157, (aux_sym_7288.aux_mem_lem_2177 l (aux_lem_27832 ((aux_lem_7208 X D.symm).2 R sp)) _ N
    (aux_sym_7288.aux_le_lem_5655 l aux_sym_7288.aux_lem_21913 aux_sym_6157.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (aux_sym_6339 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) aux_sym_10091))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast aux_sym_7216.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have aux_sym_6438 := Finset.sum_le_card_nsmul Finset.univ (fun i : aux_sym_3063 g r M × aux_sym_3063 g r M => aux_decl_106 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (aux_lem_24192 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (aux_sym_2718 (some _))
      (zpow_mem (aux_sym_2718 (some _)) _)).trans (by
      have := aux_eq_lem_15254 h0 K (x := u i.2) (aux_sym_2718 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at aux_sym_6438
  rw [aux_sym_8026 h0]
  have aux_sym_6135 := aux_sym_6438.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 aux_sym_6135
  change _ + ∑ i : aux_sym_3063 g r M × aux_sym_3063 g r M, aux_decl_106 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end AuxNs893.L
