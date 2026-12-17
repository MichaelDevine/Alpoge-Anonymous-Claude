import Mathlib
import Proofs.Matrix.MatrixDetTrace32
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_3340
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {G g r : ℕ}

theorem aux_sym_94 {S : AuxNs4330 r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : AuxNs4330 r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem eq_of_complex_lem_133 (c : ℂ) : sym (aux_sym_1184 (aux_sym_161 g (1 : aux_sym_3628 r))) = aux_sym_161 g 1 ∧ c • aux_sym_161 g (1 : aux_sym_3628 r) = aux_sym_161 g (c • 1) := by
  constructor
  · exact aux_eq_lem_13595 ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [aux_sym_161, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (aux_sym_9946 : auxDef_13014) {β : ℂ → complexDef_360 (g + r)} (hβ : AnalyticOnNhd ℂ β AuxNs14) (hm : ∀ u ∈ AuxNs14, sym (β u) ∈ aux_sym_10858 g r) {C : ℝ}
    (hC : ∀ u ∈ AuxNs14, ∀ i j, |(aux_sym_9323 (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : complexDef_360 (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) AuxNs14 ∧ ∀ u ∈ AuxNs14, β u + (N * (u + I)) • w ∈ aux_sym_7103 (g + r) ∧
        aux_sym_358 (sym (β u + (N * (u + I)) • w)) = aux_sym_358 (sym (β u)) ∧ aux_sym_4028 (sym (β u + (N * (u + I)) • w)) = aux_sym_4028 (sym (β u)) := by
  refine ⟨r * C + 1, aux_sym_1184 (aux_sym_161 g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (aux_sym_9946 g r).1 _ (hm u hu)
  rw [aux_sym_7103, Set.mem_setOf_eq, aux_eq_lem_14727, (eq_of_complex_lem_133 0).1, (eq_of_complex_lem_133 _).2, a2]
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := (aux_sym_9946 g r).2.1 _ (hm u hu).2 (aux_sym_4028 (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((aux_sym_9946 g r).1 _ aux_sym_8407).2.2.1.2 ?_, aux_sym_6691, aux_sym_5404⟩
  have h0 : 0 < u.im := hu
  rw [aux_sym_9087]
  convert aux_sym_94 (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem aux_le_lem_2907 {u : ℂ} (hu : u ∈ AuxNs14) : 0 ≤ aux_sym_10288 u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem aux_eq_lem_1571 {a a' : AuxNs196 g ℚ} {b b' : aux_sym_8656 g r ℚ} {c c' : AuxNs4330 r ℚ} (h : aux_sym_175 a b c = aux_sym_175 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (aux_sym_7858 g r) (aux_sym_7858 g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem aux_lem_19593 (p q : aux_sym_8656 g r ℝ) : (aux_sym_6869 p q).IsSymm := by
  unfold Matrix.IsSymm aux_sym_6869
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem aux_lem_28444 : auxDef_2999 := by
  intro aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_4350 aux_sym_3657 pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : aux_sym_5458 g) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ), γ₀.1 = aux_sym_8626 γ.1.1 ∧ c.IsSymm ∧
      aux_sym_345 γ.1.1 = aux_sym_175 (aux_sym_2041 ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (aux_sym_1112 g r).2.2.1 γ.1 (H.aux_sym_5410 _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(aux_eq_lem_1571 (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 aux_sym_7858 using ex
  have sp : ∀ γ : aux_sym_5458 g, aux_sym_2041 ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((aux_sym_1247 g).2.1 γ).1
  have mu := fun γ δ : Γ => aux_eq_lem_1571 ((aux_sym_7858 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (aux_sym_7858 γ) (aux_sym_7858 δ)).trans ((((aux_sym_1112 g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : complexDef_360 (g + r), sym (aux_sym_1184 (aux_sym_358 (sym y))) = aux_sym_358 (sym y) := fun y => aux_eq_lem_13595 (aux_lem_3243 y)
  have law : ∀ γ : Γ, ∀ p ∈ S, aux_sym_358 (sym (auxDef_2809 γ.1 p.2.1)) = aux_sym_47 (π γ).1 (aux_sym_358 (sym p.2.1)) ∧
      aux_sym_4028 (sym (auxDef_2809 γ.1 p.2.1)) = aux_sym_2041 ℝ (π γ) * aux_sym_4028 (sym p.2.1) + aux_sym_4062 (b γ) ∧ aux_sym_9323 (sym (auxDef_2809 γ.1 p.2.1)) = aux_sym_9323 (sym p.2.1) +
        aux_sym_267 (aux_sym_4062 (c γ) + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b γ)) (aux_sym_2041 ℝ (π γ) * aux_sym_4028 (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (aux_sym_9946 g r).1 _ hm
    have a2 := ((aux_sym_9946 g r).2.1 (aux_sym_358 _) hm.2 (aux_sym_4028 (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← aux_sym_7858, show toR (aux_sym_2041 ℚ (π γ)) = aux_sym_2041 ℝ (π γ) by ext i j; simp [toR, aux_sym_2041]] at a2
    rw [((aux_sym_4350 _ _).2 _ ((H.aux_sym_5928.mem p hp).2 _ γ.2)).2.1, (aux_sym_1247 _).1, a2, (aux_sym_1247 g).1]
    obtain ⟨-, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := (aux_sym_9946 g r).2.1 _ (((aux_sym_1247 g).2.2.2 _ (sp (π γ))).2 (aux_sym_358 _) hm.2).1
      (aux_sym_2041 ℝ (π γ) * aux_sym_4028 (sym p.2.1) + aux_sym_4062 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((aux_lem_19593 (aux_sym_4062 (b γ)) (aux_sym_2041 ℝ (π γ) * aux_sym_4028 (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨aux_sym_6691, aux_sym_5404, aux_sym_9087⟩
  refine ⟨{ pr := fun y => aux_sym_1184 (aux_sym_358 (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            aux_sym_5420 := fun p hp => ⟨complex_analytic_lem_19 _, show sym _ ∈ aux_sym_5808 g from (hc _).symm ▸ (H.mem p hp).2⟩
            aux_sym_2144 := fun γ p hp => congrArg aux_sym_1184 ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => aux_sym_4028 (sym y)
            s₁ := fun y => (aux_sym_9323 (sym y)).map re
            s₂ := fun y => (aux_sym_9323 (sym y)).map im
            b := b
            c := c
            aux_sym_7843 := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            aux_sym_6938 := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, aux_sym_7858 γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have aux_sym_6438 := ((aux_sym_9946 g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, aux_sym_6438.map re, aux_sym_6438.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, aux_sym_267, Matrix.add_apply (aux_sym_9323 _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [aux_sym_10930, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.aux_sym_6938 β hβ
    obtain ⟨N, w, a1, a2⟩ := shift aux_sym_9946 (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.aux_sym_5420 u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := aux_sym_3657 _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [aux_sym_774, aux_sym_10930, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (aux_le_lem_2907 hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end aux_sym_2832.aux_sym_5475.aux_sym_3340
