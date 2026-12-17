import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val NumberField
open scoped Classical NNReal

theorem det_of_matrix_lem_6 {E : Type} [Field E] [Algebra E aux_sym_7787] {r : ℕ} (A : Matrix (Fin r) (Fin r) aux_sym_7787)
    (h : ∀ i j, AuxStruct101 E (A i j)) : AuxStruct101 E A.det := by
  choose c hc using h
  refine ⟨(Matrix.of c).det, ?_⟩
  have hA : A = (algebraMap E aux_sym_7787).mapMatrix (Matrix.of c) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (hc i j).symm
  rw [hA, ← RingHom.map_det]

theorem aux_eq_lem_27 {v : AbsoluteValue aux_sym_7787 ℝ} (aux_sym_6589 : IsNonarchimedean v) {L N : ℕ} (h_step_48183 : L ≤ N)
    (h : v (N.factorial : aux_sym_7787) = 1) : v (L.factorial : aux_sym_7787) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_step_48183
  have h0 : v 0 ≤ v 1 := by simp
  have h1 : v (L.factorial : aux_sym_7787) ≤ 1 := aux_sym_6589.apply_natCast_le_one h0 (map_one v)
  have h2 : v (c : aux_sym_7787) ≤ 1 := aux_sym_6589.apply_natCast_le_one h0 (map_one v)
  have h3 : v (N.factorial : aux_sym_7787) = v (L.factorial : aux_sym_7787) * v (c : aux_sym_7787) := by
    rw [hc, Nat.cast_mul, map_mul]
  have h4 : 0 ≤ v (L.factorial : aux_sym_7787) := v.nonneg _
  nlinarith

theorem AuxNs1968 : auxDef_10773 := by
  intro h_step_22177 h_step_12801 h_step_51255 h_step_49745 h_step_4434 h_step_16556 E _ _ _ T S K _ _ _ D N f f₁ Z V y l hD h_step_48183 hf hV aux_sym_5944 hfE h_step_31908 hP hFs
  obtain ⟨hna, aux_sym_1264, aux_sym_9897, -, aux_sym_5417⟩ := h_step_4434 E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_25680 : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_54603 : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_step_8134 : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have h_step_53245 := (h_step_51255 aux_sym_7787 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.aux_sym_3124.2.1 hD.aux_sym_7090.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (h_step_51255 aux_sym_7787 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.aux_sym_3124.2.2 hD.aux_sym_7090.2.2 h_step_54603
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := h_step_12801 aux_sym_7787 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.aux_sym_3124.2.1 hD.aux_sym_7090.2.1 h_step_25680
  have h_step_42390 := h_step_12801 aux_sym_7787 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.aux_sym_3124.2.2 hD.aux_sym_7090.2.2 h_step_8134
  have hGf := h_step_16556 aux_sym_7787 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.aux_sym_3124.2.1 hD.aux_sym_7090.2.1 hmem
  have h_step_22403 := h_step_16556 aux_sym_7787 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.aux_sym_3124.2.2 hD.aux_sym_7090.2.2 h_step_54603
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.aux_sym_373.aux_sym_10069 v + l v ≤ -Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det) := by
    intro v aux_sym_6589
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_step_22177 aux_sym_7787 (Fin S.M') _ (aux_sym_5600 D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < detISupProdDef v (aux_sym_5600 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have aux_sym_6395 : 0 < v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det := v.pos h_step_53245.1
    have e : detISupProdDef v (aux_sym_5600 D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        detISupProdDef v ((aux_sym_5600 D.Q' f).submatrix id S.σ' * aux_sym_5600 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => detISupProdDef v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) h_step_53245.2.1
    have hg : iSupDef_4 v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold iSupDef_4
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.aux_sym_10069 v aux_sym_6589 Q.1 (fun j => (Q.2 j).1)
      calc det_aux v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * det_aux v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det *
        detISupProdDef v (aux_sym_5600 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos aux_sym_6395 hpos) hM
    rw [Real.log_mul aux_sym_6395.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.aux_sym_373.aux_sym_10069 v = Real.log (detISupProdDef v (aux_sym_5600 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have h_step_22465 : ∀ v : AbsoluteValue aux_sym_7787 ℝ, Real.log (iSupDef_4 v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det) + D.aux_sym_373.logDef_53 v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (h_step_42390.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_step_22177 aux_sym_7787 (Fin S.M₁) _ (aux_sym_5600 D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < detISupProdDef v (aux_sym_5600 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (h_step_42390.1 hD.basis.2.1) hwt
    have aux_sym_6395 : 0 < v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : detISupProdDef v (aux_sym_5600 D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        detISupProdDef v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁ * aux_sym_5600 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => detISupProdDef v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.aux_sym_373.logDef_53 v = Real.log (detISupProdDef v (aux_sym_5600 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [h_step_22403 v, e, hR.1, Real.log_mul aux_sym_6395.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have h_step_7159 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.aux_sym_373.aux_sym_4185 v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, θ, hθ, hc, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := aux_eq_lem_27 (hna w) h_step_48183 hN!
        obtain ⟨-, -, -, h4⟩ := h_step_49745 S aux_sym_7787 K D hD (T.fin w) (hna w) hL ν
        obtain ⟨hδ, h_step_23956⟩ := h4 θ hθ hc
        have e1 : (D.aux_sym_373.c ν).delta (T.fin w) (wt (T.fin w) D.b D.aux_sym_373.ξ) = 0 := hδ
        have e2 : (D.aux_sym_373.c ν).aux_sym_153 (T.fin w) ν ≤ θ := h_step_23956
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) ν).trans ?_)
        calc D.aux_sym_373.aux_sym_118 (T.fin w) ν = (2 * S.g - 2) * ((D.aux_sym_373.c ν).aux_sym_153 (T.fin w) ν +
              aux_sym_308 (T.fin w) D.b D.u S.r - aux_sym_308 (T.fin w) D.b D.u 1) + 3 * ν * aux_sym_358 (T.fin w) (D.q ν) +
              S.A * (D.aux_sym_373.c ν).delta (T.fin w) (wt (T.fin w) D.b D.aux_sym_373.ξ) := rfl
          _ ≤ y (T.fin w) := by
            rw [e1]
            nlinarith [mul_le_mul_of_nonneg_left e2 hg2]
  have aux_sym_9715 : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have h_step_53173 : AuxStruct101 E ((aux_sym_5600 D.Q' f).submatrix id S.σ').det := det_of_matrix_lem_6 _ fun i j => hfE i (S.σ' j)
  have hd₁ : AuxStruct101 E ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det := det_of_matrix_lem_6 _ fun i j => h_step_31908 i (S.σ₁ j)
  have h_step_5770 := aux_sym_5417 _ h_step_53173
  have hl₁ := aux_sym_5417 _ hd₁
  have h_step_33882 := hV.2 E T aux_sym_5944
  have hA1 : auxDef_241 T (fun v => -1 * Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det)) ∧
      T.aux_sym_134 (fun v => -1 * Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det)) =
        -1 * T.aux_sym_134 (fun v => Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det)) := aux_sym_9897 _ (-1) h_step_5770.1
  have h_step_2433 := aux_sym_1264 (fun v => Real.log (v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have h_step_49090 := aux_sym_1264 (fun v => -Real.log (iSupDef_4 v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det)) h_step_33882.1 h_step_2433.1
  have hY : auxDef_241 T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.aux_sym_134 (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.aux_sym_134 y := aux_sym_9897 y _ hP.fs.1
  have h_step_10213 := aux_sym_1264 (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (iSupDef_4 v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det))) hY.1 h_step_49090.1
  have hG := aux_sym_1264 (fun v => D.aux_sym_373.aux_sym_5421 v) l hFs hP.fs.2
  have aux_sym_2202 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.aux_sym_373.aux_sym_5421 v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (iSupDef_4 v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((aux_sym_5600 D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((aux_sym_5600 D.Q' f).submatrix id S.σ').det))) := by
    intro v aux_sym_6589
    have eg : D.aux_sym_373.aux_sym_5421 v = S.m * (S.m - 1) / 2 * D.aux_sym_373.aux_sym_4185 v + D.aux_sym_373.aux_sym_10069 v - D.aux_sym_373.logDef_53 v := rfl
    have h1 := hvol v aux_sym_6589
    have h2 := h_step_22465 v
    have h3 := mul_le_mul_of_nonneg_left (h_step_7159 v aux_sym_6589) aux_sym_9715
    linarith
  have hcmp := (aux_sym_1264 _ _ hG.1 h_step_10213.1).2.2 0 (fun v => by rw [add_zero]; exact aux_sym_2202 _ (.inl ⟨v, rfl⟩))
    (fun v => aux_sym_2202 _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, h_step_10213.2.1, h_step_49090.2.1, h_step_2433.2.1, hY.2, hA1.2, h_step_5770.2, hl₁.2, h_step_33882.2]

end aux_sym_5167.AuxNs6225.AuxStruct29
