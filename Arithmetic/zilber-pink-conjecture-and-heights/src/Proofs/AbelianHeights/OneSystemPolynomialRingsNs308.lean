import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticEq

namespace WittSubspaceNs1178.One

open WittSubspaceNs424 MvPolynomial NumberField Height Module Function Set

abbrev PolynomialRingsNs308 := ℕ → ∀ (F : Type) [Field F] [NumberField F], ℝ

def IsMvpolyPolyMatrixNeZeroPred14 (e : ℕ → ℕ) (C : PolynomialRingsNs308) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, ConvexMeasurePermNs β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ ConvexMeasurePermNs (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, logHeightDef β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, logHeightDef β x b +
            C n F

section
variable {e : ℕ → ℕ} {C : PolynomialRingsNs308} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem mvpoly_poly_log_height_exists_lem_8 (h : IsMvpolyPolyMatrixNeZeroPred14 e C) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, ConvexMeasurePermNs β n (ρ l)) {x : ι → F} (hx : ConvexMeasureNs18 f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ ConvexMeasurePermNs (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, LinearRecurrenceNs4 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => wittSubspaceDef_430 v I.1) ≤ ∑ s, logHeightDef β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, logHeightDef β x b + C n F := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      MatrixLinearNs108 x (w ∘ E.symm) (ρ l) := fun w l => (witt_subspace_eq_of_mvpoly_poly_lem_86 E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, h_det_hyp_42⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← h_det_hyp_42]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 diff_det_eq_of_matrix_lem_6.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, logHeightDef (β ∘ E) (x ∘ E) b ≤ logHeightDef β x b := fun b =>
    log_height_le_lem_48 fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => polynomial_rings_prop_of_mvpoly_poly_lem_816 id (fun l => by simp) E.symm.injective (hρ i i.2)) F (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) diff_det_eq_of_matrix_lem_6 (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine log_height_le_lem_48 fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

end

section
variable {e : ℕ → ℕ} {C : PolynomialRingsNs308} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem abelian_heights_iff_lem_122 {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem abelian_heights_iff_lem_178 {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔ b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem abelian_heights_eq_zero_lem (hz : ConvexMeasureNs18 a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), MatrixLinearNs108 (Sum.elim z fun v => x v.1 v.2) w (mvpolyPolyDef_368 r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, MatrixLinearNs108 (x j) (fun l => w (.inr (j, l))) (abs_le_lem_6 z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt abelian_heights_iff_lem_122.1 hi)
    rwa [mvpolyPolyDef_368, Sum.elim_inl, witt_subspace_eq_of_mvpoly_poly_lem_86, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [witt_subspace_eq_of_mvpoly_poly_lem_450, h2, h3, ← witt_subspace_eq_of_mvpoly_poly_lem_86, ← hw (.inr (j, b)) (mt abelian_heights_iff_lem_178.1 hb), mvpolyPolyDef_368, Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem abelian_heights_eq_lem_1552 (hz : ConvexMeasureNs18 a G z) (hx : ∀ j, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) (x j)) :
    ConvexMeasureNs18 (Sum.map a (Prod.map id f)) (mvpolyPolyDef_368 r G R) (Sum.elim z fun v => x v.1 v.2) where
  zero := by
    rintro (i | ⟨j, b⟩) hl
    · exact (aeval_rename _ _ _).trans (hz.zero i (mt abelian_heights_iff_lem_122.2 hl))
    · rw [← (hx j).zero b (mt abelian_heights_iff_lem_178.2 hl), witt_subspace_eq_of_mvpoly_poly_lem_190, mvpolyPolyDef_368, Sum.elim_inr, aeval_rename]
      congr 2
      ext (i | l) <;> rfl
  unique w h0 hw := by
    obtain ⟨h1, h2⟩ := abelian_heights_eq_zero_lem hz (fun s => h0 (.inl s)) hw
    ext (i | ⟨j, l⟩)
    · exact congrFun h1 i
    · exact congrFun ((hx j).unique _ (fun s => h0 (.inr (j, s))) (h2 j)) l

omit [NumberField F] in
private theorem prod_eq_lem_12 [Fintype α] [DecidableEq α] (hz : ConvexMeasureNs18 a G z)
    (hx : ∀ j, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (core_arithmetic_eq_lem_15176 : LinearRecurrenceNs4 (Sum.map a (Prod.map id f)) (mvpolyPolyDef_368 r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, LinearRecurrenceNs4 f (fun b => abs_le_lem_6 z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, wittSubspaceDef_430 (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        wittSubspaceDef_430 v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (core_arithmetic_eq_lem_15176.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (abelian_heights_eq_zero_lem hz (h0 q) (core_arithmetic_eq_lem_15176.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (core_arithmetic_eq_lem_15176.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I => ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks 1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (core_arithmetic_eq_lem_15176.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j, I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (core_arithmetic_eq_lem_15176.dual _ (.inr (j', t))).trans (by simp [hj])) (h1 _ j')) _
  rw [wittSubspaceDef_430, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem mvpoly_poly_exists_lem_192 (h : IsMvpolyPolyMatrixNeZeroPred14 e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, ConvexMeasurePermNs (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, ConvexMeasurePermNs Sum.isLeft n (R b))
    (hz : ConvexMeasureNs18 a G z) {x : Fin r → ι → F} (hx : ∀ j, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs core_arithmetic_prop_of_matrix_lem (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (abs_le_lem_6 (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, LinearRecurrenceNs4 f (fun b => abs_le_lem_6 z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (wittSubspaceDef_430 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n F := by
  classical
  have hβ : (core_arithmetic_prop_of_matrix_lem : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = core_arithmetic_prop_of_matrix_lem := by ext1 (s | s) <;> rfl
  refine (mvpoly_poly_log_height_exists_lem_8 (n := n) h core_arithmetic_prop_of_matrix_lem (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (abelian_heights_eq_lem_1552 hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt abelian_heights_iff_lem_122.2 hl))
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt abelian_heights_iff_lem_178.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, witt_subspace_eq_of_mvpoly_poly_lem_190, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, core_arithmetic_eq_lem_15176, hI⟩
    obtain ⟨h1, h2⟩ := prod_eq_lem_12 hz hx core_arithmetic_eq_lem_15176
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact log_height_le_lem_48 fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [wittSubspaceDef_430, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have matrix_linear_eq_lem_4104 : logHeightDef core_arithmetic_prop_of_matrix_lem (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        log_height_le_lem_48 (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have mvpoly_poly_eq_lem_1986 : ∀ j, logHeightDef core_arithmetic_prop_of_matrix_lem (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        log_height_le_lem_48 (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => matrix_linear_eq_lem_4104).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => mvpoly_poly_eq_lem_1986 j).trans_eq (by simp)
      · exact mvpoly_poly_eq_lem_1986 j

end

section
variable {e : ℕ → ℕ} {C : PolynomialRingsNs308} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem abelian_heights_prop_of_mvpoly_poly_lem_50 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : ConvexMeasureNs18 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ} (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    ConvexMeasureNs18 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, witt_subspace_eq_of_mvpoly_poly_lem_86, MatrixLinearNs108, Finset.sum_eq_single s (fun t _ ht => by simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have h_step_hyp_25724 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => h_step_hyp_25724 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [h_step_hyp_25724])

private theorem mvpoly_poly_le_of_log_height_inj_lem (h : IsMvpolyPolyMatrixNeZeroPred14 e C) (val_fld_5594 : ∀ m, 0 ≤ C m F) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, LinearRecurrenceNs4 f (fun b => abs_le_lem_6 z (R b)) x v → η ≤ logHeight (wittSubspaceDef_430 v)) {T : ℕ} (hd : ConvexMeasureNs58 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, ConvexMeasurePermNs Sum.isLeft n (R b)) → (∀ i ∉ A, ConvexMeasurePermNs (fun _ => ()) n (G i)) →
      ConvexMeasureNs18 (Subtype.val : A → Z) G z → (matrix_linear_eq_lem_192 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
        ∑ m ∈ Finset.range T, C m F := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : matrix_linear_eq_lem_192 e n ≤ T := (abs_le_lem_1046 e t _).trans hT
  have hs : n ≤ matrix_linear_eq_lem_192 e n := abs_le_lem_1046 e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs core_arithmetic_prop_of_matrix_lem (e n) H ∧ abs_le_lem_6 (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_step_hyp_21172⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := mvpoly_poly_ne_zero_lem_48 h0
      (by simpa using polynomial_rings_prop_of_mvpoly_poly_lem_816 (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_step_hyp_21172
    obtain ⟨G', h4, h5, s, core_arithmetic_eq_lem_23628⟩ := mvpoly_poly_deriv_exists_lem_30 h1 h2 h3
    refine ih (matrix_linear_eq_lem_192 e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => core_arithmetic_le_lem_6308 (hR b hb) hs) (fun i hi => ?_) (abelian_heights_prop_of_mvpoly_poly_lem_50 hz h5 core_arithmetic_eq_lem_23628) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (core_arithmetic_le_lem_6308 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact core_arithmetic_le_lem_6308 (hG i (by simpa [his] using hi)) hs
  have h_card_le_hyp_46 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := mvpoly_poly_coeff_le_lem_100 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_card_le_hyp_46 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, coeff_ne_zero_of_val_lem⟩ := hd ((S.filter fun H => H ≠ 0 ∧ ConvexMeasurePermNs core_arithmetic_prop_of_matrix_lem (e n) H).image (abs_le_lem_6 (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (mvpoly_poly_tot_deg_le_lem_162 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, WittSubspaceNs94.abs_le_lem_6 _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_step_hyp_21172⟩ | ⟨v, core_arithmetic_eq_lem_15176, hI⟩ := mvpoly_poly_exists_lem_192 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_step_hyp_21172 (coeff_ne_zero_of_val_lem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η ≤ ∑ j, logHeight (wittSubspaceDef_430 (v j)) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ _ η fun j _ => (hP _ (hx j)).2.2 _ (core_arithmetic_eq_lem_15176 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have core_arithmetic_eq_lem_23628 : C n F ≤ ∑ m ∈ Finset.range T, C m F :=
    Finset.single_le_sum (f := fun m => C m F) (fun m _ => val_fld_5594 m)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold matrix_linear_eq_lem_192; omega) hT'))
  nlinarith [core_arithmetic_eq_lem_23628,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_card_le_hyp_46) h3,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))]

theorem log_height_finrank_le_of_inj_lem (h : IsMvpolyPolyMatrixNeZeroPred14 e C) (val_fld_5594 : ∀ m, 0 ≤ C m F) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, ConvexMeasurePermNs Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, LinearRecurrenceNs4 f (fun b => abs_le_lem_6 z (R b)) x v → η ≤ logHeight (wittSubspaceDef_430 v)) (hd : ConvexMeasureNs58 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
      ∑ m ∈ Finset.range (bound e n), C m F :=
  mvpoly_poly_le_of_log_height_inj_lem h val_fld_5594 hf hμ hP hd (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end

end WittSubspaceNs1178.One

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K WittSubspaceNs1178 WittSubspaceNs424 MvPolynomial NumberField Height Module Function Set

theorem combinatorics_graph_le_lem_242 {g N M c : ℕ} {e : ℕ → ℕ} {k : ℕ → ℕ → ℕ} {C : One.PolynomialRingsNs308} (hC : One.IsMvpolyPolyMatrixNeZeroPred14 e C)
    (hK : IsMvpolyPolyMatrixNeZeroPred10)
    (hT : IsLogHeightExistsPred) (hD : AbelianHeightsNs196) (hE : PolynomialRingsNs504 k) (h2 : Even N) (hI : IsMatrixNeZeroPred2 g N)
    (hM : M ≠ 0) (hd : N * (degree_2 e (k g N) g N).factorial ∣ M) (hH : LogHeightFinrankStruct6 g N M c)
    (L : Type) [Field L] [NumberField L] (val_fld_5594 : ∀ m, 0 ≤ C m L) (z : WittSubspaceNs800 g M L) :
    logHeight z.y ≤ bound e (size (k g N) g N) * (c + 1) * finrank ℚ L +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n L := by
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have IsConvexMeasureExistsPred82 : Fintype.card (MatrixLinearNs1568 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ core_arithmetic_eq_lem_288 k g N := by
    rw [Fintype.card_prod, log_height_exp_card_exists_lem, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := One.log_height_finrank_le_of_inj_lem (n := size k g N) (r := card_eq_lem_300 k g N) (R := mvpolyPolyDef_1390 d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC val_fld_5594 inj (by rw [log_height_exp_card_exists_lem, size]; omega) (by rw [size]; omega)
    (fun b _ => weighted_homog_sum_eq_lem (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [witt_subspace_eq_lem_2758]
      exact log_height_finrank_le_lem_18 hK hI hH (fun b hb => by rw [witt_subspace_eq_lem_32]; exact (hρ b hb).1) hx)
    (abelian_heights_prop_of_mvpoly_poly_lem_4 hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (card_eq_lem_300 k g N * N ^ (2 * g)) hk
      rw [degree_2]
      omega) hf fun b hb => by rw [witt_subspace_eq_lem_32]; exact (hρ b hb).2)
  have hr : (card_eq_lem_300 k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (computable_le_lem_8 e _))
  have hc : (card_eq_lem_300 k g N : ℝ) = (core_arithmetic_eq_lem_288 k g N + 1) * k + 2 := by rw [card_eq_lem_300]; push_cast; rfl
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 IsConvexMeasureExistsPred82) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (card_eq_lem_300 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L := by gcongr
  rw [Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

end CoreArithmeticNs2522
