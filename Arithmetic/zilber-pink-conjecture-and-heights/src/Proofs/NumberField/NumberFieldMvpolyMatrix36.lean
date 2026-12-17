import Proofs.NumberField.NumberFieldMvpolyMatrixLe13

namespace AuxNs6749

open AuxNs2565 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

noncomputable def aux_sym_2690 (r : ℕ) (G : Z → MvPolynomial Z ℤ) (R : ι → MvPolynomial (Z ⊕ ι) ℤ) :
    Z ⊕ Fin r × ι → MvPolynomial (Z ⊕ Fin r × ι) ℤ :=
  Sum.elim (fun i => rename .inl (G i)) fun v => rename (Sum.map id (Prod.mk v.1)) (R v.2)

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem aux_iff_lem_1467 {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem aux_lem_29962 {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔ b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem aux_sym_365 (hz : AuxNs46 a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), AuxNs336 (Sum.elim z fun v => x v.1 v.2) w (aux_sym_2690 r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, AuxNs336 (x j) (fun l => w (.inr (j, l))) (aux_sym_124 z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt aux_iff_lem_1467.1 hi)
    rwa [aux_sym_2690, Sum.elim_inl, eq_of_mvpoly_lem_58, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [eq_of_mvpoly_lem_266, h2, h3, ← eq_of_mvpoly_lem_58, ← hw (.inr (j, b)) (mt aux_lem_29962.1 hb), aux_sym_2690, Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem aux_lem_15843 (hz : AuxNs46 a G z) (hx : ∀ j, AuxNs46 f (fun b => aux_sym_124 z (R b)) (x j)) :
    AuxNs46 (Sum.map a (Prod.map id f)) (aux_sym_2690 r G R) (Sum.elim z fun v => x v.1 v.2) where
  zero := by
    rintro (i | ⟨j, b⟩) hl
    · exact (aeval_rename _ _ _).trans (hz.zero i (mt aux_iff_lem_1467.2 hl))
    · rw [← (hx j).zero b (mt aux_lem_29962.2 hl), aeval_eq_of_mvpoly_lem_107, aux_sym_2690, Sum.elim_inr, aeval_rename]
      congr 2
      ext (i | l) <;> rfl
  unique w h0 hw := by
    obtain ⟨h1, h2⟩ := aux_sym_365 hz (fun s => h0 (.inl s)) hw
    ext (i | ⟨j, l⟩)
    · exact congrFun h1 i
    · exact congrFun ((hx j).unique _ (fun s => h0 (.inr (j, s))) (h2 j)) l

omit [NumberField F] in
private theorem prod_lem_2 [Fintype α] [DecidableEq α] (hz : AuxNs46 a G z)
    (hx : ∀ j, AuxNs46 f (fun b => aux_sym_124 z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (aux_sym_6589 : AuxNs146 (Sum.map a (Prod.map id f)) (aux_sym_2690 r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, AuxNs146 f (fun b => aux_sym_124 z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, aux_decl_650 (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        aux_decl_650 v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (aux_sym_6589.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (aux_sym_365 hz (h0 q) (aux_sym_6589.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (aux_sym_6589.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I => ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks 1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (aux_sym_6589.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j, I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (aux_sym_6589.dual _ (.inr (j', t))).trans (by simp [hj])) (h1 _ j')) _
  rw [aux_decl_650, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem mvpoly_card_ne_zero_lem_5 (h : AuxNs2475 e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, aux_sym_270 (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, aux_sym_270 Sum.isLeft n (R b))
    (hz : AuxNs46 a G z) {x : Fin r → ι → F} (hx : ∀ j, AuxNs46 f (fun b => aux_sym_124 z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ aux_sym_270 aux_sym_55 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (aux_sym_124 (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, AuxNs146 f (fun b => aux_sym_124 z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (aux_decl_650 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hβ : (aux_sym_55 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = aux_sym_55 := by ext1 (s | s) <;> rfl
  refine (mvpoly_aeval_ne_zero_of_card_lem_3 (n := n) h aux_sym_55 (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (aux_lem_15843 hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact of_mvpoly_lem_327 (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt aux_iff_lem_1467.2 hl))
    · exact of_mvpoly_lem_327 (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt aux_lem_29962.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_eq_of_mvpoly_lem_107, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, aux_sym_6589, hI⟩
    obtain ⟨h1, h2⟩ := prod_lem_2 hz hx aux_sym_6589
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact aux_le_lem_3483 fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [aux_decl_650, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have aux_sym_3389 : numberFieldDef_113 aux_sym_55 (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        aux_le_lem_3483 (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have aux_sym_8407 : ∀ j, numberFieldDef_113 aux_sym_55 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        aux_le_lem_3483 (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => aux_sym_3389).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => aux_sym_8407 j).trans_eq (by simp)
      · exact aux_sym_8407 j

end AuxNs6749
