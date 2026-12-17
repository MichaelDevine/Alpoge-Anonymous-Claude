import Proofs.NumberField.NumberFieldMvpolyMatrix27

namespace AuxNs6749.One

open AuxNs2565 MvPolynomial NumberField Height Module Function Set

abbrev aux_sym_1204 := ℕ → ∀ (F : Type) [Field F] [NumberField F], ℝ

def numberFieldMvpolyMatrixDef_44 (e : ℕ → ℕ) (C : aux_sym_1204) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, aux_sym_270 β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ aux_sym_270 (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, numberFieldDef_113 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, numberFieldDef_113 β x b +
            C n F

section
variable {e : ℕ → ℕ} {C : aux_sym_1204} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem mvpoly_aeval_ne_zero_of_card_lem_3 (h : numberFieldMvpolyMatrixDef_44 e C) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, aux_sym_270 β n (ρ l)) {x : ι → F} (hx : AuxNs46 f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ aux_sym_270 (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, AuxNs146 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => aux_decl_650 v I.1) ≤ ∑ s, numberFieldDef_113 β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, numberFieldDef_113 β x b + C n F := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      AuxNs336 x (w ∘ E.symm) (ρ l) := fun w l => (eq_of_mvpoly_lem_58 E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have aux_sym_6395 : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, h_step_19339⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← h_step_19339]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 aux_sym_6395.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, numberFieldDef_113 (β ∘ E) (x ∘ E) b ≤ numberFieldDef_113 β x b := fun b =>
    aux_le_lem_3483 fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => of_mvpoly_lem_327 id (fun l => by simp) E.symm.injective (hρ i i.2)) F (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) aux_sym_6395 (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine aux_le_lem_3483 fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

end

section
variable {e : ℕ → ℕ} {C : aux_sym_1204} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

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

theorem mvpoly_card_ne_zero_lem_5 (h : numberFieldMvpolyMatrixDef_44 e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, aux_sym_270 (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, aux_sym_270 Sum.isLeft n (R b))
    (hz : AuxNs46 a G z) {x : Fin r → ι → F} (hx : ∀ j, AuxNs46 f (fun b => aux_sym_124 z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ aux_sym_270 aux_sym_55 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (aux_sym_124 (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, AuxNs146 f (fun b => aux_sym_124 z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (aux_decl_650 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n F := by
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

end

section
variable {e : ℕ → ℕ} {C : aux_sym_1204} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem of_mvpoly_finset_lem_9 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : AuxNs46 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ} (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    AuxNs46 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, eq_of_mvpoly_lem_58, AuxNs336, Finset.sum_eq_single s (fun t _ ht => by simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have h_step_22731 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => h_step_22731 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [h_step_22731])

private theorem mvpoly_finset_le_lem (h : numberFieldMvpolyMatrixDef_44 e C) (aux_sym_9176 : ∀ m, 0 ≤ C m F) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, AuxNs46 f (fun b => aux_sym_124 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, AuxNs146 f (fun b => aux_sym_124 z (R b)) x v → η ≤ logHeight (aux_decl_650 v)) {T : ℕ} (hd : AuxNs235 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, aux_sym_270 Sum.isLeft n (R b)) → (∀ i ∉ A, aux_sym_270 (fun _ => ()) n (G i)) →
      AuxNs46 (Subtype.val : A → Z) G z → (aux_sym_302 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
        ∑ m ∈ Finset.range T, C m F := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : aux_sym_302 e n ≤ T := (aux_le_lem_4631 e t _).trans hT
  have hs : n ≤ aux_sym_302 e n := aux_le_lem_4631 e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ aux_sym_270 aux_sym_55 (e n) H ∧ aux_sym_124 (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_step_18726⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := mvpoly_aeval_ne_zero_lem_6 h0
      (by simpa using of_mvpoly_lem_327 (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_step_18726
    obtain ⟨G', h4, h5, s, aux_sym_10106⟩ := mvpoly_aeval_ne_zero_lem_30 h1 h2 h3
    refine ih (aux_sym_302 e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => aux_lem_30828 (hR b hb) hs) (fun i hi => ?_) (of_mvpoly_finset_lem_9 hz h5 aux_sym_10106) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact of_mvpoly_lem_327 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (aux_lem_30828 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact aux_lem_30828 (hG i (by simpa [his] using hi)) hs
  have h_step_7981 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := mvpoly_finset_le_lem_8 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_step_7981 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, aux_sym_8036⟩ := hd ((S.filter fun H => H ≠ 0 ∧ aux_sym_270 aux_sym_55 (e n) H).image (aux_sym_124 (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (mvpoly_le_lem_204 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, AuxNs558.aux_sym_124 _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_step_18726⟩ | ⟨v, aux_sym_6589, hI⟩ := mvpoly_card_ne_zero_lem_5 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_step_18726 (aux_sym_8036 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η ≤ ∑ j, logHeight (aux_decl_650 (v j)) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ _ η fun j _ => (hP _ (hx j)).2.2 _ (aux_sym_6589 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have aux_sym_10106 : C n F ≤ ∑ m ∈ Finset.range T, C m F :=
    Finset.single_le_sum (f := fun m => C m F) (fun m _ => aux_sym_9176 m)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold aux_sym_302; omega) hT'))
  nlinarith [aux_sym_10106,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_step_7981) h3,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))]

theorem finset_card_le_lem_32 (h : numberFieldMvpolyMatrixDef_44 e C) (aux_sym_9176 : ∀ m, 0 ≤ C m F) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, aux_sym_270 Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, AuxNs46 f (fun b => aux_sym_124 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, AuxNs146 f (fun b => aux_sym_124 z (R b)) x v → η ≤ logHeight (aux_decl_650 v)) (hd : AuxNs235 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
      ∑ m ∈ Finset.range (bound e n), C m F :=
  mvpoly_finset_le_lem h aux_sym_9176 hf hμ hP hd (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end

end AuxNs6749.One

namespace AuxNs4304

open AuxNs2092.K AuxNs6749 AuxNs2565 MvPolynomial NumberField Height Module Function Set

theorem aux_sym_1081 {g N M c : ℕ} {e : ℕ → ℕ} {k : ℕ → ℕ → ℕ} {C : One.aux_sym_1204} (hC : One.numberFieldMvpolyMatrixDef_44 e C)
    (hK : mvpolyMatrixComplexDef_36)
    (hT : numberFieldDef_16) (hD : AuxNs2320) (hE : AuxNs1574 k) (h2 : Even N) (hI : matrixComplexDef_2 g N)
    (hM : M ≠ 0) (hd : N * (aux_sym_327 e (k g N) g N).factorial ∣ M) (hH : numberFieldDef_87 g N M c)
    (L : Type) [Field L] [NumberField L] (aux_sym_9176 : ∀ m, 0 ≤ C m L) (z : AuxNs4635 g M L) :
    logHeight z.y ≤ bound e (size (k g N) g N) * (c + 1) * finrank ℚ L +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n L := by
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have aux_sym_5944 : Fintype.card (aux_sym_6119 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ aux_decl_430 k g N := by
    rw [Fintype.card_prod, card_lem_4, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := One.finset_card_le_lem_32 (n := size k g N) (r := aux_sym_5050 k g N) (R := aux_sym_10631 d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC aux_sym_9176 inj (by rw [card_lem_4, size]; omega) (by rw [size]; omega)
    (fun b _ => aux_lem_5524 (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [eq_of_option_lem_74]
      exact finrank_le_of_eval_lem hK hI hH (fun b hb => by rw [eq_of_ring_hom_option_lem]; exact (hρ b hb).1) hx)
    (of_mvpoly_complex_lem_5 hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (aux_sym_5050 k g N * N ^ (2 * g)) hk
      rw [aux_sym_327]
      omega) hf fun b hb => by rw [eq_of_ring_hom_option_lem]; exact (hρ b hb).2)
  have hr : (aux_sym_5050 k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (aux_le_lem_1851 e _))
  have hc : (aux_sym_5050 k g N : ℝ) = (aux_decl_430 k g N + 1) * k + 2 := by rw [aux_sym_5050]; push_cast; rfl
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 aux_sym_5944) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (aux_sym_5050 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L := by gcongr
  rw [Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

end AuxNs4304
