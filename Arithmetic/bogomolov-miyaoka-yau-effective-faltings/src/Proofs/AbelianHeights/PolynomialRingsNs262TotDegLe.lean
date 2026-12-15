module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2
public import Proofs.PolynomialRings.PolynomialRingsNs262MvpolyPolyMvpoly
public import Proofs.AbelianHeights.PolynomialRingsNs1850AbelianHeights300
public import Proofs.WittSubspace.GeneratedCotangentAbsLe2018
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs262
open NumberField Height Module MvPolynomial

private theorem tot_deg_le_of_mvpoly_poly_lem_46 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have mvpoly_poly_tot_deg_le_lem_206 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact mvpoly_poly_tot_deg_le_lem_206.trans (Nat.mul_le_mul_right D this)

private def mvpolyPolyMvpolyDef_358 {r : ℕ} : Option (Fin (r + 1) ⊕ Fin (r + 1)) → Fin (r + 1) ⊕ Option (Fin (r + 1))
  | none => Sum.inr none
  | some (Sum.inl i) => Sum.inl i
  | some (Sum.inr j) => Sum.inr (some j)

private def mvpolyPolyMvpolyDef_184 {r : ℕ} (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) :
    MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename mvpolyPolyMvpolyDef_358 (ql l)) q

private theorem mvpoly_poly_eq_lem_2160 {σ τ L : Type} [CommRing L] (b : τ → L) (P : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval (Sum.elim X fun o => C (b o)) P =
      map (aeval b : MvPolynomial τ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ σ τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquiv_C_inl, MvPolynomial.algebraMap_apply]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p o hp => rcases o with i | j <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

private theorem abelian_heights_eq_of_mvpoly_poly_lem_48 {k L : Type} [Field k] [CommRing L] [Algebra k L] {θ : k} {r : ℕ}
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    mvpolyPolyMvpolyDef_338 (GeneratedCotangent.specialise θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y =
      aeval (Sum.elim X fun o : Option (Fin (r + 1)) => C (o.elim (algebraMap k L θ) y)) (mvpolyPolyMvpolyDef_184 q ql) := by
  set H : Fin (r + 1) ⊕ Option (Fin (r + 1)) → MvPolynomial (Fin (r + 1)) L :=
    Sum.elim X fun o => C (o.elim (algebraMap k L θ) y)
  have h1 : ∀ p : MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ,
      aeval (Sum.elim X fun l' => C (y l'))
          (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) p :
            MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) = aeval (H ∘ mvpolyPolyMvpolyDef_358) p := by
    intro p
    have := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := ℤ)
      (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) =>
        (o.elim (C θ) X : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k))
      ((aeval (Sum.elim X fun l' => C (y l')) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    rw [this]
    refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) p) (funext fun o => ?_)
    rcases o with _ | i | j <;> simp [H, mvpolyPolyMvpolyDef_358, MvPolynomial.algebraMap_apply]
  have h2 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => (o.elim (C θ) X : MvPolynomial (Fin (r + 1)) k))
    ((aeval fun l => aeval (Sum.elim X fun l' => C (y l'))
      (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
      MvPolynomial (Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
  have h3 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename mvpolyPolyMvpolyDef_358 (ql l))
    (aeval H : MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2 h3
  simp only [mvpolyPolyMvpolyDef_338, GeneratedCotangent.specialise, mvpolyPolyMvpolyDef_184]
  rw [h2, h3]
  refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) q) (funext fun o => ?_)
  rcases o with _ | l
  · simp [H, MvPolynomial.algebraMap_apply]
  · simp only [Option.elim_some, aeval_X, aeval_rename]
    exact h1 (ql l)

private theorem mvpoly_poly_le_lem_296 {τ : Type} {a b : ℕ} {p : MvPolynomial τ ℤ} (h : a ≤ b)
    (hp : Arithmetic2.V.EffectiveForm.Bounded2 a p) : Arithmetic2.V.EffectiveForm.Bounded2 b p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mvpoly_poly_abs_eq_lem_30 (g : ℕ) : g * max g 1 = g ^ 2 := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · simp
  · rw [max_eq_left h, sq]

private theorem abelian_heights_prop_of_mvpoly_poly_lem_28 {g r : ℕ} {q : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ} (hq : Arithmetic2.V.EffectiveForm.Bounded2 g q)
    (h_step_hyp_20832 : ∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (ql l)) : Arithmetic2.V.EffectiveForm.Bounded2 (g ^ 2 + g) (mvpolyPolyMvpolyDef_184 q ql) := by
  have hf : ∀ o : Option (Fin (r + 1)), Arithmetic2.V.EffectiveForm.Bounded2 (max g 1)
      (o.elim (X (Sum.inr none)) fun l => rename mvpolyPolyMvpolyDef_358 (ql l)) := by
    rintro (_ | l)
    · exact mvpoly_poly_le_lem_296 (le_max_right g 1) ((Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Fin (r + 1) ⊕ Option (Fin (r + 1)))
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) 0 0 0 0).2.2.1 _)
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) g g (ql l) (ql l)
      exact mvpoly_poly_le_lem_296 (le_max_left g 1) (h_eq_hyp_9790 (h_step_hyp_20832 l) mvpolyPolyMvpolyDef_358)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_hyp_23690, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ _ g (max g 1) q q
  have := h_step_hyp_23690 hq _ hf
  rwa [mvpoly_poly_abs_eq_lem_30, add_comm] at this

theorem tot_deg_le_of_mvpoly_poly_lem_284 {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {σ : MvPolynomial (Fin (r + 1)) k}
    {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hσ : Sized2 g θ σ)
    (h_step_hyp_28838 : ∀ l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [Algebra k L] (y : Fin (r + 1) → L) : (mvpolyPolyMvpolyDef_338 σ law y).totalDegree ≤ g ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql h_step_hyp_2986 h_step_hyp_20832 using h_step_hyp_28838
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (h_step_hyp_20832 l).symm
  rw [abelian_heights_eq_of_mvpoly_poly_lem_48]
  refine (tot_deg_le_of_mvpoly_poly_lem_46 (D := 1) _ (fun o => ?_) _).trans ?_
  · rcases o with i | o <;> simp [totalDegree_X]
  · rw [mul_one, mvpolyPolyMvpolyDef_184]
    refine (tot_deg_le_of_mvpoly_poly_lem_46 (D := max g 1) _ (fun o => ?_) _).trans ?_
    · rcases o with _ | l
      · simp [totalDegree_X]
      · exact (totalDegree_rename_le _ _).trans ((h_step_hyp_2986 l).1.trans (le_max_left _ _))
    · rw [← mvpoly_poly_abs_eq_lem_30]
      exact Nat.mul_le_mul_right _ hq.1

theorem abelian_heights_prop_of_mvpoly_poly_lem_96 {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ}
    {σ : MvPolynomial (Fin (r + 1)) k} {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (h_step_hyp_38966 : Arithmetic2.V.EffectiveForm.Bounded2 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : Sized2 g θ σ)
    (h_step_hyp_28838 : ∀ l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [NumberField L] [Algebra k L] (y : Fin (r + 1) → L) (b : Fin (r + 1)) (hb : y b = 1)
    {β : Type} [Finite β] (m : β → Fin (r + 1) →₀ ℕ) :
    logHeight (fun e => (mvpolyPolyMvpolyDef_338 σ law y).coeff (m e)) ≤
      (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
  have := Fintype.ofFinite β
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql h_step_hyp_2986 h_step_hyp_20832 using h_step_hyp_28838
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (h_step_hyp_20832 l).symm
  set t := algebraMap k L θ
  set w : Option (Fin (r + 1)) → L := fun o => o.elim t y
  set Q : (Fin (r + 1) →₀ ℕ) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun a => (sumAlgEquiv ℤ (Fin (r + 1)) (Option (Fin (r + 1))) (mvpolyPolyMvpolyDef_184 q ql)).coeff a
  obtain ⟨-, witt_subspace_eq_zero_lem_174, -, -, -, -, -, -, -, -, -, -, -, -, hsplit, -⟩ := Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (Fin (r + 1))
    (Option (Fin (r + 1))) (g ^ 2 + g) 0 0 0
  set E := (Fintype.equivFinOfCardEq (Fintype.card_option (α := β))).symm
  have hQb : ∀ j, Arithmetic2.V.EffectiveForm.Bounded2 (g ^ 2 + g) ((E j).elim 0 fun e => Q (m e)) := by
    intro j
    rcases E j with _ | e
    · exact witt_subspace_eq_zero_lem_174
    · exact hsplit _ (abelian_heights_prop_of_mvpoly_poly_lem_28 hq h_step_hyp_2986) _
  have hy0 : y ≠ 0 := fun h => by simp [h] at hb
  have hmul : logHeight (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) ≤ logHeight₁ t + logHeight y := by
    rw [logHeight₁_eq_logHeight, ← logHeight_fun_mul_eq (by simp) hy0]
    have : (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) =
        (fun a : Fin 2 × Fin (r + 1) => ![t, 1] a.1 * y a.2) ∘
          fun o => o.elim ((1 : Fin 2), b) fun o' => o'.elim ((0 : Fin 2), b) fun j => ((1 : Fin 2), j) := by
      funext o
      rcases o with _ | _ | j <;> simp [w, hb]
    rw [this]
    exact logHeight_comp_le _ _
  have core_arithmetic_eq_lem_1284 : logHeight₁ t ≤ finrank ℚ L * g :=
    GeneratedCotangent.EffectiveForm.log_height_finrank_le_of_mvpoly_poly_lem_14 hμ h_step_hyp_38966 hθ L
  have zmodDef_48 := GeneratedCotangent.PolynomialRingsNs1850.log_height_finrank_le_of_mvpoly_poly_lem_8 (S := g ^ 2 + g)
    (fun j => (E j).elim 0 fun e => Q (m e)) hQb w
  calc logHeight (fun e => (mvpolyPolyMvpolyDef_338 (GeneratedCotangent.specialise θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y).coeff (m e))
      = logHeight (fun e => aeval w (Q (m e))) := by
        congr 1
        funext e
        rw [abelian_heights_eq_of_mvpoly_poly_lem_48, mvpoly_poly_eq_lem_2160, coeff_map]
        rfl
    _ ≤ logHeight (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e))) :=
        logHeight_comp_le (some : β → Option β) (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))
    _ = logHeight (fun j => aeval w ((E j).elim 0 fun e => Q (m e))) :=
        (logHeight_comp_equiv E (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))).symm
    _ ≤ _ := zmodDef_48
    _ ≤ (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
        have hS : (0 : ℝ) ≤ (g : ℝ) ^ 2 + g := by positivity
        have hd : (0 : ℝ) ≤ finrank ℚ L := by positivity
        have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        have e1 := mul_le_mul_of_nonneg_left (hmul.trans (add_le_add core_arithmetic_eq_lem_1284 (le_refl (logHeight y)))) hS
        have e2 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg hS hd)
        push_cast
        nlinarith [e1, e2]

end Corollaries.LogCotangent.PolynomialRingsNs262
