import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem aux_lem_7253 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x :=
  let ⟨s, a, b⟩ := h
  ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem aux_sym_4359 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.aux_sym_223 X 𝓕 W) : W ⊆ X :=
  let ⟨_, _, e⟩ := h
  e ▸ Set.sep_subset _ _
theorem aux_lem_14402 {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {K : Set ℂ} (h : F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K) W) {a b : A}
    (ha : a ∈ W) (hb : b ∈ X) (e : aux_sym_5591 (θ a) (θ b)) : b ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨hb, fun f hf => (aux_lem_28813 (hT hf) e).2 (ha.2 f hf)⟩

theorem complex_lem_354 {κ : Type} {f : ℂ → κ → ℂ} (h : aux_sym_8435 f) (i : κ) : AnalyticOnNhd ℂ (f · i) (ball 0 1) :=
  (h i).analyticOnNhd isOpen_ball
theorem eval_of_mvpoly_complex_lem_15 {κ : Type} {f : ℂ → κ → ℂ} (h : aux_sym_8435 f) (P : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (f t) P) (ball 0 1) := fun t ht => AnalyticAt.aeval_mvPolynomial (complex_lem_354 h · t ht) P
theorem aux_sym_50 {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ ρ : ℂ, (∀ t ∈ ball (0 : ℂ) 1, P (ρ * t) ∧ ρ * t ∈ ball (0 : ℂ) 1) ∧
    ∀ Q : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, Q (ρ * t)) → ∀ᶠ t in 𝓝 0, Q t := by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds 0 one_pos))
  refine ⟨ε, fun t ht => he _ (by simpa [abs_of_pos e0, e0] using ht), fun Q hQ => Metric.eventually_nhds_iff_ball.2
    ⟨ε, e0, fun t ht => ?_⟩⟩
  rw [← mul_div_cancel₀ t (ofReal_ne_zero.2 e0.ne')]
  exact hQ _ (by simpa [abs_of_pos e0, div_lt_one e0] using ht)
theorem of_complex_lem_867 {κ : Type} {f : ℂ → κ → ℂ} (h : aux_sym_8435 f) {ρ : ℂ} (hρ : ∀ t ∈ ball (0 : ℂ) 1, ρ * t ∈ ball (0 : ℂ) 1) :
    aux_sym_8435 fun t => f (ρ * t) := fun i => (h i).comp (by fun_prop) hρ
theorem complex_dist_lem_7 {T : ℂ → aux_sym_3628 (g + r)} (h : complexDistDef_15 T) :
    AnalyticOnNhd ℂ (fun t i j => T t i j) (ball 0 1) := fun t ht =>
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => complex_lem_354 h.1 (i, j) t ht
theorem of_complex_lem_331 (b : aux_sym_10213) {T : ℂ → aux_sym_3628 (g + r)} (h : complexDistDef_15 T) (M : ℕ) : aux_sym_8435 fun t => co M (T t) := fun _ t ht =>
  ((((b.hB1 g r).1 _ (h.2 t ht)).2.2.1 _).comp_of_eq (complex_dist_lem_7 h t ht) rfl).differentiableAt.differentiableWithinAt
theorem of_complex_lem_780 {κ κ' : Type} {f : ℂ → κ → ℂ} (h : aux_sym_8435 f) (α : κ' → κ →₀ ℕ) : aux_sym_8435 fun t => aux_sym_176 α (f t) := fun i => by
  simpa [eval_monomial, aux_sym_176] using (eval_of_mvpoly_complex_lem_15 h (monomial (α i) 1)).differentiableOn
theorem complex_dist_iff_lem {w : Unit → ℂ} : w ∈ ball (0 : Unit → ℂ) 1 ↔ w () ∈ ball (0 : ℂ) 1 := by
  simp [pi_norm_lt_iff, Unique.forall_iff]
theorem complex_dist_lem_6 {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 1)) : AnalyticOnNhd ℂ (fun w : Unit → ℂ => f (w ())) (ball 0 1) :=
  fun _ hw => (h _ (complex_dist_iff_lem.1 hw)).comp_of_eq (analyticAt_pi_iff.1 analyticAt_id ()) rfl
theorem complex_dist_mem_of_eventually_lem_3 (l : aux_sym_3875) {T : ℂ → aux_sym_3628 (g + r)} (h : complexDistDef_15 T) {𝒳 : Set (Set (aux_sym_3628 (g + r)))} (h1 : 𝒳.Countable)
    (h2 : ∀ X ∈ 𝒳, ∃ 𝔩 T, aux_sym_5787 𝔩 T ∧ X = aux_sym_179 𝔩 T) (h3 : ∀ᶠ t in 𝓝 0, T t ∈ ⋃₀ 𝒳) : ∃ X ∈ 𝒳, ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X :=
  (l.fld_2917 g r Unit (ball 0 1) (fun w => T (w ())) 𝒳 isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos))
    (fun i j => complex_dist_lem_6 (complex_lem_354 h.1 (i, j))) h1 h2 (Set.image_subset_iff.2 fun _ hw => h.2 _ (complex_dist_iff_lem.1 hw))
    ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually h3⟩).imp fun _ a =>
      ⟨a.1, fun t ht => a.2 ⟨fun _ => t, complex_dist_iff_lem.2 ht, rfl⟩⟩
theorem complex_dist_mem_of_eventually_lem (l : aux_sym_3875) {T : ℂ → aux_sym_3628 (g + r)} (h : complexDistDef_15 T) {𝔩 : Lie (g + r)} {p : aux_sym_3628 (g + r)} (h2 : aux_sym_5787 𝔩 p)
    (h3 : ∀ᶠ t in 𝓝 0, T t ∈ aux_sym_179 𝔩 p) : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 p := by
  obtain ⟨_, rfl, a⟩ := complex_dist_mem_of_eventually_lem_3 l h (Set.countable_singleton _) (fun _ e => ⟨𝔩, p, h2, e⟩) (by simpa using h3)
  exact a

def auxDef_7023 {κ : Type} {n : ℕ} (w : ℂ → κ → ℂ) (T : ℂ → aux_sym_3628 n) (Δ : aux_sym_3628 n) : Prop := ∀ P : MvPolynomial (κ ⊕ AuxNs119 n) ℂ,
  (∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (aux_sym_261 (T t))) P = 0) →
    deriv (fun e : ℂ => eval (Sum.elim (w 0) (aux_sym_261 (T 0 + e • Δ))) P) 0 = 0
theorem finrank_complex_of_submodule_lem_2 (G : AuxStruct184) {κ : Type} [Fintype κ] {n a : ℕ} {w : ℂ → κ → ℂ} {T : ℂ → aux_sym_3628 n} (h1 : aux_sym_8435 w) (h2 : aux_sym_8435 (aux_sym_6188 T))
    (h3 : mvpolyComplexDistDef_12 a w) {U : Submodule ℂ (aux_sym_3628 n)} (h4 : ∀ Δ, auxDef_7023 w T Δ → Δ ∈ U) : mvpolyComplexDistDef_12 (a + Module.finrank ℂ U) (aux_sym_6188 T) := by
  let e := Fintype.equivFin (AuxNs119 n)
  let φ : (Fin (Fintype.card (AuxNs119 n)) → ℂ) ≃ₗ[ℂ] aux_sym_3628 n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ _ _)).trans (Matrix.ofLinearEquiv ℂ)
  have := G.f.fld_993 κ {P // ∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (aux_sym_261 (T t))) P = 0} _ a w (fun t => aux_sym_261 (T t) ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 t ht)
    fun y hy => ⟨φ y, h4 _ fun P hP => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, hP⟩)
      rw [eval_rename, Sum.elim_comp_map]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ, aux_sym_261]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa [aux_sym_261, aux_sym_6188] using a.2 t ht⟩
theorem mem_of_complex_dist_lem_3 (l : aux_sym_3875) {κ : Type} {w : ℂ → κ → ℂ} {T : ℂ → aux_sym_3628 (g + r)} {Δ : aux_sym_3628 (g + r)} (h : auxDef_7023 w T Δ) {𝔩 : Lie (g + r)}
    (h1 : aux_sym_5787 𝔩 (T 0)) (h2 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) : Δ ∈ aux_sym_5617 𝔩 (T 0) := by
  obtain ⟨𝒬, a, b⟩ := l.fld_820 g r 𝔩 _ h1
  exact b Δ fun P hP => by
    simpa [eval_rename] using h (rename .inr P) fun t ht => by simpa [eval_rename] using a P hP _ (h2 t ht)
theorem mem_of_submodule_complex_lem_12 {n : ℕ} {T T' : ℂ → aux_sym_3628 n} {Δ : aux_sym_3628 n} (h : auxDef_7023 (aux_sym_6188 T) T' Δ) {U : Submodule ℂ (aux_sym_3628 n)}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, T' t - T t ∈ U) : Δ ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U Δ).1 fun φ hφ => ?_
  have e : ∀ A B : aux_sym_3628 n, eval (Sum.elim (aux_sym_261 A) (aux_sym_261 B)) (∑ p : AuxNs119 n, (X (.inr p) - X (.inl p)) * C (φ (single p.1 p.2 1))) =
      φ (B - A) := fun A B => by
    conv_rhs => rw [matrix_eq_sum_single (B - A)]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one ((B - A) i j), ← smul_eq_mul _ (1 : ℂ), ← smul_single, map_smul]
    simp [aux_sym_261]
  have := h _ fun t ht => (e _ _).trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h1 t ht))
  rw [show aux_sym_6188 T 0 = aux_sym_261 (T 0) from rfl] at this
  simpa [e, add_sub_right_comm] using this
theorem aux_lem_6522 (l : aux_sym_3875) (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, auxDef_2505 A) : 𝔩 ≤ (aux_decl_215 g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.aux_sym_1008 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, aux_sym_8407, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', aux_sym_6691, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) aux_sym_6691, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 aux_sym_8407 (by simp [aux_sym_2941])).trans (by simp [aux_sym_6869])⟩
theorem aux_le_lem_7238 {n : ℕ} {𝔩 h_step_24355 : Lie n} (h : 𝔩 ≤ h_step_24355) (T : aux_sym_3628 n) : aux_sym_5617 𝔩 T ≤ aux_sym_5617 h_step_24355 T := Submodule.span_mono (Set.image_mono h)

theorem mvpoly_poly_ne_zero_lem_6 (k : aux_sym_6675) {κ : Type} [Fintype κ] {s : ℂ → κ → ℂ} {f : ℂ → ℂ} (hs : aux_sym_8435 s) (hf : aux_sym_8435 fun t (_ : Unit) => f t)
    (h : ∀ t ∈ ball (0 : ℂ) 1, IsAlgebraic (Algebra.adjoin ℚ (Set.range (s t))) (f t)) : ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t) = 0 := by
  have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (Polynomial (MvPolynomial κ ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := k.fld_2914 Unit (ball 0 1) (Set.range fun (Q : Polynomial (MvPolynomial κ ℚ)) w =>
    ((Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ())))).eval (f (w ()))) isOpen_ball
    ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (Set.countable_range _) (Set.forall_mem_range.2 fun Q => by
      generalize Q.map (map (algebraMap ℚ ℂ)) = P
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact complex_dist_lem_6 (f := fun t => ∑ i ∈ Finset.range (P.natDegree + 1), eval (s t) (P.coeff i) * f t ^ i) fun t ht =>
        Finset.analyticAt_fun_sum _ fun i _ => (eval_of_mvpoly_complex_lem_15 hs _ t ht).fun_mul ((complex_lem_354 hf () t ht).fun_pow i))
  have := h _ (complex_dist_iff_lem.1 aux_sym_3055)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨p, p0, p1⟩ := this
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) p
  have e : (Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ()))) =
      (Q.map (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext fun q => eval_map _ _ q)
  exact ⟨_, ⟨_, complex_dist_iff_lem.1 aux_sym_3055, e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0⟩, fun t ht => aux_sym_2416 _ ⟨Q, rfl⟩
    (by rwa [← Polynomial.eval_map_algebraMap, ← e] at p1) (fun _ => t) (complex_dist_iff_lem.2 ht)⟩
theorem of_complex_lem_278 {κ : Type} {x : κ → ℂ} {c₀ : κ} (h0 : x c₀ ≠ 0) {y : ℂ} (h : IsAlgebraic (aux_sym_4696 ⊥ x) y) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun c => x c / x c₀)) y := by
  have le : aux_sym_4696 ⊥ x ≤ (IntermediateField.adjoin ℚ (Set.range fun c => x c / x c₀)).toSubfield :=
    sup_le bot_le (Subfield.closure_le.2 fun _ ⟨a, b, e⟩ => by
      rw [e, ← div_div_div_cancel_right₀ h0]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩) (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩))
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (RingHom.injective _) rfl)

theorem eq_of_finset_lem_261 (G : AuxStruct184) (b : aux_sym_10213) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯) {𝔲 : Sub r}
    (D : AuxNs462 g r M 𝔲) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) {W : Set (aux_sym_3628 (g + r))} (hW : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 W) :
    F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_47 γ.1 '' W) ∧ (F.auxDef_14139 (aux_sym_10858 g r) D.aux_sym_4243 W →
      F.auxDef_14139 (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_47 γ.1 '' W)) ∧ D.aux_sym_3558 (aux_sym_47 γ.1 '' W) = D.aux_sym_3558 W := by
  obtain ⟨a1, -, -, a2, a3⟩ := (G.f.aux_sym_1742 _ _ _ _ ((b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).2.2 γ hγ)).2 W hW
  rw [show F.aux_sym_4418 (fun T T' => T ∈ aux_sym_10858 g r ∧ T' = aux_sym_47 γ.1 T) W = aux_sym_47 γ.1 '' W from Set.ext fun T' => exists_congr
    fun T => and_congr_right fun h => (and_iff_right (aux_sym_4359 hW h)).trans eq_comm] at a1 a2 a3
  exact ⟨a1, a2, congrArg sSup a3⟩
def aux_sym_3150 (K : Type) [Field K] (g r : ℕ) : AuxNs4330 r K →ₗ[K] AuxNs4330 (g + r) K where
  toFun S := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)
  map_add' S S' := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  map_smul' c S := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
end N

end aux_sym_2832
