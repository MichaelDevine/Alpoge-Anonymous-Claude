import Proofs.IntermediateField.IntermediateFieldMvpolyPoly156

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs3009
open MvPolynomial Matrix W W.AuxNs3346 aux_sym_7188.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def aux_decl_188 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem of_complex_lem_971 (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem eval_eq_of_complex_lem_11 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = aux_decl_188 a x o := by
  simp [L, aux_decl_188]
theorem aeval_eval_eq_of_mvpoly_lem_8 (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (aux_decl_188 a x) F := by
  simp only [aeval_eq_lem_122, eval_eq_of_complex_lem_11]
theorem aeval_of_mvpoly_complex_lem_5 (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact AuxNs6544.aux_lem_7 (w := 1) (w' := 1) (of_complex_lem_971 a) h
theorem eval_of_mvpoly_complex_lem_17 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : aux_sym_8188 d fun a => eval (aux_decl_188 a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (AuxNs6544.aux_lem_7 (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [aeval_eq_lem_122]
  exact congrArg (eval · F) (funext fun o => by simp [aux_decl_188, mul_comm])
theorem aux_eq_lem_10476 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact AuxNs6544.aux_lem_30646 (RingHom.id ℂ) h t x
theorem eq_of_complex_lem_498 (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : aux_decl_188 a (t • x) = t • aux_decl_188 a x := by
  funext o
  simp [aux_decl_188, Finset.mul_sum, mul_left_comm]
theorem continuous_of_complex_lem_8 (a : σ × κ → ℂ) : Continuous (aux_decl_188 a) := by
  unfold aux_decl_188; fun_prop

section
omit [Fintype κ]
theorem aux_sym_158 {P : MvPolynomial κ ℂ} (h : aux_sym_3475 Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (aux_lem_10041 Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [of_complex_lem_267.1 h]; rfl
theorem mvpoly_complex_eq_zero_lem_5 : aux_sym_1100 Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => eval_eq_zero_of_mvpoly_complex_lem_24 hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (aux_sym_158 (aux_iff_lem_883.2 hP) j)
theorem eval_iff_of_mvpoly_complex_lem_5 {P : MvPolynomial κ ℂ} : aux_sym_3475 Y 1 z P = 0 ↔ ∀ x ∈ aux_sym_1100 Y 1 z, eval x P = 0 := by
  exact aux_iff_lem_883.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem aux_lem_22779 (x : κ → ℂ) (hx : x ∈ aux_sym_1100 Y 1 z) (t : ℂ) : t • x ∈ aux_sym_1100 Y 1 z := by
  rw [mvpoly_complex_eq_zero_lem_5] at hx ⊢
  exact fun j P hP h0 => (AuxNs6544.aux_lem_30646 (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem aux_lem_19451 : IsClosed (aux_sym_1100 Y 1 z) := by
  simp only [aux_sym_1100, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem aux_sym_283 {x : κ → ℂ} (hx : x ∈ aux_sym_1100 Y 1 z) : ∃ χ : aux_sym_7723 Y 1 z →+* ℂ, ∀ P, χ (aux_sym_3475 Y 1 z P) = eval x P := by
  exact ⟨(aux_sym_3475 Y 1 z).toRingHom.liftOfSurjective aux_surjective_lem_44 ⟨eval x, fun P hP => eval_iff_of_mvpoly_complex_lem_5.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def aux_sym_3505 (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ aux_sym_1100 Y 1 z, eval (aux_decl_188 a x) F = 0
theorem aux_iff_lem_1993 {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : aux_sym_3475 Y 1 z (aeval (L a) F) = 0 ↔ aux_sym_3505 Y z a F := by
  simp only [eval_iff_of_mvpoly_complex_lem_5, aeval_eval_eq_of_mvpoly_lem_8, aux_sym_3505]
variable (Y z) in
def aux_sym_8367 (a : Option τ × κ → ℂ) (j : τ) : aux_sym_7723 Y 1 z := aux_sym_3475 Y 1 z (L a (some j))
variable (Y z) in
def aux_sym_8611 (a : Option τ × κ → ℂ) : Prop := ∀ T, aux_sym_995 T → (∀ j, aux_sym_8367 Y z a j ∈ T) → ∀ x, x ∈ T
theorem aeval_eval_eq_of_mvpoly_lem_66 {x : κ → ℂ} {χ : aux_sym_7723 Y 1 z →+* ℂ} (h : ∀ P, χ (aux_sym_3475 Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (aux_sym_8367 Y z a) F) = eval (aux_decl_188 a x ∘ some) F := by
  rw [show aeval (aux_sym_8367 Y z a) F = _ from (comp_aeval_apply _ (aux_sym_3475 Y 1 z) F).symm, h, aeval_eq_lem_122]
  simp only [eval_eq_of_complex_lem_11]
  rfl
theorem aux_sym_8611.int {a : Option τ × κ → ℂ} (h : aux_sym_8611 Y z a) : (aeval (aux_sym_8367 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (aux_sym_8367 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (aux_sym_7723 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact of_alg_hom_subalgebra_lem _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem aux_sym_8611.aux_sym_347 {a : Option τ × κ → ℂ} (h : aux_sym_8611 Y z a) (c : τ → ℂ) : {x ∈ aux_sym_1100 Y 1 z | aux_decl_188 a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (aux_sym_3475 Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := aux_sym_283 hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (aux_decl_188 a x ∘ some) from RingHom.ext (aeval_eval_eq_of_mvpoly_lem_66 hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem aux_sym_8611.aux_sym_256 {a : Option τ × κ → ℂ} (h : aux_sym_8611 Y z a) (x : κ → ℂ) (hx : x ∈ aux_sym_1100 Y 1 z) (h0 : aux_decl_188 a x = 0) : x = 0 := by
  by_contra hn
  exact (h.aux_sym_347 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨aux_lem_22779 x hx t, by rw [eq_of_complex_lem_498, h0, smul_zero]; rfl⟩)

def aux_sym_1666 (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem eq_of_complex_option_lem_5 (a : Option τ × κ → ℂ) : aux_sym_1666 a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem complex_deriv_of_option_lem [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (aux_sym_1666 a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem of_mvpoly_complex_lem_12 [Fintype τ] [DecidableEq τ] [Nontrivial (aux_sym_7723 Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ aux_sym_3505 Y z a F) (a) (ha : ℓ a ≠ 0) : aux_sym_8611 Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (aux_sym_1666 a b) ≠ 0 → aux_sym_3475 Y 1 z (L (aux_sym_1666 a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, aux_sym_2616⟩ := h _ hb
    refine aux_sym_62 f1 _ f2 T hT (fun o => o.elim 0 (aux_sym_8367 Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (aux_iff_lem_1993.2 aux_sym_2616))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (aux_sym_1666 a b) ≠ 0 := by rwa [eq_of_complex_option_lem_5]
  have h2 : Continuous fun t : ℂ => ℓ (aux_sym_1666 a (b + t • Pi.single i 1)) := c.comp ((complex_deriv_of_option_lem a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine mem_of_subalgebra_complex_lem_3 T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, aux_sym_1666, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (aux_decl_188 a · ∘ some) (𝓝[aux_sym_1100 Y 1 z] x₀) = 𝓝 (aux_decl_188 a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[aux_sym_1100 Y 1 z] x₀, Ψ (aux_decl_188 a x ∘ some) = x
theorem aux_decl_367 [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[aux_sym_1100 Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : aux_sym_8188 d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have aux_sym_3979 : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (aux_sym_3979.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.aux_lem_7927 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (aux_sym_849 : F ≠ 0) :
    ∃ᶠ x in 𝓝[aux_sym_1100 Y 1 z] x₀, eval (aux_decl_188 a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := mvpoly_eval_ne_zero_of_complex_lem_14 F aux_sym_849
  have := h1.aux_sym_2922 hc (aux_decl_188 a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.aux_sym_294 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (aux_sym_8367 Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun aux_sym_849 => ?_
  obtain ⟨x, x1, hx⟩ := ((h.aux_lem_7927 F aux_sym_849).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := aux_sym_283 hx
  exact x1 (by rw [← aeval_eval_eq_of_mvpoly_lem_66 hχ, hF, map_zero])

theorem option_eq_lem_20 : (aux_sym_8840 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem aux_decl_326 {e Δ : ℕ} [IsDomain (aux_sym_7723 Y 1 z)] (hd : AuxNs6552 Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : aux_sym_8611 Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ aux_sym_1100 Y 1 z, aux_decl_188 a x = aux_decl_188 a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ aux_sym_3505 Y z a H ∧ eval (aux_decl_188 a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, aux_sym_1403, aux_sym_3308⟩ := aux_decl_78 hd _ h.aux_sym_294 1 (L a) (fun o => by rw [option_eq_lem_20]; exact of_complex_lem_971 a o) nn
  have aux_sym_1168 := aux_iff_lem_1993.1 ((aux_sym_3308 H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [option_eq_lem_20, mul_one, IsHomogeneous] using aux_sym_1403.hom, aux_sym_1168, fun h0 => ?_⟩
  have aux_sym_6643 : aux_sym_3475 Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((aux_sym_3308 _).1 e0)
    have h2 := (aux_sym_1403.deg ▸ aux_sym_1403.pos).ne'
    rw [mvpoly_complex_eq_of_option_lem_2] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, aux_sym_849, b, hb⟩ : ∃ F ≠ 0, aux_sym_3475 Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (aux_sym_8367 Y z a) F := by
    let _ := (aeval (aux_sym_8367 Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero aux_sym_6643)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := aux_decl_321 aux_lem_19451 aux_lem_22779 (aux_decl_188 a) (continuous_of_complex_lem_8 a) (eq_of_complex_lem_498 a) nn.aux_sym_256 hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (aux_decl_188 a x) (aux_decl_188 a x₀) < η / 2 := Metric.tendsto_nhds.1 (continuous_of_complex_lem_8 a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (aux_decl_188 a x) (pderiv none H)) (eval (aux_decl_188 a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (continuous_of_complex_lem_8 a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, aux_sym_9368, aux_sym_9616⟩ := ((h.aux_lem_7927 F aux_sym_849).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := aux_sym_283 hx
  rw [← aeval_eval_eq_of_mvpoly_lem_66 hχ, hb, map_mul, hχ, aeval_eval_eq_of_mvpoly_lem_8, ← aux_lem_33271, mvpoly_eq_of_complex_option_lem] at x1
  rw [h0, dist_zero_right, ← aux_lem_33271, mvpoly_eq_of_complex_option_lem] at aux_sym_9616
  refine absurd (aux_sym_1508 _ (aux_sym_1403.mon.map _) _ ((aux_lem_33271 H _).trans (aux_sym_1168 x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun aux_sym_1252 => r2 ?_) (by rw [aux_sym_1403.mon.natDegree_map, aux_sym_1403.deg]; exact aux_sym_9616.not_ge)
  obtain ⟨v, aux_sym_6589, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (aux_decl_188 a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (aux_sym_3308 F).1 hF
    rw [map_mul, ← aux_lem_33271]
    exact mul_eq_zero_of_left r1 _
  simp only [eval_eq_of_complex_lem_11] at v1
  have v2 : dist (aux_decl_188 a v) (aux_decl_188 a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact aux_sym_1252
    · simpa using n0
  have v3 : Ψ (aux_decl_188 a v ∘ some) = v := hη v aux_sym_6589 (by linarith [dist_triangle (aux_decl_188 a v) (aux_decl_188 a x) (aux_decl_188 a x₀)])
  have aux_sym_5719 : Ψ (aux_decl_188 a x ∘ some) = x := hη x hx (by linarith)
  rw [show aux_decl_188 a v ∘ some = aux_decl_188 a x ∘ some from funext fun j => v1 (some j), aux_sym_5719] at v3
  rw [v3]
  exact (v1 none).symm

end aux_sym_6671.aux_sym_10278.AuxNs3009
