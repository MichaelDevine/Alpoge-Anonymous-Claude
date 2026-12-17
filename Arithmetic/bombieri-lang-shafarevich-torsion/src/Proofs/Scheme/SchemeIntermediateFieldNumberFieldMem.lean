import Proofs.NumberField.NumberFieldMatrixDetDefs2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly35
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.NumberField.NumberFieldMvpolyPolyNeZero2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule32

namespace AuxNs4304

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix AuxNs2092.K

section
open aux_sym_1701 AuxNs1944 AuxNs372

private theorem number_field_mem_of_ring_hom_complex_lem {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : aux_sym_4014 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : AuxNs104 e Λ f) (y : ι → aux_sym_4014) :
    ∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs4256 K) (c u : _), (∀ i, y i ∈ K) ∧ AuxNs6098 e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := complex_finset_eq_lem_5 (prod_lem_48 h)
  let S : Set aux_sym_4014 := (s ∪ Finset.univ.image y : Finset aux_sym_4014)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.aux_lem_16956 (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', complexDef_472 f σ z w ∧ complexDef_472 f σ z' w' ∧ complexDef_472 f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (complex_prod_iff_lem (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine exists_of_complex_lem_25 h (Q := complexDef_472 f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [iff_of_complex_lem_21 h k, add_sub_add_comm]
    exact add_mem ((iff_of_complex_lem_21 h a').1 a) ((iff_of_complex_lem_21 h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem le_of_scheme_mvpoly_lem {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : AuxStruct9 Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (aux_sym_1139 : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.aux_sym_6738 (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (h_step_47882 : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := aux_decl_413 σ Y Set.univ O isClosed_univ O.2 (by simpa using h_step_47882)
  obtain ⟨w, rfl⟩ := aux_sym_1139 P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.aux_sym_3151 b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := AuxStruct9.aux_sym_6738.aux_sym_7565 c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((eval_eq_lem_43 hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (aux_sym_328.aux_lem_19921 (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((aux_sym_328.aux_lem_19921 hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open SchemeGaloisNs

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem aux_eq_lem_8475 (h : aux_sym_4990 Ω) {a : V (Fin g)} (k : aux_sym_5201 Ω a ∈ auxDef_170 Ω) : ∃ l, a = aux_sym_5846 l := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨v, aux_sym_6589⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← aux_sym_6589]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [aux_sym_5201, aux_sym_5846, aux_sym_822, mulVec, dotProduct, one_apply]

private theorem aux_eq_lem_15307 (h : aux_sym_4990 Ω) (a : V (Fin g)) : aux_sym_317 N Ω a = aux_sym_296 N Ω ((N : ℝ) • a) :=
  funext fun b => (aux_eq_lem_13289 h _ b).symm

private theorem of_number_field_ring_hom_lem_3 (h : aux_sym_4990 Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : aux_sym_4014 →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : aux_sym_6119 (Fin g) N → L} (hy : AuxNs352 i y (aux_sym_296 N Ω 0)) : aux_sym_1701.AuxNs104 e (auxDef_170 Ω) (aux_sym_7047 N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := aux_lem_1779 h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨κ, aux_sym_6518, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := aux_eq_lem_8475 h k
  have alg (b : aux_sym_6119 (Fin g) 8) : IsAlgebraic ℚ (aux_sym_1156 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : aux_sym_6119 (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : aux_sym_283 b' = aux_sym_283 b := by
      ext i <;> simp only [b', aux_sym_283, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : aux_sym_1156 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [aux_eq_lem_13289 h, aux_sym_1156, aux_sym_79, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ aux_sym_6518]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => eq_of_ring_hom_complex_lem_75 e (aux_lem_19532 h aux_sym_6518 alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : aux_decl_185 (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [aux_decl_185, aux_sym_6445.aux_eq_lem_10001, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), hP, ← h.aux_eq_lem_3278, aux_eq_lem_15307 h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ aux_sym_6518]

private theorem AuxNs6058.aux_lem_15981 {L : Type} [Field L] [NumberField L] (o : AuxNs6058 g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs4256 K) (σ : _) (m : ℕ)
      (_ : AuxNs1145 A σ g 1 N m) (P : aux_sym_3628 A (RingHom.id K)), ringHomDef_20 P := by
  have h := o.aux_sym_5808
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  have tor := of_number_field_ring_hom_lem_3 h N₀ hN e (by simpa using o.aux_sym_8965 0)
  choose y hy using fun b => eq_of_ring_hom_complex_lem_75 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := number_field_mem_of_ring_hom_complex_lem tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := of_ring_hom_complex_lem_76 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ auxDef_170 o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.aux_sym_6738 (u (aux_sym_5201 o.Ω x)).aux_decl_92 (aux_sym_317 N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (aux_sym_6445.aux_ne_zero_lem_866 _), h.aux_eq_lem_3278 N x⟩
  have aux_sym_3164 (j : ℕ) : aux_sym_317 N o.Ω (j • (N : ℝ)⁻¹ • o.a) = aux_sym_296 N o.Ω (j • o.a) := by
    rw [aux_eq_lem_15307 h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, aux_sym_6518, hκ⟩ := o.aux_sym_8965 1
  obtain ⟨Q, -, hQ⟩ := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_188 c (RingHom.id K) (e.comp (algebraMap K aux_sym_4014))
    (P := (u (aux_sym_5201 o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ aux_sym_6518)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), aux_sym_3164, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (aux_sym_6119 (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.aux_sym_3151 _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => aux_sym_317 N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O h_step_47882 => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.aux_eq_lem_3278 N a) _⟩
  · obtain ⟨n, rfl⟩ := aux_eq_lem_8475 h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [aux_sym_79, h.aux_eq_lem_8871 even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← aux_sym_6445.aux_lem_32162, aux_sym_6445.aux_eq_lem_2536]
    convert one_mul _
    convert aux_sym_6445.aux_eq_lem_5043
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, aux_eq_lem_15307 h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := le_of_scheme_mvpoly_lem c (u := fun x => (u (aux_sym_5201 o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => aux_eq_lem_15307 h x ▸ o.dense G n hG (fun j => aux_sym_3164 j ▸ k j) _) h_step_47882
  have e₁ : AuxNs372.aux_sym_3628.map A (e.comp (algebraMap K aux_sym_4014)) (RingHom.comp_id _) Q = u (aux_sym_5201 o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    AuxNs372.aux_sym_3628.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (AuxNs372.aux_sym_3628.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (schemeRingHomDef_27 (e.comp (algebraMap K aux_sym_4014)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem aux_lem_31069 : numberFieldRingHomDef_16 := by
  intro N N₀ hN
  have h_step_21241 : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := number_field_exists_lem_2 N₀ h_step_21241
  exact o.aux_lem_15981 N₀ h_step_21241

end AuxNs4304
