import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.Matrix.MatrixDetComplex85
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Polynomial.PolyMatrixDetEq44
import Proofs.Matrix.MatrixLinearMapAlgHomMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915.AuxNs3591
open aux_sym_6671 Matrix NormedSpace Filter Topology aux_sym_6671.L aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.AuxStruct26 aux_sym_6671.aux_sym_6529.AuxNs3411 aux_sym_6671.aux_sym_10278.A aux_sym_4729.K
open W (aux_sym_1372 aux_sym_11009)
open aux_sym_10278 (aux_sym_8639 AuxStruct249)
variable {D : AuxStruct54} {m n : ℕ} {Q g g' u : aux_sym_5046 D.n ℝ} {y : aux_sym_3583 D.n ℝ}

def AuxStruct196 (Q g g' : aux_sym_5046 n ℝ) : Prop := ∀ (μ : ℝ) (w : aux_sym_3583 n ℝ), gᵀ * Q = Q * g' ∧ g * g' = g' * g ∧ ((g + g') *ᵥ w = μ • w → ¬ w = 0 → 0 < μ)
theorem aux_sym_10648 (h : y ∈ D.X) (a : N.AuxNs120 D g) (k : AuxStruct196 (D.aux_sym_6532 y) g g') : g ∈ aux_sym_11009 D := by
  obtain ⟨n1, d⟩ := AuxNs406.aux_lem_415 (AuxNs406.aux_lem_7816 (aux_sym_10142 h)) (c := AuxNs406.aux_sym_822 g) (c' := AuxNs406.aux_sym_822 g') (by
    rw [AuxNs406.aux_eq_lem_5799, ← map_mul, ← map_mul]; exact congrArg _ (k 0 0).1) (by rw [← map_mul, (k 0 0).2.1, map_mul])
  have re : ∀ a ∈ AuxNs406.aux_sym_9184 (AuxNs406.aux_sym_822 g), 0 < a.re := fun a ⟨v, v0, e⟩ => by
    have e' : AuxNs406.aux_sym_822 (g + g') *ᵥ v = ((2 * a.re : ℝ) : ℂ) • v := by rw [map_add, add_mulVec, e, n1 a v e, ← add_smul, ← Complex.add_conj]; rfl
    refine pos_of_mul_pos_right (a := 2) (by_contra fun c => v0 (funext fun i => Complex.ext
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).re).2.2 (funext fun j => ?_)) c)) i)
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).im).2.2 (funext fun j => ?_)) c)) i))) zero_le_two
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e' j)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e' j)
  have z : ∀ a ∈ AuxNs406.aux_sym_9184 (AuxNs406.aux_sym_822 g), a ≠ 0 := fun a h e => (re a h).ne' (congrArg _ e)
  have ar := fun a h => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (re a h)))
  obtain ⟨Z, a1, a2⟩ := AuxNs406.aux_sym_1508 (aux_sym_10142 h) (AuxNs406.aux_lem_10617 a.2) d (ψ := Complex.log) (fun a ha b hb => (Complex.log_mul_eq_add_log_iff (z a ha) (z b hb)).2
    ⟨by linarith [(ar a ha).1, (ar b hb).1], by linarith [(ar a ha).2, (ar b hb).2]⟩) (g := 1) (fun x => by simp) (mul_one _) fun a h =>
    ⟨star a, Complex.log_conj a (by linarith [(ar a h).2, Real.pi_pos]), fun v e => by
      rw [map_one, one_mulVec, ← star_smul, ← e, AuxNs406.complex_eq_lem_92, AuxNs406.complex_eq_lem_638]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨Z, rfl⟩ := AuxNs406.aux_lem_29 a1
  exact AuxNs406.aux_lem_26493 (d.ext fun a ha v e => by rw [AuxNs406.complex_exp_eq_lem_17, a2 a v e, Complex.exp_log (z a ha), e] : AuxNs406.aux_sym_822 g = AuxNs406.aux_sym_822 (exp (ad D.L ℝ Z))) ▸ exp_mem_lem_11 Z
theorem aux_sym_7358 {S g g' : aux_sym_5046 n ℝ} (p : S.PosDef) {μ : ℝ} {w} (a : ¬ w = 0 → 0 < w ⬝ᵥ S *ᵥ g *ᵥ w ∧ 0 < w ⬝ᵥ S *ᵥ g' *ᵥ w) (e : (g + g') *ᵥ w = μ • w)
    (z : ¬ w = 0) : 0 < μ := by
  have := add_pos (a z).1 (a z).2
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact pos_of_mul_pos_left this (p.dotProduct_mulVec_pos z).le
theorem aux_sym_2220 {S : aux_sym_5046 n ℝ} (p : S.PosDef) (v w : aux_sym_3583 n ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show Sᵀ = S from p.1]
theorem aux_sym_4533 : auxDef_8347 := fun D y g g' h a b c k => aux_sym_10648 h a fun _ w => ⟨b, c, aux_sym_7358 (aux_sym_122.aux_lem_24295 h) fun z => ⟨k w z, by
  rw [mulVec_mulVec, ← b, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_sym_2220 (aux_sym_122.aux_lem_24295 h)]; exact k w z⟩⟩
variable (D Q u) in
def aux_sym_5651 : Prop := ∃ a b b' : aux_sym_5046 D.n ℝ, N.AuxNs120 D a ∧ N.AuxNs120 D b ∧ AuxStruct196 Q a a ∧ AuxStruct196 Q b b' ∧ u = a * b
theorem aux_sym_382 (h : y ∈ D.X) (m : u ∈ aux_sym_11009 D) (k : (D.aux_sym_6532 y * u + (D.aux_sym_6532 y * u)ᵀ).PosDef) : aux_sym_5651 D (D.aux_sym_6532 y) u := by
  have p := aux_sym_122.aux_lem_24295 h
  have k' : ∀ w, ¬ w = 0 → 0 < w ⬝ᵥ D.aux_sym_6532 y *ᵥ u *ᵥ w := fun w z => by
    have := k.dotProduct_mulVec_pos z
    rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (_ ᵥ* _), ← dotProduct_mulVec, ← mulVec_mulVec] at this
    linarith
  obtain ⟨v, aux_sym_2167, e, -⟩ := aux_sym_2787 h ((aux_sym_2952 m).2 y h)
  have q : (D.aux_sym_6532 y * exp (ad D.L ℝ v)).PosDef := by
    have := (aux_sym_8204.ex (aux_sym_10142 h) (Y := -v) ((mulVec_neg _ _).trans (congrArg _ aux_sym_2167))).2.2.1
    rwa [aux_eq_lem_14178, neg_neg] at this
  have aux_sym_9440 := exp_mem_lem_11 (D := D) v
  generalize exp (ad D.L ℝ v) = a at e q aux_sym_9440
  obtain ⟨b, aux_sym_9404, rfl⟩ : ∃ b ∈ aux_sym_11009 D, u = a * b := ⟨_, aux_mem_lem_2090 (aux_mem_lem_502 aux_sym_9440) m, by rw [← mul_assoc, (aux_decl_248 aux_sym_9440).1, one_mul]⟩
  have f := aux_sym_10665.P.aux_eq_lem_12043 (aux_sym_2952 aux_sym_9404).1 y
  rw [mulVec_injective_of_isUnit (.of_mul_eq_one _ (aux_decl_248 aux_sym_9440).1) ((mulVec_mulVec y a b).trans e)] at f
  refine ⟨a, b, b⁻¹, (aux_sym_2952 aux_sym_9440).1, (aux_sym_2952 aux_sym_9404).1, fun _ w => ⟨(congrArg (aᵀ * ·) p.1.symm).trans ((transpose_mul _ a).symm.trans q.1), rfl,
    aux_sym_7358 p fun z => and_self_iff.2 (mulVec_mulVec w _ a ▸ q.dotProduct_mulVec_pos z)⟩, fun _ w => ⟨(congrArg (bᵀ * ·) f).trans (by
      rw [← mul_assoc, ← transpose_mul, (aux_decl_248 aux_sym_9404).2, transpose_one, one_mul]), (aux_decl_248 aux_sym_9404).1.trans (aux_decl_248 aux_sym_9404).2.symm, aux_sym_7358 q fun z => ⟨?_, ?_⟩⟩, rfl⟩
  · simpa only [← mulVec_mulVec] using k' w z
  have := k' (b⁻¹ *ᵥ w) fun c => z (by rw [← one_mulVec w, ← (aux_decl_248 aux_sym_9404).1, ← mulVec_mulVec, c, mulVec_zero])
  rwa [mulVec_mulVec w, mul_assoc, (aux_decl_248 aux_sym_9404).1, mul_one, mulVec_mulVec, aux_sym_2220 q] at this
theorem eventually_nhds_eq_lem (A : aux_sym_5046 m ℝ) : ∀ᶠ B in 𝓝 A, ∃ P Q, A = P * B * Q := by
  obtain ⟨r, e⟩ := (toLin' A).rangeRestrict.exists_rightInverse_of_surjective (toLin' A).range_rangeRestrict
  obtain ⟨b, rfl⟩ := r.exists_extend
  obtain ⟨b, rfl⟩ := toLin'.surjective b
  have i : A * (b * A) = A := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨_, v, rfl⟩)
  refine (((show Continuous fun B : aux_sym_5046 m ℝ => 1 + b * (B - A) by fun_prop).matrix_det.tendsto' A 1 (by simp)).eventually_ne one_ne_zero).mono
    fun B h => ⟨A * (1 + b * (B - A))⁻¹ * b, b * A, ?_⟩
  rw [mul_assoc, mul_assoc, show b * (B * (b * A)) = (1 + b * (B - A)) * (b * A) by
    rw [add_mul, one_mul, mul_assoc, sub_mul, i, mul_sub, add_sub_cancel], mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit, i]
section
variable (r : Fin n → aux_sym_5046 m ℝ) (ψ a : aux_sym_5046 m ℝ) (t : aux_sym_5046 n ℝ)
def aux_sym_9732 (Y : aux_sym_5046 m ℝ) : Prop := ∀ x : aux_sym_3583 n ℝ, Y * a = a * Y ∧ (t *ᵥ x = x → Y * ∑ k, x k • r k = (∑ k, x k • r k) * Y)
def aux_sym_1212 (E : aux_sym_5046 m ℝ) : Prop := ∀ Y : aux_sym_5046 m ℝ, E * E = E ∧ aux_sym_9732 r a t E ∧ (aux_sym_9732 r a t Y → E * Y = Y * E)
def aux_sym_10258 (h : aux_sym_5046 n ℝ) (A : aux_sym_5046 m ℝ) : Prop := ∀ x : aux_sym_3583 n ℝ, Aᵀ * ψ * A = ψ ∧ A * a = a * A ∧ A * ∑ k, x k • r k = (∑ k, (h *ᵥ x) k • r k) * A
end
variable (D Q) in
def aux_sym_3475 (r : Fin D.n → aux_sym_5046 m ℝ) (ψ a : aux_sym_5046 m ℝ) (t : Fin 2 → aux_sym_5046 D.n ℝ) (c : ℝ) : Prop := ∀ l : Fin 2 → aux_sym_5046 D.n ℝ,
  (∀ i, N.AuxNs120 D (l i) ∧ l i * l i = 1 ∧ ∀ w : aux_sym_3583 D.n ℝ, c * ((l i - t i) *ᵥ w) ⬝ᵥ Q *ᵥ (l i - t i) *ᵥ w ≤ w ⬝ᵥ Q *ᵥ w) →
    ∃ (u : Fin 2 → aux_sym_5046 D.n ℝ) (U : Fin 2 → aux_sym_5046 m ℝ) (V : aux_sym_5046 m ℝ), (∀ i, aux_sym_5651 D Q (u i) ∧ aux_sym_10258 r ψ a (u i) (U i) ∧ l i * u i = u i * t i) ∧
      V * U 1 = 1 ∧ ∀ N E : aux_sym_5046 m ℝ, aux_sym_1212 r a (t 0) N → aux_sym_1212 r a (t 1) E → ∃ P P' : aux_sym_5046 m ℝ, E * N = P * (E * V * U 0 * N) * P'
section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : K.Sc) [aux_sym_5171 auxDef_4665 s] [K.aux_sym_9112 s D.L 0] [aux_sym_2733 s m 0] (Q) (r : Fin D.n → aux_sym_5046 m ℝ) (ψ a : aux_sym_5046 m ℝ) [aux_sym_8737 ℝ s Q 20] [aux_sym_8737 ℝ s r 0] [aux_sym_8737 ℝ s ψ 0] [aux_sym_8737 ℝ s a 0]
theorem aux_sym_1596 : aux_sym_7622 auxDef_4665 s (fun _ u => aux_sym_5651 D Q u) 90 := by
  have : aux_sym_7622 auxDef_4665 s (fun _ (p : aux_sym_5046 D.n ℝ × aux_sym_5046 D.n ℝ) => AuxStruct196 Q p.1 p.2) 40 := by unfold AuxStruct196; exact aux_sym_7622.up inferInstance (by decide)
  have := this.comp₂
  unfold aux_sym_5651; exact aux_sym_7622.up inferInstance (by decide)
theorem aux_sym_9486 (t : aux_sym_5046 D.n ℝ) [aux_sym_8737 ℝ s t 0] : aux_sym_7622 auxDef_4665 s (fun _ E => aux_sym_1212 r a t E) 90 := by
  have : aux_sym_7622 auxDef_4665 s (fun _ Y => aux_sym_9732 r a t Y) 40 := by unfold aux_sym_9732; exact aux_sym_7622.up inferInstance (by decide)
  have := this.comp
  unfold aux_sym_1212; exact aux_sym_7622.up inferInstance (by decide)
theorem aux_sym_2935 (t : Fin 2 → aux_sym_5046 D.n ℝ) [aux_sym_8737 ℝ s t 0] : aux_sym_7622 auxDef_4665 s (fun _ c => aux_sym_3475 D Q r ψ a t c) 200 := by
  have : aux_sym_7622 auxDef_4665 s (fun _ (p : aux_sym_5046 D.n ℝ × aux_sym_5046 m ℝ) => aux_sym_10258 r ψ a p.1 p.2) 40 := by unfold aux_sym_10258; exact aux_sym_7622.up inferInstance (by decide)
  have := this.comp₂
  have := (aux_sym_1596 Q s).comp
  have := fun i => (aux_sym_9486 s r a (t i)).comp
  unfold aux_sym_3475; exact aux_sym_7622.up inferInstance (by decide)
end
variable {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z A : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ} (d : AuxStruct249 ρ ψ a y z t e)
theorem aux_sym_1289 {t Y} : aux_sym_9732 (fun i => aux_sym_1372 (ρ i)) (aux_sym_1372 a) (aux_sym_1372 t) Y ↔ aux_sym_1100 ρ a Y t := ⟨fun h => ⟨(h 0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
include d
theorem aux_sym_5026 (i) : aux_sym_10665.aux_sym_4497 D (aux_sym_1372 (t i)) :=
  ⟨⟨isUnit_det_of_right_inverse (aux_decl_268 d.pair.1 i), aux_eq_lem_6556 (d.pair.1.inv i).1.2.2⟩, (d.pair.1.inv i).1.2.2.2⟩
theorem aux_decl_329 {i} (h : g ∈ aux_sym_11009 D) (k : g * aux_sym_1372 (t i) = aux_sym_1372 (t i) * g) (u : Lift ρ ψ a g A) :
    aux_sym_1212 (fun i => aux_sym_1372 (ρ i)) (aux_sym_1372 a) (aux_sym_1372 (t i)) (A * aux_sym_1372 (e i) * A⁻¹) := fun Y => by
  have q := d.pair.1
  refine ⟨aux_sym_8941 q u i, aux_sym_1289.2 ((show aux_sym_1100 ρ a (aux_sym_1372 (e i)) (t i) from ⟨aux_sym_10896 q i, fun x f => ((AuxNs502.aux_iff_lem_1914 (R := ℝ) q i x).1 f).symm⟩).aux_sym_4629 u (aux_lem_32772 q h u)
    (aux_decl_248 h).1 (aux_sym_7539 (aux_decl_248 h).2 k)), fun z => ?_⟩
  replace z := (aux_sym_1289.1 z).aux_sym_4629 (aux_lem_32772 q h u) u (aux_decl_248 h).2 k
  have : aux_sym_1372 (e i) * _ = _ * aux_sym_1372 (e i) := mem_of_submodule_lem_122 (W := (Subalgebra.centralizer ℝ {aux_sym_1372 (e i)}).toSubmodule)
    (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
      rintro _ rfl
      exact Commute.map (d.aux_sym_5619 i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm aux_sym_8297) (x := A⁻¹ * Y * A) (by
      rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
      exacts [z.1, show _ * aux_sym_1372 _ = aux_sym_1372 _ * _ from sum_eq_lem_835 (ρ := ρ) x ▸ z.2 _ ((eq_of_matrix_lem_481 _ x).trans (congrArg aux_sym_8218 f))]) _ rfl
  simpa only [mul_assoc, (aux_lem_29857 q u).2.1, mul_one, ← mul_assoc A A⁻¹, one_mul] using congrArg (A * · * A⁻¹) this
theorem aux_sym_3399 : ∀ᶠ c in atTop, aux_sym_3475 D (D.aux_sym_6532 y) (fun i => aux_sym_1372 (ρ i)) (aux_sym_1372 ψ) (aux_sym_1372 a) (fun i => aux_sym_1372 (t i)) c := by
  have q := d.pair.1
  have hy := d.cut.aux_sym_10990.2.2.2
  have p := aux_sym_122.aux_lem_24295 hy
  have aux_sym_4494 := fun i => aux_lem_22863 (S := {E | aux_sym_1212 (fun i => aux_sym_1372 (ρ i)) (aux_sym_1372 a) (aux_sym_1372 (t i)) E}) (fun _ h => (h 0).1) fun _ h y k => (h y).2.2 (k 0).2.1
  have c := (aux_sym_3178 ρ).continuous_of_finiteDimensional
  obtain ⟨h_step_47882, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (aux_sym_4494 0)).2 fun N _ => (eventually_all_finite (aux_sym_4494 1)).2 fun E _ =>
    ((show Continuous fun x : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => E * exp (-aux_sym_3178 ρ x.2) * exp (aux_sym_3178 ρ x.1) * N from ((continuous_const.mul
      (continuous_exp_lem.comp (c.comp continuous_snd).neg)).mul (continuous_exp_lem.comp (c.comp continuous_fst))).mul continuous_const).tendsto'
        (0, 0) (E * N) (by simp)).eventually (eventually_nhds_eq_lem _))
  choose η aux_sym_5940 hη using fun i => aux_sym_3427 p (aux_sym_4583 (aux_sym_5026 d i) (aux_decl_268 q i) ((aux_sym_3679 (inter_mem h₀ h₁)).and
    (((show Continuous fun u : aux_sym_5046 D.n ℝ => D.aux_sym_6532 y * u + (D.aux_sym_6532 y * u)ᵀ by fun_prop).tendsto' 1 _ (by
      rw [mul_one, show (D.aux_sym_6532 y)ᵀ = _ from p.1])).eventually (aux_sym_4958.eventually_nhds_eq_of_matrix_lem (p.add p)))))
  refine (eventually_all.2 fun i => eventually_ge_atTop (η i)⁻¹).mono fun c k l h => ?_
  choose u o e using fun i => hη i _ (fun w => (inv_mul_le_iff₀ (aux_sym_5940 i)).1 ((mul_le_mul_of_nonneg_right (k i) (aux_sym_7990.aux_le_lem_9115 hy _)).trans
    ((h i).2.2 w))) (h i).1 (h i).2.1
  choose x o' e' using fun i => (o i).2.1 (aux_sym_2952 (o i).1).1
  exact ⟨u, fun i => exp (aux_sym_248 ρ (x i)), exp (-aux_sym_248 ρ (x 1)), fun i => ⟨aux_sym_382 hy (o i).1 ((o i).2.2 (by
    rw [transpose_add, transpose_transpose, add_comm])), fun w => have := e' i ▸ exp_lem_3 q (x i); ⟨this.1, this.2.1, this.2.2 w⟩, e i⟩,
    mul_eq_one_comm.1 (exp_eq_lem_88 _), fun N E a b => hO (Set.mk_mem_prod (o' 0).1 (o' 1).2) N a E b⟩

omit d in
theorem aux_sym_36 {F : ℕ → ℕ} (aux_sym_8744 : AuxStruct114 F) : auxDef_8522 F := fun D m ρ ψ a y z t e R b sl aux_sym_6506 ay al d => by
  have : K.aux_sym_9112 (aux_sym_4813 b) D.L 0 := ⟨⟨sl.1, fun i j k => show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using sl.2 i j k⟩⟩
  have : aux_sym_2733 (aux_sym_4813 b) m 0 := ⟨aux_sym_6506⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 b) y 0 := ⟨ay⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 b) (D.aux_sym_6532 y) 20 := ⟨aux_sym_13 (aux_sym_4813 b) 20⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 b) (fun i => aux_sym_1372 (ρ i)) 0 := ⟨fun j => al (.inl j)⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 b) (aux_sym_1372 ψ) 0 := ⟨fun j => al (.inr (.inl j))⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 b) (aux_sym_1372 a) 0 := ⟨fun j => al (.inr (.inr (.inl j)))⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 b) (fun i => aux_sym_1372 (t i)) 0 := ⟨fun j => al (.inr (.inr (.inr (.inl j))))⟩
  have aux_sym_4184 := (AuxNs366.aux_sym_7026 (aux_sym_4729.A 1 R) (b.trans (lt_ack_right 6 R).le)).1 _ (aux_lem_3209 b (h := aux_sym_2935 _ (aux_sym_4813 b) _ _ _ _)) (aux_sym_3399 d).frequently (F R) (Nat.cast_le.2
    ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by omega : 2 ≤ 9) R).trans (aux_sym_8744.le R)))
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  refine ⟨p, mp, p0, pp, fun g A h => ?_⟩
  obtain ⟨u, U, V, k, aux_sym_1850, r₄⟩ := aux_sym_4184 (fun i => g i * aux_sym_1372 (t i) * (g i)⁻¹) fun i => by
    have m := (h i).1
    have s : g i * aux_sym_1372 (t i) * (g i)⁻¹ * (g i * aux_sym_1372 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (aux_decl_248 m).2, one_mul, mul_assoc, ← mul_assoc (aux_sym_1372 _), aux_decl_268 q, one_mul, (aux_decl_248 m).1]
    exact ⟨⟨isUnit_det_of_right_inverse s, aux_sym_10576.mul (aux_sym_10576.mul (aux_sym_2952 m).1.2 (aux_sym_5026 d i).1.2) (aux_sym_2952 (aux_mem_lem_502 m)).1.2⟩, s, (h i).2.2⟩
  have mu : ∀ i, u i ∈ aux_sym_11009 D := fun i => let ⟨_, _, _, a, b, c, f, e⟩ := (k i).1
    e ▸ aux_mem_lem_2090 (aux_sym_10648 d.cut.aux_sym_10990.2.2.2 a c) (aux_sym_10648 d.cut.aux_sym_10990.2.2.2 b f)
  have aux_sym_6587 : ∀ i, Lift ρ ψ a (u i) (U i) := fun i => ⟨((k i).2.1 0).1, ((k i).2.1 0).2.1, fun x => ((k i).2.1 x).2.2⟩
  obtain ⟨c, C, w⟩ : ∃ (c : Fin 2 → _) (C : Fin 2 → _), ∀ i, c i ∈ aux_sym_11009 D ∧ c i * aux_sym_1372 (t i) = aux_sym_1372 (t i) * c i ∧ Lift ρ ψ a (c i) (C i) ∧ A i = U i * C i :=
    ⟨_, _, fun i => ⟨aux_mem_lem_2090 (aux_mem_lem_502 (mu i)) (h i).1, by
      rw [← mul_assoc, ← aux_sym_7539 (aux_decl_248 (mu i)).2 (k i).2.2.symm, mul_assoc, mul_assoc, mul_assoc, (aux_decl_248 (h i).1).2, mul_one],
      aux_lem_264 (aux_lem_32772 q (mu i) (aux_sym_6587 i)) (h i).2.1, by rw [← mul_assoc, (aux_lem_29857 q (aux_sym_6587 i)).2.1, one_mul]⟩⟩
  choose aux_sym_9701 k v e₁ using w
  have r₁ := aux_sym_5442 (E := fun i => aux_sym_1372 (e i)) (fun i => (aux_lem_29857 q (v i)).1) (aux_sym_6257 (v 0).2.1 mp)
  have r₂ := aux_sym_5442 (E := fun i => C i * aux_sym_1372 (e i) * (C i)⁻¹) (fun i => (aux_lem_29857 q (aux_sym_6587 i)).1) (aux_sym_6257 (aux_sym_6587 0).2.1 mp)
  have r₃ := gen c C fun i => ⟨aux_sym_9701 i, k i, .of_mul_eq_one _ (aux_lem_29857 q (v i)).2.1, (v i).2.1, fun j => by
    rw [← aux_eq_lem_2489, (v i).2.2, mulVec_single_one]; rfl⟩
  have c₀ := aux_decl_329 d (aux_sym_9701 0) (k 0) (v 0)
  obtain ⟨P, P', r₅⟩ := r₄ (C 0 * aux_sym_1372 (e 0) * (C 0)⁻¹ * p) _ (fun Y => by
    generalize C 0 * aux_sym_1372 (e 0) * (C 0)⁻¹ = E at c₀
    have z := aux_sym_1289.1 (c₀ 0).2.1
    exact ⟨by rw [mul_assoc, ← mul_assoc p, ← aux_sym_6257 z.1 mp, mul_assoc _ p, pp, ← mul_assoc, (c₀ 0).1], aux_sym_1289.2 ⟨z.1.mul_left (aux_sym_6257 rfl mp).symm,
      fun x f => (z.2 x f).mul_left (aux_sym_6257 (aux_lem_7826 q x) mp).symm⟩, fun k => Commute.mul_left ((c₀ Y).2.2 k) (aux_sym_6257 (k 0).1 mp).symm⟩)
    (aux_decl_329 d (aux_sym_9701 1) (k 1) (v 1))
  have r₆ := (congrArg rank r₅).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [e₁, Matrix.mul_inv_rev, ← inv_eq_left_inv aux_sym_1850, mul_assoc] at r₁ r₂ r₃ r₆ ⊢
  omega

end aux_sym_4729.AuxNs915.AuxNs3591
