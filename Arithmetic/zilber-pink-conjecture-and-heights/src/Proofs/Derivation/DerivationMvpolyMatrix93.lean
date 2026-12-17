import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.P
open Matrix Complex MvPolynomial aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL complexDef_375 auxDef_628 aux_lem_30736 aux_lem_4726 aux_sym_6933)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_911)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739 det_eq_of_matrix_lem_27)
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : aux_sym_6662 A N) {ψ : A →ₐ[ℂ] A} {T T' P : aux_sym_5046 N ℂ}
def aux_sym_10091 (P : aux_sym_5046 N ℂ) : aux_sym_6662 A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem sum_eq_of_complex_lem_29 (P : aux_sym_5046 N ℂ) (a : Fin N) (x : A) : (aux_sym_10091 R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def aux_sym (f : Fin (N + 1) → A) : aux_sym_5046 (N + 1) ℂ := (R.aux_sym_9735 f).map R.ev
theorem det_eq_lem_75 (f : Fin (N + 1) → A) : R.ev (R.aux_sym_9735 f).det = (aux_sym R f).det := R.ev.map_det _
theorem alg_hom_complex_eq_lem_6 (P : aux_sym_5046 N ℂ) (f : Fin (N + 1) → A) : (aux_sym_10091 R P).aux_sym_9735 f = R.aux_sym_9735 f * (aux_sym_7739 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [aux_sym_6662.aux_sym_9735, aux_sym_7739, sum_eq_of_complex_lem_29, Algebra.smul_def, mul_comm]
theorem det_eq_of_complex_lem_2 (P : aux_sym_5046 N ℂ) (f : Fin (N + 1) → A) : ((aux_sym_10091 R P).aux_sym_9735 f).det = P.det • (R.aux_sym_9735 f).det := by
  rw [alg_hom_complex_eq_lem_6, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, det_eq_of_matrix_lem_27, one_mul, Algebra.smul_def, mul_comm]
theorem aux_lem_30637 (P : aux_sym_5046 N ℂ) (f : Fin (N + 1) → A) : aux_sym (aux_sym_10091 R P) f = aux_sym R f * aux_sym_7739 1 0 P := by
  rw [aux_sym, alg_hom_complex_eq_lem_6, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem eq_of_complex_lem_932 (z : ℂ) (f : Fin (N + 1) → A) : (R.aux_sym_9735 fun i => z • f i) = z • R.aux_sym_9735 f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem aux_decl_801 (f : Fin (N + 1) → A) (g : A) : (R.aux_sym_9735 f).det * g = ∑ r, (R.aux_sym_9735 (Function.update f r g)).det * f r ∧
    ∀ a, (R.aux_sym_9735 f).det * R.d a g = ∑ r, (R.aux_sym_9735 (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.aux_sym_9735 f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.aux_sym_9735 f).updateRow r (Fin.cons g fun p => R.d p g) = R.aux_sym_9735 (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.aux_sym_9735 f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem eq_of_complex_lem_549 (z : ℂ) : ∀ w x, R.aux_sym_3864 w (z • x) = z * R.aux_sym_3864 w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.aux_sym_3864 w) ((R.d a).map_smul z x)).trans (eq_of_complex_lem_549 z w _)
variable {R}
theorem aux_lem_27596 (h : R.Sub ψ T) (e : T * P = P * T') : (aux_sym_10091 R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [sum_eq_of_complex_lem_29, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem aux_eq_lem_5126 (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (aux_sym R fun i => ψ (f i)) = aux_sym R f * aux_sym_7739 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [aux_sym, aux_sym_6662.aux_sym_9735, aux_sym_7739, (h _).1, (h _).2, mul_comm]
theorem finset_list_eq_of_complex_lem_2 {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.aux_sym_3864 w (ψ x) = (w.map Λ).prod * R.aux_sym_3864 w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [aux_sym_6662.aux_sym_3864, aux_sym_6662.aux_sym_3864, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      eq_of_complex_lem_549, finset_list_eq_of_complex_lem_2 h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem aeval_eq_of_mvpoly_lem_45 {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ aux_sym_4014), l n = 1 ∧
    (∀ x a, aux_sym_1701 a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map aux_sym_4014.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, aux_sym_1701 (v i)) → eval v (map aux_sym_4014.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton aux_sym_4014 ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton aux_sym_4014 n0)
  have m : ∀ x a, aux_sym_1701 a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, iff_of_complex_lem_70.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (iff_of_complex_lem_70.1 (prod_mem fun i _ => _root_.pow_mem (iff_of_complex_lem_70.2 (h i)) _))]
  rfl

variable {D : AuxStruct54} {C : D.AuxNs171} (c : AuxStruct68 D) {k k' M : ℕ} {α : aux_sym_5046 D.n ℚ} {x y : aux_sym_3583 D.n ℝ} {ζ z : ℂ}
  (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347)
  (wo : aux_sym_298.complexDef_385) (wz : auxDef_628) (aux_sym_8253 : complexDef_375) (sl : SL) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685)
include aux_sym_1033
include c aux_sym_10256 in
theorem den {f d : aux_sym_3583 D.n ℝ → ℂ} (a : f ∈ aux_sym_10006 D) (b : d ∈ aux_sym_10006 D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.aux_sym_3590 p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (aux_sym_4779 aux_sym_10256 f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.aux_sym_3590 x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (continuous_lem_21 c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((aux_sym_1033 D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.aux_lem_29828⟩)) hx).resolve_right fun q => n (q y hy)
include a2 aux_sym_9575 pc hk
theorem aux_sym_7193 (p : 0 < M) (d : 3 ∣ M) (h : D.aux_sym_3590 x) (a : D.AuxNs199 D α) (Ψ : aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, aux_sym_1701 a → σ a = a) → C.AuxNs1714 σ x x' u → aux_sym_2711 M (u M) 1 → D.AuxNs199 D β → 0 < M' →
    (∀ y y', C.aux_sym_2561 σ u M' y y' → ∃ v, C.AuxNs1714 σ (aux_sym_192 D α y) (aux_sym_192 D β y') v) → σ (Ψ α x) = Ψ β x') : aux_sym_1701 (Ψ α x) := by
  haveI : Countable (aux_sym_5046 D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine aux_sym_1647 ((a2 aux_sym_4014 aux_lem_22399).2.1 _ (((Set.countable_univ.prod (aux_sym_1033 D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (iff_of_complex_lem_70.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (aux_sym_2902.auxDef_13783 C).tot M _ _ _ _ p d m _ (aux_decl_812 a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (aux_sym_2902.auxDef_13783 C) (aux_sym_2902.auxDef_13783 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (aux_sym_9575 D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (iff_of_complex_lem_70.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem aux_lem_7978 (p : 0 < M) (d : 3 ∣ M) (h : D.aux_sym_3590 x) (a : D.AuxNs199 D α) (i j : Fin (C.r M)) : aux_sym_1701 (aux_sym_138 (C.θ M) i x j) :=
  aux_sym_7193 (C := C) a2 aux_sym_1033 aux_sym_9575 pc hk p d h a (fun _ x => aux_sym_138 (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [aux_sym_138, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv aux_sym_10256 wo wz aux_sym_8253 in
theorem aux_sym_7043 (p : 0 < M) (d : 3 ∣ M) (w : AuxStruct23.aux_sym_7418 D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, aux_sym_1701 (Q.coeff ν)) ∧
      ∀ y ∈ D.X, aux_decl_357 c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, aux_sym_7635, -, z0, H⟩ := aux_decl_47 C c a2 aux_sym_10256 wo wz aux_sym_8253 p d w
  obtain ⟨l, Λ, l1, aux_sym_1247, aux_sym_2187⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (aux_sym_298.aux_sym_9507.aux_lem_7335 (D.aux_sym_5807 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have aux_sym_7538 := aux_lem_8273 (aux_lem_5968 c wo (F := aux_decl_176 C M ∘ I) fun _ => of_complex_lem_817 w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 aux_sym_7538
  obtain ⟨i, hi⟩ : ∃ i, aux_decl_176 C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ aux_sym_4150)
  refine ⟨_, (aux_sym_2187 R).1 _ r1, fun ν => by rw [coeff_map]; exact iff_of_complex_lem_70.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c aux_sym_10256 aux_sym_1033 (f := fun x => aux_decl_357 c (aux_decl_176 C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map aux_sym_4014.subtype (Λ R))) (d := aux_decl_176 C M i)
      (sub_mem aux_sym_7538.1 ((aux_sym_10006 D).smul_mem (aux_sym_911 (C.base M p d).1.aux_sym_5811 _) z⁻¹)) (of_complex_lem_817 w i).1 aux_sym_4150 hi (fun x h n => ?_) y hy)⟩
  have al := aux_sym_7193 (C := C) a2 aux_sym_1033 aux_sym_9575 pc hk p d h o (fun _ x => z * aux_decl_357 c (aux_decl_176 C M ∘ I) x ^ k / aux_decl_176 C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (aux_sym_7635.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • aux_sym_138 (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : aux_decl_357 c (aux_decl_176 C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (aux_sym_4804.aux_lem_5346 q _ _)
  rw [e1, hs _ r1, mul_div_assoc, aux_decl_176, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := aux_sym_1247 z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((aux_sym_2187 R).1 _ r1), (aux_sym_2187 R).2 _ (aux_lem_7978 a2 aux_sym_1033 aux_sym_9575 pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def aux_sym_260 (α : aux_sym_5046 D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → aux_sym_3583 D.n ℝ → ℂ := Sum.elim (aux_sym_5344 C) fun i => aux_sym_273 α k (aux_sym_5344 C i)
variable (C k M) in
def aux_sym_4184 (α : aux_sym_5046 D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : aux_sym_3583 D.n ℝ) : ℂ := aux_decl_176 C M p.1 x * aux_sym_260 C k α p.2 x
theorem aux_lem_23595 (g : aux_sym_5668 C c k ζ z) (h : D.aux_sym_3590 x) (a : D.AuxNs199 D α) (i : Fin (C.r 3)) : (∀ j, aux_sym_1701 (aux_sym_260 C k α j x / aux_sym_5344 C i x)) ∧
    ∀ j, aux_sym_1701 (z * aux_sym_1749 C c k α j x / aux_sym_5344 C i x ^ ((c.N + 1) * k + 1)) := by
  have az : aux_sym_1701 ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => aux_sym_7193 (C := C) a2 aux_sym_1033 aux_sym_9575 pc hk three_pos dvd_rfl h a (fun α x => aux_sym_260 C k α j x / aux_sym_5344 C i x) ?_, fun j =>
    aux_sym_7193 (C := C) a2 aux_sym_1033 aux_sym_9575 pc hk three_pos dvd_rfl h a (fun α x => z * aux_sym_1749 C c k α j x / aux_sym_5344 C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, aux_sym_6933⟩
  · have : aux_sym_260 C k β j x' = s * σ (aux_sym_260 C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit aux_sym_1033 a2 aux_sym_9575 pc hk in
include hc ce cn in
theorem aux_eq_lem_11151 (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (w' : AuxStruct23.aux_sym_7418 D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    aux_decl_357 c (aux_sym_4184 C k M α ∘ fun r => (t, .inl (I r))) x = aux_decl_176 C M t x ^ (c.N + 1) * aux_decl_357 c (aux_decl_176 C 3 ∘ I) x :=
  aux_eq_lem_6319 c hc ce cn (F := aux_decl_176 C 3 ∘ I) hx (of_complex_lem_817 w' t).1.1 fun _ => (of_complex_lem_817 w _).1.1
include hc ce cn lv wo wz aux_sym_8253 sl
theorem aux_lem_29451 (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : AuxStruct23.aux_sym_7418 D M (C.θ M) k') (g : aux_sym_5668 C c k ζ z) (h : D.aux_sym_3590 x)
    (a : D.AuxNs199 D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    aux_sym_1701 (aux_decl_357 c (aux_sym_4184 C k M α ∘ J) x / aux_decl_357 c (aux_sym_4184 C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine aux_sym_7193 (C := C) a2 aux_sym_1033 aux_sym_9575 pc hk p d h a (fun α x => aux_decl_357 c (aux_sym_4184 C k M α ∘ J) x / aux_decl_357 c (aux_sym_4184 C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := aux_lt_lem_659 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := aux_lt_lem_659 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have h_step_25487 : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => of_complex_lem_968 lv d₃ (of_complex_lem_817 w i)
  have E := aux_sym_8253 D C c σ x x' u _ (k' + k) _ (aux_sym_4184 C k M α) (aux_sym_4184 C k M β) p₃ d₃ m (fun q => ⟨aux_lem_6664 (of_complex_lem_968 lv h_step_25487 (of_complex_lem_817 w' _))
    (Sum.rec (motive := fun j => D.AuxStruct153 _ k (aux_sym_260 C k α j)) f₀ (fun i => of_complex_lem_968 lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    aux_lem_6664 (of_complex_lem_968 lv h_step_25487 (of_complex_lem_817 w' _)) (Sum.rec (motive := fun j => D.AuxStruct153 _ k (aux_sym_260 C k β j)) f₀
      (fun i => of_complex_lem_968 lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have aux_sym_9054 := ((aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := aux_sym_9054 M h_step_25487
      obtain ⟨s, r, q⟩ := aux_sym_43 C c wz aux_sym_8253 p d w' e' ⟨v, m₁, aux_lem_30736 g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (aux_sym_9054 M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : aux_sym_260 C k β j.2 y' = s' * σ (aux_sym_260 C k α j.2 y) := Sum.rec (motive := fun j => aux_sym_260 C k β j y' = s' * σ (aux_sym_260 C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, aux_sym_4184, aux_sym_4184, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := aux_sym_43 C c wz aux_sym_8253 p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, aux_sym_6612, -, q'⟩ := aux_sym_43 C c wz aux_sym_8253 three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : aux_decl_357 c (aux_sym_4184 C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (aux_decl_357 c (aux_sym_4184 C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [aux_eq_lem_11151 c hc ce cn w w' t I h.1, aux_eq_lem_11151 c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : aux_decl_357 c (aux_sym_4184 C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [aux_lem_15327 E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) aux_sym_6612), map_div₀]

end aux_sym_6671.aux_sym_7103.P
