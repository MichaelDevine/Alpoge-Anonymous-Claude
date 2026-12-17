import Proofs.Matrix.MatrixZmodComplexEq8
import Proofs.Matrix.MatrixLinearMapSubgroup2
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Z.AuxNs34
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138 aux_sym_4014)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006)
variable {M k l : ℕ} {D : AuxStruct54} {α : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {x y : aux_sym_3583 D.n ℝ} {f f' : aux_sym_3583 D.n ℝ → ℂ} {ι ι' : Type}

def aux_sym_1100 (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem aux_sym_1100.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : aux_sym_1100 E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    aux_sym_1100 E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem aux_sym_1100.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : aux_sym_1100 E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem aux_eq_lem_10476 [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem aux_eq_lem_8349 (θ : aux_sym_3583 D.n ℝ → ι → ℂ) (c₀ : ι) (x : aux_sym_3583 D.n ℝ) : aux_sym_138 θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem aux_lem_18162 [Fintype ι] {θ : aux_sym_3583 D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : aux_sym_1100 {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = aux_sym_138 θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = aux_sym_138 θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [aux_eq_lem_8349, aux_eq_lem_10476 a, b x m, mul_zero])
  exact ⟨x, m, (aux_lem_28682 p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (aux_lem_26092 p c₀ b)⟩

theorem aux_lem_6664 (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M l f') : D.AuxStruct153 M (k + l) fun y => f y * f' y :=
  ⟨(aux_sym_10006 D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem aux_sym_7250 (h : D.AuxStruct153 M k f) (l : ℕ) : D.AuxStruct153 M (k * l) fun y => f y ^ l :=
  ⟨(aux_sym_10006 D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : auxDef_10560) (c : AuxStruct68 D) (I : D.AuxNs199 D α) (L : ∀ γ ∈ D.aux_sym_5807 M, ∃ δ ∈ D.aux_sym_5807 3, α * aux_sym_5088 γ = aux_sym_5088 δ * α)
include cn c I L
theorem aux_lem_12434 (h : D.AuxStruct153 3 k f) : D.AuxStruct153 M k (aux_sym_2962.aux_sym_120 D (aux_sym_4062 α) k f) := by
  refine ⟨aux_sym_2962.K.aux_mem_lem_2018 cn aux_lem_25823 aux_lem_31058 c (aux_sym_2962.K.aux_lem_963 I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : aux_sym_5527 D.n, (aux_sym_7426 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (aux_sym_4062 A).map ofRealHom) e
  simp only [aux_eq_lem_15563, aux_eq_lem_9447, Matrix.map_mul] at e0
  have e1 := ((aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_27576 cn g) m).2 _).symm.trans ((congrArg (D.aux_sym_9256 · y) e0).trans
    ((aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_963 I) m).2 _))
  have e2 : D.aux_sym_9256 ((aux_sym_4062 α).map ofReal) (aux_sym_47 γ y) * D.aux_sym_9256 (γ.1.map Int.cast) y =
      D.aux_sym_9256 (δ.1.map Int.cast) (aux_sym_192 D α y) * D.aux_sym_9256 ((aux_sym_4062 α).map ofReal) y := by rw [← z, ← z]; exact e1
  have aux_sym_7858 : aux_sym_192 D α (aux_sym_47 γ y) = aux_sym_47 δ (aux_sym_192 D α y) := by rw [← aux_eq_lem_7574, ← aux_eq_lem_7574, ← aux_lem_29333, e, aux_lem_29333]
  change f (aux_sym_192 D α (aux_sym_47 γ y)) / _ = _ * (f (aux_sym_192 D α y) / _)
  rw [aux_sym_7858, h.2 δ d _ (aux_sym_5080 I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_963 I) (aux_sym_3705 g m)).1)
    (pow_ne_zero _ (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_963 I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem eq_of_complex_lem_720 (C : D.AuxNs171) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : aux_sym_1100 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = aux_sym_138 (C.θ M) c₀ x ∧ e ∘ .inr = aux_sym_138 (C.θ 3) a (aux_sym_192 D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = aux_sym_138 (C.θ M) c₀ x) : z ∘ .inr = aux_sym_138 (C.θ 3) a (aux_sym_192 D α x) := by
  obtain ⟨k, -, h3⟩ := (aux_sym_5404 C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 aux_sym_7414).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => aux_lem_12434 cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B aux_sym_8407 aux_sym_6691 using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    aux_lem_6664 (aux_sym_7250 (f a) K) (f b))
  have aux_sym_5270 : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (aux_sym_138 (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (aux_sym_192 D α x) a ^ K * C.θ 3 (aux_sym_192 D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_963 I) m).1))), fun a b => by
        rw [aux_eq_lem_8349, aux_eq_lem_10476 (aux_sym_8407 a b), ← aux_sym_6691 a b x m]
        change _ * ((C.θ 3 (aux_sym_192 D α x) a / _) ^ K * (C.θ 3 (aux_sym_192 D α x) b / _)) = _
        generalize D.aux_sym_9256 ((aux_sym_4062 α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (aux_sym_192 D α x) s ^ K * C.θ 3 (aux_sym_192 D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (aux_sym_192 D α x) s' ^ K * C.θ 3 (aux_sym_192 D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, aux_sym_5952⟩ := aux_sym_5270 x m n
      simp only [map_mul, eval_rename, e, e', aux_sym_5952, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, aux_sym_9461, aux_sym_5952⟩ := aux_sym_5270 x m n
    simp only [map_mul, eval_rename, e, aux_sym_5952, mul_assoc J] at this
    exact mul_left_cancel₀ aux_sym_9461 this
  funext b
  change z (.inr b) = C.θ 3 (aux_sym_192 D α x) b / C.θ 3 (aux_sym_192 D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne _ (aux_sym_5080 I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have aux_sym_1252 := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 aux_sym_1252
  generalize C.θ 3 (aux_sym_192 D α x) = w at r1 r2 aux_sym_1252 s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at aux_sym_1252
    rw [o, div_zero]
    exact (mul_eq_zero.1 aux_sym_1252).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.AuxNs171) {σ : ℂ ≃+* ℂ}
theorem aux_mem_lem_1129 (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) : C.ζ M ∈ aux_sym_4014 := mem_algebraicClosure_iff.2 (C.base M M0 aux_sym_7414).2
theorem of_complex_lem_913 {θ : aux_sym_3583 D.n ℝ → ι → ℂ} (h : aux_sym_9078.F.AuxNs39 D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (aux_lem_28682 h.2.2 a).trans (map_ne_zero σ)
theorem eq_of_complex_lem_246 {θ : aux_sym_3583 D.n ℝ → ι → ℂ} (h : aux_sym_9078.F.AuxNs39 D.X θ σ x y) (a b : ι) : σ (aux_sym_138 θ a x b) = aux_sym_138 θ a y b :=
  (map_div₀ σ _ _).trans (aux_lem_26092 h.2.2 a b).symm
theorem aux_lem_12954 (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (aux_sym_2634 : σ (C.ζ 3) = C.ζ 3) (aux_sym_10683 : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (aux_sym_138 (C.θ 3) c₁ x i) = aux_sym_138 (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.aux_sym_5807 3, ∃ u, C.AuxNs1714 σ x (aux_sym_47 γ x) u ∧ aux_sym_2711 M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 aux_sym_7414 aux_sym_10683).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl aux_sym_2634).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((aux_sym_5404 C).sep _ m _ j.2.1).1 (aux_sym_4935 n ((of_complex_lem_913 j _).2 n) fun i => (eq_of_complex_lem_246 j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem aux_sym_5807 (cn : auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_4629 : ringHomComplexEvalDef_2) (ga : AuxNs6879) : AuxNs4880 := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have aux_sym_7414 := aux_sym_162 L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : aux_sym_1100 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = aux_sym_36 C M 𝒜 c₀ x} y := fun P h => hy P (aux_sym_4629 _ _ P fun σ s => by
      have aux_sym_10683 := s _ (aux_mem_lem_1129 C L.1 aux_sym_7414)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 aux_sym_7414 aux_sym_10683).1 p m
      have j := (C.ex M σ L.1 aux_sym_7414 aux_sym_10683).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (of_complex_lem_913 j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (aux_mem_lem_1129 C three_pos dvd_rfl)) aux_sym_10683 a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := aux_lem_18162 (C.base M L.1 aux_sym_7414).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (eq_of_complex_lem_720 cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 aux_sym_7414 (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, aux_sym_138 (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (aux_sym_138 (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (aux_sym_138 (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (aux_sym_138 (C.θ 3) c₁ p)) = F at *
    haveI : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (aux_sym_36 C M 𝒜 c₀ p j) := (aux_sym_1524 (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : aux_sym_5527 D.n => aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have aux_sym_2634 := s _ (z 3 three_pos dvd_rfl)
          have aux_sym_10683 := s _ (z M L.1 aux_sym_7414)
          obtain ⟨γ, -, u, a1, a2⟩ := aux_lem_12954 C L.1 aux_sym_7414 aux_sym_2634 aux_sym_10683 m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L aux_sym_2634 aux_sym_10683 a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end aux_sym_6671.Z.AuxNs34
