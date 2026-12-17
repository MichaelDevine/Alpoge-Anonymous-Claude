import Proofs.Padic.PadicMatrixZmodIff
import Proofs.IntermediateField.IntermediateFieldValuationRingHomEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p M M' d d' : ℕ} {y y' y'' z z' : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ} {γ γ' : aux_sym_5527 D.n}
  {a a' a'' b k k' η : aux_sym_5046 D.n (aux_sym_1633 p)}
def subringComplexDef_5 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ d α, aux_sym_10430 D D d α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.aux_sym_7508 x y E →
  ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 α = g * E
theorem aux_sym_6933 : normDef_41 M a a := aux_sym_2605.2 fun _ => aux_lem_8454 (norm_nonneg _)
theorem aux_lem_4726 (h : normDef_41 M a b) : normDef_41 M b a := aux_sym_2605.2 fun q => (aux_sym_2605.1 h q).symm
theorem aux_lem_30736 (h : normDef_41 M a b) (h' : normDef_41 M b k) : normDef_41 M a k := aux_sym_2605.2 fun q => (aux_sym_2605.1 h q).trans (aux_sym_2605.1 h' q)
theorem aux_lem_7756 (l : M ∣ M') (h : normDef_41 M' a b) : normDef_41 M a b := aux_sym_2605.2 fun q => (aux_sym_2605.1 h q).mono (aux_sym_7175 q l)
theorem aux_lem_25963 (i : ∀ q, aux_sym_2031 q 1 k) (h : normDef_41 M a b) : normDef_41 M (k * a) (k * b) := aux_sym_2605.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (aux_sym_2605.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem aux_lem_707 (i : ∀ q, aux_sym_2031 q 1 k) (h : normDef_41 M a b) : normDef_41 M (a * k) (b * k) := aux_sym_2605.2 fun q => by
  rw [← sub_mul]; exact ((aux_sym_2605.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem of_norm_lem_9 (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : auxDef_9580 p, aux_sym_2031 q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : auxDef_9580 p, aux_sym_2031 q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : normDef_41 (M * (d * d')) a b) : normDef_41 M (k * (a * η)) (k * (b * η)) := aux_sym_2605.2 fun q => by
  have := (aux_sym_3122 q d0).ne'
  have := (aux_sym_3122 q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((aux_sym_2605.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem aux_sym_10662 (γ γ' : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (γ * γ') y = aux_sym_47 γ (aux_sym_47 γ' y) := by
  rw [← aux_eq_lem_2869, ← aux_eq_lem_2869, ← aux_eq_lem_2869, aux_lem_23664, aux_lem_12298]
theorem aux_eq_lem_11171 : aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 := L.aux_eq_lem_9070
theorem aux_sym_324 (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (1 : aux_sym_5527 D.n) y = y := by rw [← aux_eq_lem_2869, aux_eq_lem_11171, aux_lem_7875]
theorem aux_sym_3653 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324]
theorem aux_eq_lem_10897 (γ : aux_sym_5527 D.n) (a : aux_sym_5046 D.n (aux_sym_1633 p)) : aux_sym_4055 p (aux_sym_5088 γ⁻¹) * (aux_sym_4055 p (aux_sym_5088 γ) * a) = a := by
  rw [← mul_assoc, ← aux_eq_lem_7517, ← aux_lem_23664, inv_mul_cancel, aux_eq_lem_11171, aux_eq_lem_7028, one_mul]
theorem aux_eq_lem_4216 (h : aux_sym_10430 D D d α) : aux_decl_38 α * aux_decl_38 α⁻¹ = 1 := by rw [← aux_eq_lem_12289, aux_eq_lem_8832 h, aux_eq_lem_8533]
theorem aux_eq_lem_10626 (h : aux_sym_10430 D D d α) : aux_decl_38 α⁻¹ * aux_decl_38 α = 1 := by rw [← aux_eq_lem_12289, aux_eq_lem_14076 h, aux_eq_lem_8533]
def aux_sym_10607 (y : aux_sym_3583 D.n ℝ) (a : aux_sym_5046 D.n (aux_sym_1633 p)) (y' : aux_sym_3583 D.n ℝ) (a' : aux_sym_5046 D.n (aux_sym_1633 p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ y' = aux_sym_79 α y ∧ a' = aux_sym_4055 p α * a
theorem aux_sym_10607.aux_sym_169 : aux_sym_10607 y a y a := ⟨1, 1, Nat.coprime_one_left p, aux_lem_5485, (aux_lem_7875 y).symm, by rw [aux_eq_lem_7028, one_mul]⟩
theorem aux_sym_10607.symm (h : aux_sym_10607 y a y' a') : aux_sym_10607 y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, aux_lem_33225 h, by rw [← aux_lem_12298, aux_eq_lem_14076 h, aux_lem_7875], by rw [← mul_assoc, aux_eq_lem_12667 h, one_mul]⟩
theorem aux_sym_10607.trans (h : aux_sym_10607 y a y' a') (h' : aux_sym_10607 y' a' y'' a'') : aux_sym_10607 y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, aux_lem_5129 h' h, (aux_lem_12298 _ _ _).symm, by rw [aux_eq_lem_7517, mul_assoc]⟩
theorem aux_sym_10607.aux_decl_212 (h : aux_sym_10607 y a y' a') (η) : aux_sym_10607 y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : AuxNs6498.aux_sym_360 p}
theorem aux_lem_31002 (h : auxDef_8790 v C y) : aux_sym_5458 v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem aux_lem_32588 (h : aux_sym_5458 v C M 0 y y') : aux_sym_5458 v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem aux_lem_7191 (h : aux_sym_5458 v C M 0 y y') : auxDef_8790 v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem aux_mem_lem_249 (h : auxDef_8790 v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem aux_lem_29261 (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : aux_sym_5458 v C M' 0 y y') : aux_sym_5458 v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨aux_sym_10111 l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', aux_sym_5336, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (aux_sym_10111 l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5336.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', aux_sym_1323, aux_sym_1492⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, aux_sym_1323, by rw [← aux_sym_1492 _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← aux_sym_1492 y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def aux_sym_2934 {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem aux_sym_2934.aux_decl_419 (h : aux_sym_2934 x x') (h' : aux_sym_2934 x x'') : aux_sym_2934 x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem aux_sym_2934.aux_sym_169 : aux_sym_2934 x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : AuxNs6498.AuxNs38} {c : AuxStruct121 v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem aux_lem_8419 (h : c.aux_sym_7508 x y E) : auxDef_8790 v C y := (c.fr _ _ _ h).1
theorem aux_lem_23106 (h : c.aux_sym_7508 x y E) (h' : c.aux_sym_7508 x' y' E') (n : aux_sym_2934 x x') : aux_sym_5458 v C M 0 y y' :=
  (c.aux_sym_8326 x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.aux_sym_8326 x' y' E' h' y').1 (aux_lem_31002 (aux_lem_8419 h'))).unique ⟨u.1, n.aux_decl_419 u.2⟩ ⟨⟨E', h'⟩, aux_sym_2934.aux_sym_169⟩⟩
theorem aux_exists_lem_35 (h : c.aux_sym_7508 x y E) (n : aux_sym_5458 v C M 0 y y') : ∃ x' E', c.aux_sym_7508 x' y' E' ∧ aux_sym_2934 x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.aux_sym_8326 x y E h y').1 n; ⟨x', E', a, b⟩
theorem aux_lem_19496 (g : γ ∈ D.aux_sym_5807 M) (h : c.aux_sym_7508 x (aux_sym_47 γ y) E) : c.aux_sym_7508 x y (E * aux_decl_38 (aux_sym_5088 γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (aux_sym_3653 γ y).symm, by
    rw [← complex_eq_lem_569, ← aux_lem_692, Matrix.mul_assoc, aux_eq_lem_4216 (aux_lem_11085 g), Matrix.mul_one]⟩
theorem aux_lem_27498 (g : γ ∈ D.aux_sym_5807 M) (h : c.aux_sym_7508 x y E) : c.aux_sym_7508 x (aux_sym_47 γ y) (E * aux_decl_38 (aux_sym_5088 γ⁻¹)) :=
  aux_lem_19496 (inv_mem g) ((aux_sym_3653 γ y).symm ▸ h)
theorem eq_of_complex_lem_511 (h : c.aux_sym_7508 x y E) {g g' : aux_sym_5046 s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def AuxNs297 (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : aux_sym_5046 s.N v.V, IsUnit k ∧ AuxNs6498.AuxNs6441 k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem AuxNs297.aux_decl_419 {E''} (h : AuxNs297 v E E') (h' : AuxNs297 v E E'') : AuxNs297 v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem AuxNs297.symm (h : AuxNs297 v E E') : AuxNs297 v E' E := h.aux_decl_419 ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : aux_sym_6649 D C p)
theorem of_coprime_lem_17 (c : M.Coprime p) (h : aux_sym_5458 e.w C (3 * M) 0 y y') (h' : aux_sym_5458 e.w C (3 * M) 0 y' y'') : aux_sym_5458 e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.fld_1150.cover M y' c (aux_lem_7191 h')
  obtain ⟨_, _, aux_sym_9003, n1⟩ := aux_exists_lem_35 o (aux_lem_32588 h)
  obtain ⟨_, _, aux_sym_6212, aux_sym_6544⟩ := aux_exists_lem_35 o h'
  exact aux_lem_23106 aux_sym_9003 aux_sym_6212 (n1.aux_decl_419 aux_sym_6544)
theorem aux_lem_17380 (c : M.Coprime p) (g : γ ∈ D.aux_sym_5807 3) (h : aux_sym_5458 e.w C (3 * M) 0 y y') : aux_sym_5458 e.w C (3 * M) 0 (aux_sym_47 γ y) (aux_sym_47 γ y') := by
  rw [← aux_eq_lem_2869, ← aux_eq_lem_2869]
  exact (e.aux_sym_9828.aux_sym_8097 M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (aux_lem_11085 g) (by rwa [one_pow, mul_one])
theorem aux_sym_939 (c : M.Coprime p) (g : γ ∈ D.aux_sym_5807 3) (g' : γ' ∈ D.aux_sym_5807 3) (h : aux_sym_5458 e.w C (3 * M) 0 (aux_sym_47 γ y) (aux_sym_47 γ' y)) :
    normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 γ)) (aux_sym_4055 p (aux_sym_5088 γ')) := by
  have := aux_lem_17380 e c (inv_mem g') h
  rw [aux_sym_3653, ← aux_sym_10662] at this
  have := aux_lem_25963 (fun _ => aux_lem_24390 γ') (of_prime_lem_170 (((e.aux_sym_9828.aux_sym_8097 M 0 c).1 y y (aux_lem_31002 (aux_lem_7191 (aux_lem_32588 this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (aux_decl_168 (p := p)))
  rwa [← aux_eq_lem_7517, ← aux_lem_23664, mul_inv_cancel_left, mul_one] at this
def aux_sym_7579 (y : aux_sym_3583 D.n ℝ) (a : aux_sym_5046 D.n (aux_sym_1633 p)) (y' : aux_sym_3583 D.n ℝ) (a' : aux_sym_5046 D.n (aux_sym_1633 p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.aux_sym_5807 3, aux_sym_5458 e.w C (3 * M) 0 (aux_sym_47 γ y) y' ∧ normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 γ) * a) a'
variable {e}
theorem aux_sym_7579.aux_sym_169 (h : auxDef_8790 e.w C y) : aux_sym_7579 e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [aux_sym_324]; exact aux_lem_31002 h, by rw [aux_eq_lem_11171, aux_eq_lem_7028, one_mul]; exact aux_sym_6933⟩
theorem aux_sym_7579.symm (h : aux_sym_7579 e y a y' a') : aux_sym_7579 e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [aux_sym_3653] using aux_lem_17380 e c (inv_mem g) (aux_lem_32588 s),
    by simpa only [aux_eq_lem_10897] using aux_lem_25963 (fun _ => aux_lem_24390 γ⁻¹) (aux_lem_4726 u)⟩
theorem aux_sym_7579.trans (h : aux_sym_7579 e y a y' a') (h' : aux_sym_7579 e y' a' y'' a'') : aux_sym_7579 e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [aux_sym_10662]; exact of_coprime_lem_17 e c (aux_lem_17380 e c g' s) s',
    by rw [aux_lem_23664, aux_eq_lem_7517, mul_assoc]; exact aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_24390 γ') u) u'⟩
theorem aux_sym_10607.aux_sym_6690 (h : aux_sym_10607 y a y' a') (i : auxDef_8790 e.w C y) : auxDef_8790 e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.aux_sym_2926 d α y h i
theorem aux_sym_10607.aux_decl_181 (h : aux_sym_10607 y a y' a') (i : a ∈ aux_sym_2902 D p) : a' ∈ aux_sym_2902 D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ aux_mem_lem_2510 (aux_mem_lem_2260 h) i
variable (h3 : 3 < p)
include h3
theorem eq_of_coprime_lem (h : ∀ M, 0 < M → M.Coprime p → normDef_41 (3 * M) a b) : a = b :=
  eq_of_prime_lem_114 aux_decl_168 h3 fun M l => aux_lem_7756 (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem aux_mem_lem_1592 (u : a ∈ aux_sym_8795 D p 3) (u' : b * a ∈ aux_sym_8795 D p 3) : b ∈ aux_sym_8795 D p 3 := by
  simpa only [mul_assoc, aux_eq_lem_4967 h3 u.1, mul_one] using aux_lem_15787 u' (aux_lem_17792 h3 u)
theorem aux_eq_lem_10746 (u : k ∈ aux_sym_2902 D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, aux_eq_lem_4967 h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem aux_sym_10607.aux_sym_5807 (h : aux_sym_10607 y a y' a') (u : a ∈ aux_sym_8795 D p 3) (u' : a' ∈ aux_sym_8795 D p 3) : ∃ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y ∧ a' = aux_sym_4055 p (aux_sym_5088 γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := aux_lem_24660 h c three_pos (aux_sym_10146 h3) (aux_mem_lem_1592 h3 u u')
  exact ⟨γ, g, aux_eq_lem_2869 γ y, rfl⟩
theorem aux_sym_7579.aux_sym_5702 (h : aux_sym_7579 e y a y' a') (u : a ∈ aux_sym_8795 D p 3) : a' ∈ aux_sym_8795 D p 3 := by
  have : a' * a⁻¹ ∈ aux_sym_995 D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, aux_eq_lem_4967 h3 u.1, mul_one] using aux_lem_707 (aux_iff_lem_890.1 u.2.2) (aux_lem_7756 (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, aux_eq_lem_16587 h3 u.1, mul_one] using aux_lem_15787 (aux_mem_lem_1566 h3 this) u
theorem aux_lem_25151 (g : b ∈ aux_sym_2902 D p) (u : k ∈ aux_sym_8795 D p 3) (u' : k' ∈ aux_sym_8795 D p 3) (h : normDef_41 3 (b * k) k') (h' : normDef_41 1 (b⁻¹ * k') k) :
    b ∈ aux_sym_8795 D p 3 := by
  have := aux_lem_707 (aux_iff_lem_890.1 u.2.2) h
  have t := aux_lem_707 (aux_iff_lem_890.1 u'.2.2) h'
  rw [mul_assoc, aux_eq_lem_4967 h3 u.1, mul_one] at this
  rw [mul_assoc, aux_eq_lem_4967 h3 u'.1, mul_one] at t
  exact ⟨g, aux_lem_30736 this (aux_lem_15787 u' (aux_lem_17792 h3 u)).2.1, aux_lem_30736 t (aux_iff_lem_890.2 fun _ => aux_lem_12701 (aux_lem_15787 u (aux_lem_17792 h3 u')))⟩
theorem aux_sym_7579.aux_decl_212 (h : aux_sym_7579 e y a y' a') (u : a ∈ aux_sym_8795 D p 3) (h1 : aux_sym_10607 y (a * η) z k) (h2 : aux_sym_10607 y' (a' * η) z' k') (v : k ∈ aux_sym_8795 D p 3)
    (v' : k' ∈ aux_sym_8795 D p 3) : aux_sym_7579 e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : auxDef_9580 p, aux_sym_2031 q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (aux_iff_lem_890.1 u.2.2 q).mul ((norm_lem_6 (aux_lem_33225 h1)).mul (aux_lem_12701 v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (aux_sym_4055 p _), aux_eq_lem_12667 h1, one_mul, ← mul_assoc, aux_eq_lem_16587 h3 u.1, one_mul] at this
  have hk := aux_lem_5129 (aux_lem_5129 h2 (aux_lem_11085 g)) (aux_lem_33225 h1)
  have A : normDef_41 (3 * M) (aux_sym_4055 p (β * aux_sym_5088 γ * α⁻¹) * (aux_sym_4055 p α * (a * η))) (aux_sym_4055 p β * (a' * η)) := by
    rw [aux_eq_lem_7517, mul_assoc, ← mul_assoc (aux_sym_4055 p α⁻¹), aux_eq_lem_12667 h1, one_mul, aux_eq_lem_7517, mul_assoc, ← mul_assoc _ a]
    exact of_norm_lem_9 h2.1 h1.1 (fun _ => norm_lem_6 h2) i (aux_lem_7756 ⟨d * d', by ring⟩ w)
  have B : normDef_41 1 ((aux_sym_4055 p (β * aux_sym_5088 γ * α⁻¹))⁻¹ * (aux_sym_4055 p β * (a' * η))) (aux_sym_4055 p α * (a * η)) := by
    rw [aux_eq_lem_13502 hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (aux_eq_lem_8832 h1), aux_lem_692, aux_eq_lem_7517, aux_eq_lem_7517, mul_assoc, mul_assoc,
      ← mul_assoc (aux_sym_4055 p β⁻¹), aux_eq_lem_12667 h2, one_mul, ← mul_assoc _ a']
    exact of_norm_lem_9 h1.1 h1.1 (fun _ => norm_lem_6 h1) i (aux_lem_7756 ⟨3 * M * d' ^ 2, by ring⟩ (aux_eq_lem_10897 γ a ▸ aux_lem_25963 (fun _ => aux_lem_24390 γ⁻¹) (aux_lem_4726 w) :
      normDef_41 (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := aux_lem_24660 hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (aux_sym_10146 h3)
    (aux_lem_25151 h3 (aux_mem_lem_2260 hk) v v' (aux_lem_7756 (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← aux_eq_lem_2869, ← t, ← aux_lem_12298, mul_assoc, aux_eq_lem_14076 h1, mul_one, aux_lem_12298, aux_eq_lem_2869]
  exact (e.aux_sym_9828.aux_sym_8097 M 0 c).2.2 d' c2 _ _ _ h2 (aux_lem_29261 ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem aux_exists_lem_332 (s : aux_sym_5458 e.w C 3 0 y y') (u : a ∈ aux_sym_8795 D p 3) : ∃ a', aux_sym_7579 e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.aux_sym_9828.aux_sym_8097 M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → normDef_41 (3 * M) (aux_sym_4055 p (aux_sym_5088 (γ M)) * a) (aux_sym_4055 p (aux_sym_5088 (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    aux_lem_707 (fun _ => aux_lem_12701 u) (aux_sym_939 e c' (g M c') (g M' c) (of_coprime_lem_17 e c' (t M c')
      (aux_lem_32588 (aux_lem_29261 (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := aux_decl_25 aux_decl_168 (fun M => aux_sym_4055 p (aux_sym_5088 (γ M)) * a) fun M M' m c l => aux_lem_7756 (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (aux_sym_10146 h3).mul_left c
    ⟨γ M, g M c, t M c, aux_lem_30736 (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem aux_sym_9219 (l : 3 ∣ M) {c : AuxStruct121 e.w C e.s M} {x E E'} (h : c.aux_sym_7508 x y E) (h' : c.aux_sym_7508 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← complex_eq_lem_569, aux_lem_30062 (eq_of_coprime_lem h3 fun N _ c => aux_sym_939 e c (aux_sym_10111 l g) (one_mem _) (by
    rw [← u, aux_sym_324]; exact aux_lem_31002 (aux_lem_8419 h'))), aux_eq_lem_11171, aux_eq_lem_8533, Matrix.mul_one]
theorem aux_lem_29665 (l : 3 ∣ M) (l' : 3 ∣ M') {c : AuxStruct121 e.w C e.s M} {c' : AuxStruct121 e.w C e.s M'} {φ g x E E'} (o : AuxNs6498.Over c c' φ g α)
    (h : c.aux_sym_7508 x y E) (h' : c'.aux_sym_7508 (x.comp φ) (aux_sym_79 α y) E') : AuxNs297 e.w E (E' * aux_decl_38 α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [aux_sym_9219 h3 l u h, aux_sym_9219 h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem of_coprime_lem_9 {c c' : AuxStruct121 e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : aux_sym_10430 D D d α)
    (h : c.aux_sym_7508 x y E) (h' : c'.aux_sym_7508 x' (aux_sym_79 α y) E') : AuxNs297 e.w E (E' * aux_decl_38 α) := by
  have X := aux_mem_lem_249 (aux_lem_8419 h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := aux_lem_7875 y
  obtain ⟨a, aux_sym_9440, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.fld_1150.aux_sym_6318 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, aux_sym_9404, aux_sym_444, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.fld_1150.aux_sym_6318 1 d 1 y c m x E o cd (aux_lem_3587 hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.fld_1150.meet _ a aux_sym_9440 b aux_sym_9404 ξ aux_sym_444 y F F' u u'
  have A := aux_lem_29665 h3 l l v u'' (t.symm ▸ u)
  have B := aux_lem_29665 h3 l l v' u'' (t.symm ▸ u')
  have B' := aux_lem_29665 h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [aux_eq_lem_8533, Matrix.mul_one] at A B B'
  exact ((B.aux_decl_419 A).aux_decl_419 B').aux_decl_419 (aux_lem_29665 h3 l dvd_rfl w u h')

end aux_sym_6671.aux_sym_4504.A
