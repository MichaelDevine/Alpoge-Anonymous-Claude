import Proofs.Matrix.MatrixSubmoduleLinearMap117

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_8411
open Matrix Complex aux_sym_6671.AuxStruct54
open MvPolynomial (eval X C)
open aux_sym_9078 (mvpolyComplexDistDef_12 aux_sym_6188)

variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {u ξ η Δ q : aux_sym_3583 D.n ℂ} {c : aux_sym_5046 D.n ℂ}

theorem aux_lem_5231 (hx : x ∈ D.X) (h : aux_sym_7418 x (-I) η) (a : N.AuxNs120 D (D.e2 η)) (t : D.aux_sym_1065 η x y) :
    (∀ u, aux_sym_7418 y I u → aux_sym_7418 x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_eq_lem_2314 hx h
  have n1 := t.2 ▸ of_complex_lem_594 t.1 (aux_sym_135 y - D.e2 η *ᵥ aux_sym_135 x)
  have e : D.e2 η * D.aux_sym_905 x = (D.aux_sym_905 y - ad D.L ℂ (aux_sym_135 y - D.e2 η *ᵥ aux_sym_135 x)) * D.e2 η := by
    rw [aux_sym_6328, aux_sym_905, aux_sym_905, sub_sub_cancel, a.2]
  generalize aux_sym_135 y - D.e2 η *ᵥ aux_sym_135 x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at aux_sym_7635 aux_sym_4725 e ⊢
  have aux_sym_6544 : ∀ u, aux_sym_7418 y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.aux_sym_1028 w).aux_sym_256 t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [aux_sym_7418, mulVec_mulVec, ← one_mul (D.aux_sym_905 x), ← aux_sym_7635, mul_assoc g', e, mul_assoc, mul_assoc, aux_sym_4725, mul_one, ← mulVec_mulVec,
      sub_mulVec, aux_sym_6544 u w, sub_zero, w, mulVec_smul]
  · have aux_sym_1186 : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.aux_sym_68 y := by
      have s := n1.shift
      have s2 : D.aux_sym_905 y * (ad D.L ℂ m * D.aux_sym_905 y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.aux_sym_905 y) s)
      simp only [AuxStruct54.pm, aux_sym_68, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.aux_sym_68 y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, aux_sym_6544 _ (of_complex_lem_594 t.1 u), zero_mulVec]] at aux_sym_1186
    have aux_sym_9071 : D.pm y * g * D.aux_sym_905 x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, aux_sym_1186, sub_zero, (aux_eq_lem_15222 t.1).2.1, smul_mul_assoc]
    have aux_sym_9878 : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at aux_sym_9071
      simp only [AuxStruct54.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, aux_sym_9071, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← aux_sym_4725, ← mul_assoc, ← aux_sym_9878, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def aux_sym_4202 (x : aux_sym_3583 D.n ℝ) (c : aux_sym_5046 D.n ℂ) (q η : aux_sym_3583 D.n ℂ) : aux_sym_3583 D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (aux_sym_135 x - q + I • η)))

theorem top (h : aux_sym_7418 x (-I) η) (t : D.aux_sym_1065 η x y) (h1 : c * D.aux_sym_905 y = D.aux_sym_905 y * c) (h2 : c *ᵥ (aux_sym_135 y - q) = 0) :
    aux_sym_7418 y I (c *ᵥ (aux_sym_135 x - q + I • η)) := by
  have n1 := t.2 ▸ of_complex_lem_594 t.1 (aux_sym_135 y - D.e2 η *ᵥ aux_sym_135 x)
  rw [show aux_sym_135 x - q + I • η = aux_sym_135 y - q - (aux_sym_135 y - D.e2 η *ᵥ aux_sym_135 x) by rw [aux_eq_lem_9601 h]; abel, mulVec_sub c (aux_sym_135 y - q), h2,
    zero_sub]
  refine aux_sym_7418.aux_sym_191 ?_
  rw [aux_sym_7418, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem eq_zero_of_complex_deriv_lem {n : ℕ} {f : ℂ → aux_sym_3583 n ℂ} (a b c d : aux_sym_3583 n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem aux_sym_1508 (hx : x ∈ D.X) (h : aux_sym_7418 x (-I) η) (a : N.AuxNs120 D (D.e2 η)) (t : D.aux_sym_1065 η x y) (h1 : c * D.aux_sym_905 y = D.aux_sym_905 y * c)
    (h2 : c *ᵥ (aux_sym_135 y - q) = 0) (hΔ : aux_sym_7418 x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => aux_sym_4202 x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := aux_lem_5231 hx h a t
  have m1 := (hΔ.aux_sym_1028 (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, aux_sym_4202 x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (aux_sym_135 x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [aux_sym_4202, neg_add_rev, ← neg_smul, aux_eq_lem_10759 hx (hΔ.smul _) h.aux_sym_191, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (aux_sym_135 x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := eq_zero_of_complex_deriv_lem (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [complex_eq_lem_11, aux_sym_8511, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → aux_sym_3583 n ℂ}
def aux_sym_9621 (f : (σ → ℂ) → aux_sym_3583 n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem aux_sym_9621.const (a : aux_sym_3583 n ℂ) : aux_sym_9621 fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem aux_sym_9621.aux_sym_353 (e : Fin n → σ) : aux_sym_9621 fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem aux_sym_9621.add (h : aux_sym_9621 f) (h' : aux_sym_9621 g) : aux_sym_9621 fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem aux_sym_9621.aux_sym_60 (h : aux_sym_9621 f) (h' : aux_sym_9621 g) : aux_sym_9621 fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem aux_sym_9621.smul (h : aux_sym_9621 f) (c : ℂ) : aux_sym_9621 fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem aux_sym_9621.mul {M : (σ → ℂ) → aux_sym_5046 n ℂ} (h : ∀ i, aux_sym_9621 fun z => M z i) (h' : aux_sym_9621 f) : aux_sym_9621 fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem aux_sym_9621.ad (L : MatrixSumStruct n) (h : aux_sym_9621 f) (i : Fin n) : aux_sym_9621 fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [aux_sym_6671.ad, b, Matrix.sum_apply]⟩
end

theorem of_complex_lem_530 {σ : Type} {M : (σ → ℂ) → aux_sym_5046 D.n ℂ} {f : (σ → ℂ) → aux_sym_3583 D.n ℂ} (x : aux_sym_3583 D.n ℝ) (q : aux_sym_3583 D.n ℂ)
    (h : ∀ i, aux_sym_9621 fun z => M z i) (h' : aux_sym_9621 f) : aux_sym_9621 fun z => aux_sym_4202 x (M z) q (f z) := by
  have a := aux_sym_9621.mul h ((aux_sym_9621.const (aux_sym_135 x - q)).add (h'.smul I))
  have b := ((aux_sym_9621.const 0).aux_sym_60 h').ad D.L
  simp only [zero_sub] at b
  simp only [aux_sym_4202, complex_eq_lem_11]
  exact aux_sym_9621.mul (fun _ => .const _) ((a.add (aux_sym_9621.mul b a)).add ((aux_sym_9621.mul b (aux_sym_9621.mul b a)).smul _))

theorem aux_sym_7565 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    aux_sym_7418 x (-I) (D.co x y) ∧ N.AuxNs120 D (D.e2 (D.co x y)) ∧ D.aux_sym_1065 (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ of_complex_lem_64 hx _, (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem aux_decl_162 (ta : aux_sym_9078.aux_sym_5722) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) : F.AuxNs475 := by
  intro D U U' N v y w hy hw rk aux_sym_6643 aux_sym_6589 hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have aux_sym_3389 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := aux_sym_10256 D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => aux_sym_7565 ch aux_sym_1524 x0 (hy.2.1 t ht)
  have c1 := fun t ht => aux_eq_lem_3764 (N := N') aux_sym_1524 (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((aux_sym_5791 D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, aux_decl_406 N' (v'.map Int.cast) *ᵥ (aux_sym_135 (y t) - aux_sym_135 (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (aux_eq_zero_lem_77 hv' hU' (h t ht).1.2)
  have aux_sym_2167 := aux_sym_9621.aux_sym_353 (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose aux_sym_5432 e0 using (aux_sym_9621.mul (fun i => .const (D.pm D.y₀ i)) aux_sym_2167).aux_sym_60 aux_sym_2167
  choose aux_sym_10280 e1 using of_complex_lem_530 (M := fun z => aux_decl_406 N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (aux_sym_9621.const _).aux_sym_60 (aux_sym_9621.aux_sym_353 fun j => Sum.inl (i, j))) aux_sym_2167
  choose E2 e2 using of_complex_lem_530 (M := fun _ => aux_decl_406 N' (v'.map Int.cast)) D.y₀ (aux_sym_135 (y 0)) (fun _ => .const _) aux_sym_2167
  obtain ⟨W, aux_sym_4170, aux_sym_10278⟩ : ∃ W : Submodule ℂ (aux_sym_3583 D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← aux_sym_4170]
  refine ta _ _ _ 1 (aux_sym_6188 w) _ (Sum.elim aux_sym_5432 (Sum.elim aux_sym_10280 E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := c t ht
      have aux_sym_9236 := congrArg (· *ᵥ aux_sym_135 D.y₀) (((((aux_sym_1524 D).2.2 _ x0).2.2.2 _ _ aux_sym_5555 aux_sym_3657).2.2 (w t)).1 (h t ht).2).1
      have aux_sym_4183 := (aux_lem_27724 D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, aux_sym_4183, sub_zero, zero_mulVec,
        inv_eq_left_inv (aux_eq_lem_2314 x0 aux_sym_5336).1] at aux_sym_9236
      refine (e1 i _).trans (congrFun (show aux_sym_4202 D.y₀ (aux_decl_406 N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [aux_sym_4202, sub_zero, ← aux_eq_lem_9601 aux_sym_5336, aux_decl_406, sub_mulVec, mulVec_sub, mulVec_sub, aux_sym_9236, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (aux_sym_135 D.y₀), (aux_eq_lem_2314 x0 aux_sym_5336).1, one_mulVec, mulVec_smul, aux_sym_4183, smul_zero]
    · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := c t ht
      exact (e2 i _).trans (congrFun (((aux_lem_5231 x0 aux_sym_5336 aux_sym_5555 aux_sym_3657).1 _ (top aux_sym_5336 aux_sym_3657 (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := c 0 aux_sym_3389
  have d0 := sub_eq_zero.1 (eq_zero_of_complex_deriv_lem (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : aux_sym_7418 D.y₀ (-I) Δ := d0 ▸ of_complex_lem_64 x0 Δ
  refine aux_sym_10278 Δ d0 ⟨⟨aux_mem_lem_2765 hv' (aux_sym_1508 x0 aux_sym_5336 aux_sym_5555 aux_sym_3657 (c1 0 aux_sym_3389) (c2 0 aux_sym_3389) d1 fun i => ?_), _, rfl⟩, aux_mem_lem_2765 aux_sym_6589 (aux_sym_1508 (q := 0) x0 aux_sym_5336 aux_sym_5555 aux_sym_3657
    (aux_eq_lem_3764 aux_sym_1524 hU.1 (aux_sym_6643 ▸ (h 0 aux_sym_3389).2)) (by rw [sub_zero]; exact aux_eq_zero_lem_77 aux_sym_6589 (aux_lem_13982 hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← aux_sym_6643]
    exact this

end aux_sym_6671.aux_sym_8411
