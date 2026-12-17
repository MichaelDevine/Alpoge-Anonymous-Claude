import Proofs.MvPolynomial.MvpolyMatrixSubmodule72
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology
open aux_sym_7836 (AuxNs781 aux_sym_225 AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_10665.P (aux_sym_10006)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}

open MvPolynomial hiding funext in
theorem aux_sym_10479 (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) (aux_sym_4960 : aux_sym_7103.auxDef_3028) (c2 : F.aux_sym_2246) : mvpolyPolyComplexDef_4 := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', aux_sym_5270, w'⟩ := b.full
  obtain ⟨T, t⟩ := (aux_lem_28755 D 1 M m).1
  have : ∀ z ∈ D.X, ¬ aux_sym_9078.aux_sym_5591 (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 aux_sym_838 using this
  obtain ⟨j, g, g1, g2, aux_sym_8244⟩ : ∃ j g, D.AuxStruct153 M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.aux_sym_5807 3, γ ∉ D.aux_sym_5807 M → g (aux_sym_47 γ y) = 0 := by
    have u := aux_sym_7250 ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => aux_sym_79 β y ∈ D.X ∧
      ¬ aux_sym_9078.aux_sym_5591 (C.θ M (aux_sym_79 β y)) (C.θ M y)) (fun β => P (aux_sym_79 β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (aux_sym_838 _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (aux_lem_11085 c)
    have v : aux_sym_47 γ y = aux_sym_47 δ (aux_sym_79 β y) := by rw [← aux_eq_lem_2869, r, aux_lem_12298, aux_eq_lem_2869]
    have v' : aux_sym_79 β y = aux_sym_47 (δ⁻¹ * γ) y := by rw [aux_sym_10665.P.aux_sym_10662, v, ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel, aux_sym_10665.P.aux_sym_324]
    have x := aux_sym_10665.P.aux_sym_9938 (aux_iff_lem_611.1 (mul_mem (inv_mem (aux_sym_10111 h3 e')) c)).1 q
    have z : aux_sym_79 β y ∈ D.X ∧ ¬ aux_sym_9078.aux_sym_5591 (C.θ M (aux_sym_79 β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (aux_sym_6671.aux_sym_2962.AuxNs5054.aux_decl_202 c2 (mul_mem (aux_sym_10111 h3 o)
        (mul_mem (inv_mem (aux_sym_10111 h3 e')) c)) q ((aux_sym_10665.P.aux_sym_10662 _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have aux_sym_5344 := aux_lem_14267 (aux_lem_5866 w i) h3
  have a1 := mul_add k κ j ▸ aux_lem_6664 a (aux_sym_7250 aux_sym_5344 j)
  have a2 := mul_add k κ j ▸ aux_lem_6664 (aux_sym_7250 aux_sym_5344 κ) g1
  obtain ⟨S, s1, -⟩ := complex_finset_iff_lem_2 cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have aux_sym_10871 : ∀ G, D.AuxStruct153 M (k * (κ + j)) G → (∀ γ ∈ D.aux_sym_5807 3, γ ∉ D.aux_sym_5807 M → aux_sym_273 (k * (κ + j)) (aux_sym_5088 γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (aux_sym_9078.F.aux_sym_138 (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (aux_sym_9078.F.aux_sym_138 (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, aux_sym_7098⟩ := complex_finset_iff_lem_2 cn sl m a
    obtain ⟨P, -, p1, p2, aux_sym_838⟩ := aux_sym_4960 D 3 k _ _ _ S w aux_sym_7098
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (aux_sym_9078.F.aux_sym_138 (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((aux_sym_838 x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (aux_eq_lem_15152 (p2 l) (C.θ 3 x i) (aux_sym_9078.F.aux_sym_138 (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show aux_sym_273 _ _ G x = G x
    rw [aux_sym_273, aux_eq_lem_2869, a.2 γ d _ x.2, complex_eq_lem_569, mul_div_cancel_left₀ _ (pow_ne_zero _ (complex_eq_lem_569 γ ▸ (aux_ne_zero_lem_419 cn (aux_lem_11085 d) x.2).1))]
  have a3 : ∀ d : ℂ, D.AuxStruct153 M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(aux_sym_10006 D).add_mem ((aux_sym_10006 D).smul_mem a1.1 d) ((aux_sym_10006 D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, aux_sym_10871 _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [aux_sym_273, aux_eq_lem_2869, aux_sym_8244 γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← aux_eq_lem_2869] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e}
theorem aux_lem_21125 (h : P.a ∈ aux_sym_8795 D p 3) (M : ℕ) : aux_sym_8586 M P.a P P.y P.E := ⟨h, 1, aux_mem_lem_2615, 1, Nat.coprime_one_left p, 1, aux_lem_5485,
  (aux_lem_7875 _).symm, by rw [aux_eq_lem_7028], by rw [K.aux_eq_lem_8533, Matrix.mul_one]⟩
theorem aux_lem_2307 {b γ} (h2 : 2 < p) (B : AuxStruct50 P b γ) : aux_sym_10258 P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := aux_lem_26682 e.hH.1 m
  have u : ∀ {g g' : aux_sym_5046 e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← aux_sym_6424.aux_eq_lem_10227, ← aux_sym_6424.aux_eq_lem_10227, ← aux_sym_6424.aux_eq_lem_1058]
  exact (aux_sym_6424.of_ring_hom_lem_48 (Λ := ⊤) ⟨(aux_sym_10533 e.hH.1 _).aux_lem_22736 m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem aux_sym_4865 {j M E κ m : ℕ} {k k' : aux_sym_5046 D.n (aux_sym_1633 p)} {α β f y} (l : AuxNs34 p M) (a : α ∈ aux_sym_4240 D j M k) (b : β ∈ aux_sym_4240 D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : aux_decl_53 C e.v κ f (aux_sym_79 α (aux_sym_79 β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : aux_sym_5046 D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ aux_sym_7836.aux_sym_10647 (p ^ j) α ∧ aux_sym_7836.Eqv p M α 1 ∧
      e.v.ν (f (aux_sym_7836.aux_sym_4062 α *ᵥ y)) ≤ aux_sym_225 C e.v (aux_sym_7836.aux_sym_4062 α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := aux_lem_5129 a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ aux_lem_25016 c, aux_lem_19064 l.1 (aux_sym_2605.2 fun r => by
    rw [aux_eq_lem_7517, aux_eq_lem_7028, ← u]
    exact (aux_sym_2605.1 a.2 r).aux_sym_828 (aux_sym_2605.1 b.2 r) (norm_nonneg _) (aux_lem_9608 aux_decl_168 a.1) ((aux_sym_2605.1 b.2 r).symm.aux_lem_16179 (aux_sym_10707 r M)
      (aux_lem_9608 aux_decl_168 b.1))), (div_le_iff₀' (pow_pos (aux_lem_9971 e.v (c.2.1.2 y q)).1 κ)).1 (aux_lem_12298 α β y ▸ s :)⟩

theorem aux_sym_61 (alg : auxDef_9491) (aux_sym_10622 : auxDef_4396) (aux_sym_6849 : F.aux_sym_11004) : auxDef_5382 := fun red aux_sym_7769 _ _ aux_sym_1028 aux_sym_8277 aux_sym_4002 pr pos nb aux_sym_9748 ho aux_sym_3011 D C g aux_sym_10991 => by
  obtain ⟨n₁, h, red⟩ := red D C g aux_sym_10991
  obtain ⟨n₂, -, aux_sym_7769⟩ := aux_sym_7769 D C g aux_sym_10991
  obtain ⟨n₃, -, pos⟩ := pos D C g aux_sym_10991
  obtain ⟨n₄, -, nb⟩ := nb D C g aux_sym_10991
  obtain ⟨h_step_18959, -, aux_sym_9748⟩ := aux_sym_9748 D C g aux_sym_10991
  obtain ⟨n, -, ho⟩ := ho D C g aux_sym_10991
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + h_step_18959), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 aux_sym_886 G A B w aux_sym_6886 hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨h_step_54303, d⟩ := aux_sym_7769 p e o (by omega) Λ P h b 1 mk ⟨_, (aux_lem_26682 e.hH.1 m).1, (aux_lem_26682 e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have aux_sym_543 := (nb P h_step_54303).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at aux_sym_543
  obtain ⟨v₁, u₁⟩ := aux_sym_543 (aux_lem_2307 (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, aux_sym_2424, u₃, mv, aux_sym_2926⟩ := aux_sym_886.aux_sym_8492 N P h b h₁ Q Λ h_step_54303 Δ mk aux_sym_6886.y.1 (d.symm ▸ (aux_mem_lem_1077 w).2) aux_sym_6886.y.2
  obtain ⟨k, h_step_5194, g₄, u₄⟩ := aux_sym_6886.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 aux_decl_168.one_lt
  have p0 := one_pos.trans p1'
  have aux_sym_1137 := pow_pos aux_decl_168.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, aux_sym_6612, r1, r2, aux_sym_1252⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : aux_sym_3628 e} {Δ : AuxNs444 Λ P} {ρ U v g}, Δ.aux_sym_7508 ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.aux_sym_7508 (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 aux_sym_6612)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace aux_sym_2424 := on aux_sym_2424 (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 aux_sym_6612)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := aux_lem_21125 (P := P) (B.1.symm ▸ aux_mem_lem_2615)
  rw [B.1] at a₁
  have a₄ := aux_lem_21125 k
  have aux_sym_6170 := aux_lem_4423 G.1
  obtain ⟨x, x1, ω, β₀, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_3011 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (aux_sym_10622 D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have aux_sym_6682 : ∀ S : Set (aux_sym_3583 D.n ℝ), S ⊆ aux_sym_1032 (D.aux_sym_5807 M) S := fun S z a => ⟨1, one_mem _, z, a, (aux_sym_10665.P.aux_sym_324 z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V aux_sym_2424.1 aux_sym_2424.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, h_step_17806, rfl, h_step_33222⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P h_step_54303).2 _ V v₂ 1 aux_sym_2424).1).1 M _ _ _ a₂
    have q := (aux_sym_9748 p e o (by omega) M _ Λ P h_step_54303 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) aux_sym_2424 a₂).1 _ (cl U _ aux_sym_6170)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ h_step_17806
    obtain ⟨δ, h_step_52365, aux_sym_2499⟩ := aux_sym_1028 D _ F x s₂ Λ M U _ aux_sym_6170 (q fun Z w l d => d.2.mono fun z a =>
      aux_sym_6682 _ ((aux_sym_4002 D _ U t _ Λ _ (aux_lem_2847 B G A)).1 ⟨_, of_complex_lem_916 l z, a⟩))
    have s₃ := aux_lem_31210 s₂ h_step_17806.1 h_step_33222
    obtain ⟨aux_sym_7635, aux_sym_4725, -⟩ := aux_sym_6849 D D _ U _ (aux_lem_9989 (aux_lem_5129 h_step_17806.1 (aux_lem_11085 h_step_52365))) aux_sym_6170
    obtain ⟨ε, h_step_49238, z, aux_sym_7014, aux_sym_619⟩ := ((aux_sym_9748 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z h_step_5194 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ aux_sym_7635)
      (fun W w l' t => (aux_sym_8277 D _ F' _ s₃ Λ _ (aux_lem_26682 e.hH.1 u₃.2.2.2.2.1).1 (aux_lem_11706 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => aux_sym_6682 _ (aux_sym_4725.le ((aux_sym_2499 ⟨W, c, aux_lem_28338 d (aux_lem_33225 h_step_17806.1) (by
          rw [← h_step_33222, Matrix.mul_assoc, ← K.aux_eq_lem_12289, aux_eq_lem_8832 h_step_17806.1, K.aux_eq_lem_8533, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (aux_lem_12298 _ _ z).trans (by rw [aux_eq_lem_2869, a.2, ← aux_lem_12298, aux_eq_lem_8832 h_step_17806.1, aux_lem_7875])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [aux_eq_zero_lem_1359], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z h_step_5194 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, aux_sym_2634, rfl⟩ := aux_sym_4725.ge aux_sym_7014
    exact ⟨z, aux_sym_2634, _, aux_lem_21163 aux_decl_168 h_step_17806 h_step_49238 h_step_52365, by rw [aux_sym_619, mul_assoc, aux_lem_12298, aux_eq_lem_2869]; rfl⟩
  have aux_sym_5336 := aux_eq_lem_16587 h3 k.1
  refine ⟨x, x1, ω, _, Z.E * aux_decl_38 β₀, aux_lem_15787 (aux_lem_17792 h3 k) (aux_mem_lem_856 aux_sym_8407.1 (aux_lem_19064 three_pos (aux_sym_2605.2 fun q => by
    rw [aux_eq_lem_7028]; exact (aux_sym_2605.1 aux_sym_8407.2 q).trans (aux_sym_2605.1 k.2.1 q)))), aux_sym_5404, ⟨β₀, aux_sym_8407.1, aux_sym_6691, by
      rw [inv_eq_right_inv (B := aux_sym_4055 p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (aux_sym_4055 p β₀), aux_eq_lem_12394 aux_sym_8407.1, one_mul, aux_sym_5336]),
        ← mul_assoc, aux_eq_lem_12394 aux_sym_8407.1, one_mul], rfl⟩, fun M l => ⟨(aux_sym_9087 M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨aux_sym_3055, -⟩, β, h_step_39726, h_step_6302⟩ := aux_sym_9087 M l
  have aux_sym_9368 := aux_sym_10665.P.aux_sym_9938 (aux_iff_lem_611.1 aux_sym_3055).1 x1.1
  generalize aux_sym_47 (ω M) x = z at h_step_6302 aux_sym_9368
  rw [← aux_sym_1252] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have aux_sym_9222 : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right aux_decl_168.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have aux_sym_8421 := fun i h => (Nat.pow_le_pow_right (i := i) (aux_sym_6612.trans_le t1) h).trans hE
  have e1 := (aux_sym_9222 (2 * N + 2 * N) 4 (by omega)).trans (aux_sym_8421 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((aux_decl_168.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (aux_sym_8421 1 (by omega)))
  have aux_sym_7858 : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (aux_sym_9222 _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (aux_sym_9222 _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact aux_sym_8421 _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q h_step_54303 Δ r _ a P V V' Z v₁ v₂ v₃ h_step_5194 1 1 g₃ g₄ _ _ _ _ l aux_sym_6612 hb u₁ aux_sym_2424 u₃ u₄
      ⟨α⁻¹, aux_lem_33225 a1, by rw [a2, ← aux_lem_12298, aux_eq_lem_14076 a1, aux_lem_7875], by rw [a3, ← mul_assoc, aux_eq_lem_12667 a1, one_mul], by
        rw [← aux_sym_6438, Matrix.mul_assoc, ← K.aux_eq_lem_12289, aux_eq_lem_8832 a1, K.aux_eq_lem_8533, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (aux_sym_2926 i j).1) (a₁ M) (a₄ M) κ f m F or
    refine aux_sym_4865 l c1 h_step_39726 (by rw [one_mul, aux_sym_5336]) e1 aux_sym_9368 ((h_step_6302 ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := aux_sym_7858 1 m (pow_pos aux_decl_168.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have h_step_31205 : β⁻¹ ∈ aux_sym_4240 D (2 * N) M Z.a⁻¹ := ⟨aux_lem_33225 h_step_39726.1, aux_sym_2605.2 fun q => aux_lem_10189 (aux_sym_2605.1 h_step_39726.2 q) (norm_nonneg _)
    (aux_eq_lem_12667 h_step_39726.1) (aux_eq_lem_4967 h3 k.1) (aux_lem_9608 aux_decl_168 (aux_lem_33225 h_step_39726.1)) (K.aux_lem_12701 (aux_lem_17792 h3 k))⟩
  obtain ⟨i, Ψ, i0, aux_sym_7635, aux_sym_11010, aux_sym_7854⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, h_step_31205⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ h_step_54303 r _ a Z V' V P h_step_5194 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l aux_sym_6612 hb u₄ u₃ aux_sym_2424 u₁ mv
    (fun i j => by rw [mul_one]; exact (aux_sym_2926 i j).2) (a₄ M) (a₁ M) _ Ψ m aux_sym_11010 (((aux_sym_7854 _ (h_step_6302 ▸ h_step_39726.1.2.1.2 z aux_sym_9368)).1 _ h_step_31205).2 m (by
      rwa [h_step_6302, ← aux_lem_12298, aux_eq_lem_14076 h_step_39726.1, aux_lem_7875]))
  obtain ⟨β'', d1, d2⟩ := (aux_sym_7854 (aux_sym_79 β' P.y) (c1.1.2.1.2 _ aux_sym_6170.1)).2
  refine aux_sym_4865 l d1 c1 (by rw [inv_one, mul_one, aux_sym_5336]) e1 aux_sym_6170.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [aux_sym_7858 i m aux_sym_7635, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end aux_sym_6671.aux_sym_5162.Q
