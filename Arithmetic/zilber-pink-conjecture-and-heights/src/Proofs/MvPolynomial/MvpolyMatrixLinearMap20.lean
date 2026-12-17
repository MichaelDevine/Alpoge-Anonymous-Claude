import Proofs.MvPolynomial.MvpolyMatrixComplex102
import Proofs.Matrix.MatrixComplexAnalytic15
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs3530.aux_sym_6738
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 AuxNs475 Filter Topology
open aux_sym_9078 (aux_sym_5591)
variable {D : AuxStruct54} {r r' s b b' M : ℕ} {ζ : V s}

def aux_sym_10648 (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem aux_eq_lem_14920 {i : Fin r} {x : V r} (h : x i ≠ 0) : aux_sym_10648 i x i = 1 := inv_mul_cancel₀ h
theorem aux_ne_zero_lem_280 {i : Fin r} {x x' : V r} (h : aux_sym_5591 x x') : aux_sym_10648 i x' = aux_sym_10648 i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [aux_sym_10648, aux_sym_10648, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem aux_lem_1942 {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : aux_sym_10648 i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem complex_analytic_ne_zero_lem (aux_sym_5355 : aux_sym_298.auxDef_229) (c : aux_sym_298.AuxStruct68 D) {θ : aux_sym_3583 D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.aux_sym_4913) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => aux_sym_10648 i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((aux_sym_5355 D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem aux_le_lem_10625 {x w : ℝ} {c : ℕ} (l : c ≤ b) (aux_sym_8407 : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ aux_sym_9569 b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 aux_sym_8407
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : aux_sym_3583 D.n ℝ → V r) (θ' : aux_sym_3583 D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def AuxStruct4 : Set (aux_sym_3583 D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (aux_sym_10648 i (θ y)) (h m) ≠ 0}
def ψ (y : aux_sym_3583 D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (aux_sym_10648 i (θ y)) (h m))⁻¹) (Fin.append (aux_sym_10648 i (θ y)) (aux_sym_10648 i' (θ' y)))
variable {θ θ' i i' h}
theorem aux_sym_2052 (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (aux_sym_10648 i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem aux_sym_6728 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (aux_sym_10648 i (θ y)) (aux_sym_10648 i' (θ' y)) l := Fin.append_right _ _ l
theorem aux_sym_11010 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = aux_sym_10648 i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem aux_sym_7854 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = aux_sym_10648 i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (aux_sym_5355 : aux_sym_298.auxDef_229) (lv : aux_sym_6671.F.aux_sym_3085) (c : aux_sym_298.AuxStruct68 D) {𝒯 h_step_53088} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' h_step_53088) (aux_sym_7414 : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, aux_sym_4942 ζ (b + 1) (h m)) (g : AuxNs4390 ζ b {p | ∃ u u', complexDef_366 D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ AuxStruct4 θ θ' i i' h, ∃ γ ∈ D.aux_sym_5807 M, ‖aux_sym_47 γ y‖ ≤ aux_sym_9569 b' ‖ψ θ θ' i i' h y‖) : aux_sym_8442 D M θ' ζ b' (AuxStruct4 θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [aux_sym_7854]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := complex_analytic_ne_zero_lem aux_sym_5355 c B.aux_sym_5811 u v
    obtain ⟨a3, aux_sym_6438⟩ := complex_analytic_ne_zero_lem aux_sym_5355 c B'.aux_sym_5811 u v'
    have aux_sym_6135 : ∀ m, AnalyticAt ℂ (fun x => eval (aux_sym_10648 i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((aux_sym_2962.Ab.aux_lem_29810 c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (aux_sym_6135 m).continuousAt.eventually_ne (w m))))), fun k => (aux_sym_2962.Ab.aux_sym_9192 c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [aux_sym_2052]; exact (aux_sym_6135 m).inv (w m)
    · simp only [aux_sym_11010]; exact a2 k
    · simp only [aux_sym_7854]; exact aux_sym_6438 k
  · have m : aux_sym_47 γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := aux_ne_zero_lem_280 (i := i) ((B.sep y u _ m).2 ⟨γ, aux_sym_2902.aux_sym_10111 aux_sym_7414 a, rfl⟩)
    obtain ⟨e', f'⟩ := aux_ne_zero_lem_280 (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, aux_sym_4942 ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (aux_lem_11790 (aux_lem_20953 (aux_lem_24385 j a) aux_lem_4283) l')).1
  have aux_sym_5336 : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (aux_lem_11790 aux_lem_4283 (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (aux_sym_6728 y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (aux_lem_11790 (aux_lem_3917 (Fin.natAdd_injective _ 2) a) (by omega))
  have aux_sym_1323 : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have aux_sym_1492 : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := aux_lem_1942 ((aux_sym_1323 i).symm.trans (aux_sym_5336 _ ((aux_sym_11010 y i).trans (aux_eq_lem_14920 v))))
  obtain ⟨e2, f2⟩ := aux_lem_1942 ((aux_sym_1492 i').symm.trans (aux_sym_5336 _ ((aux_sym_7854 y i').trans (aux_eq_lem_14920 v'))))
  have aux_sym_5555 : ∀ j, p (Fin.castAdd _ j) * eval (aux_sym_10648 i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (aux_lem_3917 (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext aux_sym_1323, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (aux_sym_11010 y), aux_sym_2052, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (aux_sym_5555 j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [aux_sym_2052]; exact (eq_inv_of_mul_eq_one_left (aux_sym_5555 j)).symm
  · rw [aux_sym_11010, aux_sym_1323, e1]
  · rw [aux_sym_7854, aux_sym_1492, e2]

theorem aux_sym_2804 {y} (u : y ∈ AuxStruct4 θ θ' i i' h) : ‖aux_sym_10648 i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖aux_sym_10648 i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => aux_sym_11010 (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (aux_eq_lem_14920 u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem aux_sym_242 {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ AuxStruct4 θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.complexNormFinsetDef_15 D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_2804 u
  have aux_sym_1186 := (aux_sym_2052 y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have aux_sym_9071 := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖aux_sym_10648 i (θ y) l‖ / ‖aux_sym_10648 i (θ y)‖ := fun l => by
    rw [aux_sym_10648, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [aux_sym_2052, e, map_prod, eval_X, norm_inv, norm_prod] at aux_sym_1186 aux_sym_9071
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ aux_sym_9071 (aux_sym_1186.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ aux_sym_6544
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) aux_sym_9071.le

theorem aux_sym_1979 (aux_sym_5355 : aux_sym_298.auxDef_229) (lv : aux_sym_6671.F.aux_sym_3085) (wz : aux_sym_2902.auxDef_628) (fr : auxDef_12162) (aux_sym_6682 : auxDef_6731) : auxDef_3169 := by
  rintro D C K M s ζ b b' ⟨⟨B, aux_sym_10448, ⟨M0, aux_sym_7414, -⟩, r1, r2, aux_sym_3824⟩, ⟨k, aux_sym_5336, wt, t, Q, t1, hQ⟩, ⟨nu, aux_sym_2765⟩, co, aux_sym_8744⟩ l
  classical
  have aux_sym_1455 := (C.base 3 three_pos dvd_rfl).1
  have aux_sym_10922 := (C.base M M0 aux_sym_7414).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := AuxNs4961.aux_sym_2745 B
  have aux_sym_8407 : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have aux_sym_10678 : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) aux_sym_10448.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → aux_sym_7763 K.toAuxStruct68 (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (aux_sym_10648 (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← aux_sym_2832.aux_lem_5346 (hQ J).1, aux_sym_10648, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => AuxStruct4 (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_151 r1) (AuxNs4961.ad (j := 0) B aux_sym_10678 aux_sym_8407)) (AuxNs4961.aux_sym_255 B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact AuxNs4961.aux_sym_9569 (j := 0) B (c (by decide)) r1)) (AuxNs4961.aux_sym_151 r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl aux_sym_1455 K.toAuxStruct68 y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := aux_sym_1455.model.aux_sym_4076 y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (aux_sym_10922.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) aux_sym_5355 lv K.toAuxStruct68 aux_sym_1455 aux_sym_10922 aux_sym_7414
    ((AuxNs4961.ad B (c (by decide)) (AuxNs4961.ad B (AuxNs4961.aux_sym_151 r1) (AuxNs4961.aux_sym_151 r2))).trans l) ((AuxNs4961.ad (b := 3) B (AuxNs4961.aux_sym_151 le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨aux_lem_11790 (hQ J).2.1 b.le_succ, aux_lem_11790 (mvpoly_complex_mem_of_finset_lem_2 T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) aux_sym_8744 fun y u => by
    obtain ⟨γ, g1, g2⟩ := aux_sym_2765 y u.1 _ (by positivity) (aux_sym_242 m r1 rfl u)
    obtain ⟨τ, aux_sym_8244, aux_sym_10718⟩ := co γ g1
    refine ⟨_, aux_sym_10718, aux_le_lem_10625 ((AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_10448.1) (AuxNs4961.aux_sym_151 le_rfl)) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.ad (j := 0) (a := b) B le_rfl aux_sym_8407))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [aux_sym_122.aux_sym_10662, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (norm_le_lem_244 (aux_lem_33152 aux_sym_8244) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B aux_sym_10448 aux_sym_3824 wt.1 aux_sym_5336 r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, aux_sym_6682 D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (AuxNs4961.aux_sym_7269 B) aux_sym_7414
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (AuxNs4961.aux_eq_lem_6854.trans_le ((AuxNs4961.aux_le_lem_8047 (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / aux_sym_7763 K.toAuxStruct68 (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, aux_sym_2052, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (aux_sym_11010 (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 aux_sym_8407
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    aux_le_lem_10625 (AuxNs4961.aux_sym_151 le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end aux_sym_4729.AuxNs3530.aux_sym_6738
