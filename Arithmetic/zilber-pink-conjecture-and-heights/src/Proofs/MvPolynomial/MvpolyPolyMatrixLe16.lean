import Proofs.MvPolynomial.MvpolyMatrixComplex102
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq78
import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.MvpolyPolyNs52
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 Filter
open AuxNs3530 (of_matrix_lem_370 aux_lem_9548 of_complex_lem_370 aux_le_lem_9750 finset_card_iff_lem_4)
open aux_sym_9078 (aux_sym_6188 matrixDef_73)
open AuxNs924 renaming aux_sym_9569 → q

section
variable {n x : ℕ} {M N Y : aux_sym_5046 n ℤ} (l : n ≤ x)
include l
theorem aux_decl_179 (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast AuxNs924.aux_sym_351 ((Nat.factorial_le l).trans (AuxNs924.aux_lem_14268 x)) (AuxNs924.aux_sym_32 (by omega) (by omega))
theorem aux_sym_2765 (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (AuxNs3530.aux_sym_351 u v i j).trans (Nat.cast_le.2 (AuxNs924.aux_sym_351 (l.trans (AuxNs924.aux_le_lem_10351 x)) (AuxNs924.aux_sym_351 le_rfl le_rfl)))
theorem aux_sym_1771 : (2 * x + 1) ^ (n * n) ≤ q (q x) := AuxNs924.aux_sym_32 (by nlinarith [AuxNs924.aux_le_lem_4 x]) ((AuxNs924.aux_sym_351 l l).trans (by omega))
theorem on (i j) : |(1 : aux_sym_5046 n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem aux_sym_3958 (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine aux_decl_179 l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := aux_sym_2765 (l.trans (AuxNs924.aux_sym_2349 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (AuxNs924.aux_sym_2349 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : AuxStruct54} {γ : aux_sym_5527 D.n}
theorem aux_sym_6869 (γ : aux_sym_5527 D.n) (y) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
theorem inj (γ : aux_sym_5527 D.n) : Function.Injective (aux_sym_47 γ) := Function.LeftInverse.injective (aux_sym_6869 γ)
theorem small (sg : auxDef_11804) {R : ℕ} {P y} (b : aux_sym_6058 R) (n : D.n ≤ R) (p : aux_sym_4990 R P) (a : auxDef_4889 D.L D.y₀ γ) (h : D.aux_sym_22 P (1 / R) y)
    (k : aux_sym_10910 R (aux_sym_47 γ y)) : aux_sym_4990 (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := aux_sym_4729.F.AuxNs1994.aux_lem_5077 a h
  have un : ∀ g : aux_sym_5527 D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have aux_sym_1596 : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := AuxNs4961.aux_sym_151 le_rfl
  have r2 : R ≤ A 2 R := AuxNs4961.aux_sym_151 le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (aux_sym_1596 ▸ abs_ne_zero.2 d))
    (aux_sym_1596 ▸ (aux_decl_179 n s).trans (Nat.cast_le.2 (AuxNs924.aux_le_lem_5047 (k := 2) b))) (of_matrix_lem_370 w c) (by
      have : matrixDef_73 P₀ = aux_sym_7426 ℝ (γ * P) * matrixDef_73 U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using of_matrix_lem_370 w' c)
  rw [AuxNs4961.aux_eq_lem_6854] at u
  have aux_sym_6544 := n.trans r2
  have i := aux_sym_3958 (Y := γ⁻¹.1) (aux_sym_6544.trans (AuxNs924.aux_sym_2349 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (aux_sym_2765 aux_sym_6544 (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (AuxNs924.aux_sym_2349 2 _)))
  have aux_sym_1186 := aux_sym_6544.trans (AuxNs924.aux_sym_2349 6 _)
  exact fun r s => ⟨aux_sym_3958 aux_sym_1186 γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on aux_sym_1186) i r s, (i r s).trans (Nat.cast_le.2 (AuxNs924.aux_sym_2349 4 _))⟩

theorem aux_sym_10934 (a : auxDef_4889 D.L D.y₀ γ) {v y} (h : D.AuxNs5301 v y) : D.AuxNs5301 (aux_sym_7426 ℂ γ * v * aux_sym_7426 ℂ γ⁻¹) (aux_sym_47 γ y) := by
  have e : D.aux_sym_905 (aux_sym_47 γ y) = aux_sym_7426 ℂ γ * D.aux_sym_905 y * aux_sym_7426 ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [aux_sym_135, aux_sym_47, mulVec, dotProduct])).trans (aux_eq_lem_8366 a (aux_sym_135 y))
  have m : ∀ x y, aux_sym_7426 ℂ γ * x * aux_sym_7426 ℂ γ⁻¹ * (aux_sym_7426 ℂ γ * y * aux_sym_7426 ℂ γ⁻¹) = aux_sym_7426 ℂ γ * (x * y) * aux_sym_7426 ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (aux_sym_7426 ℂ γ⁻¹), (aux_eq_lem_10532 γ).2, one_mul]
  have o : ∀ x, 1 - aux_sym_7426 ℂ γ * x * aux_sym_7426 ℂ γ⁻¹ = aux_sym_7426 ℂ γ * (1 - x) * aux_sym_7426 ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (aux_eq_lem_10532 γ).1]
  have p : D.pm (aux_sym_47 γ y) = aux_sym_7426 ℂ γ * D.pm y * aux_sym_7426 ℂ γ⁻¹ := by
    rw [AuxStruct54.pm, AuxStruct54.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.aux_sym_68 (aux_sym_47 γ y) = aux_sym_7426 ℂ γ * D.aux_sym_68 y * aux_sym_7426 ℂ γ⁻¹ := by
    rw [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_68, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem aux_sym_8474 (ho : AuxStruct23.complexContinuousNormDef_2) (a : auxDef_4889 D.L D.y₀ γ) {y} (h : D.AuxNs4853 y) : D.AuxNs4853 fun t => aux_sym_47 γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem aux_sym_332 (tb : aux_sym_9078.aux_sym_2976) {n r : ℕ} (g g' : aux_sym_5046 n ℂ) {w : ℂ → aux_sym_5046 n ℂ} (h : aux_sym_9078.aux_sym_8435 (aux_sym_6188 w)) (k : aux_sym_9078.mvpolyComplexDistDef_12 r (aux_sym_6188 w)) :
    aux_sym_9078.aux_sym_8435 (aux_sym_6188 fun t => g * w t * g') ∧ aux_sym_9078.mvpolyComplexDistDef_12 r (aux_sym_6188 fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, aux_sym_6188 (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : aux_sym_9078.aux_sym_8435 (aux_sym_6188 fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, aux_sym_6188 (fun t => g * w t * g') t p = MvPolynomial.eval (aux_sym_6188 w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem aux_sym_152 {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem aux_lem_17840 (lv : aux_sym_6671.F.aux_sym_3085) (ho : AuxStruct23.complexContinuousNormDef_2) (tb : aux_sym_9078.aux_sym_2976) (sg : auxDef_11804) : auxDef_13361 := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 aux_sym_3954 T S v T1 hS hc
  classical
  have aux_sym_1524 : ∀ {γ}, γ ∈ D.aux_sym_5807 M → auxDef_4889 D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have aux_sym_10936 : ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ W, aux_sym_47 γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := aux_sym_3954
    intro γ m y u
    have x : aux_sym_47 γ y ∈ D.X := (aux_sym_1524 m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, aux_sym_4729.B.aux_sym_10408.aux_sym_5617 j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, aux_sym_2268, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.aux_sym_22 P (1 / R) y → ∃ γ ∈ D.aux_sym_5807 M, 𝔉 (aux_sym_47 γ y) ∧ aux_sym_4990 a γ :=
    ⟨_, (AuxNs4961.aux_sym_151 n).trans (AuxNs924.aux_sym_2349 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((AuxNs924.aux_le_lem_5047 (b.trans (AuxNs4961.aux_sym_151 le_rfl)) (by decide)).trans_eq AuxNs4961.aux_eq_lem_6854),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (aux_sym_1524 u.1) r u.2.2⟩⟩
  choose! γ g1 g2 aux_sym_8244 using k
  obtain ⟨G, aux_sym_10825, G2⟩ := finset_card_iff_lem_4 D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (AuxNs924.aux_sym_32 (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have aux_sym_8380 := zero_le_one.trans T1
  obtain ⟨g, aux_sym_9945, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.aux_sym_5807 M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (aux_sym_8244 p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((aux_sym_152 ((AuxNs924.aux_sym_351 ((G.card_filter_le _).trans (aux_sym_10825.trans (aux_sym_1771 aux_sym_2268))) le_rfl).trans a3) K1 aux_sym_8380
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 aux_sym_9945
  rw [G2] at s
  have mp : ∀ u : aux_sym_5046 D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = aux_sym_7426 ℂ g * u.map Int.cast * aux_sym_7426 ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, aux_sym_1112, y, w, ar, hw, aux_sym_3129, aux_sym_6643, r1, aux_sym_4428⟩ := cn δ e W e0 aux_sym_3954 _ ((S.filter (γ · = g)).image (aux_sym_47 g))
    (fun z => g.1 * v (aux_sym_47 g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [aux_sym_6869, mp]
      refine ⟨aux_sym_10936 _ m z h1, o' ▸ g2 z h2, aux_sym_10934 (aux_sym_1524 m) h3, fun i j => ?_⟩
      have := AuxNs3530.aux_sym_351 (AuxNs3530.aux_sym_351 (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor aux_sym_8380, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (AuxNs924.aux_sym_351 (AuxNs924.aux_sym_351 aux_sym_2268 le_rfl) (AuxNs924.aux_sym_351 aux_sym_2268 le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le aux_sym_8380) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 aux_sym_1112
  have r := aux_sym_332 tb (aux_sym_7426 ℂ g⁻¹) (aux_sym_7426 ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, aux_sym_8474 ho (aux_sym_1524 (inv_mem m)) ar, r.1, by rw [aux_sym_3129, aux_sym_6869], ?_, r.2,
    fun t o => ⟨aux_sym_10936 _ (inv_mem m) _ (aux_sym_4428 t o).1, aux_sym_10934 (aux_sym_1524 (inv_mem m)) (aux_sym_4428 t o).2⟩⟩
  rw [aux_sym_6643, aux_sym_6869, mp, ← mul_assoc, ← mul_assoc, (aux_eq_lem_10532 g).2, one_mul, mul_assoc, (aux_eq_lem_10532 g⁻¹).1, mul_one]

theorem aux_lem_27347 (lv : aux_sym_6671.F.aux_sym_3085) (idx : AuxStruct23.auxDef_13616) : auxDef_9119 := fun aux_sym_5862 li ge a0 re aux_sym_2767 D C M M0 aux_sym_7414 => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 aux_sym_7414 (C.base M M0 aux_sym_7414).1
  obtain ⟨c, PP, c0, r⟩ := aux_sym_4729.F.AuxNs1994.aux_sym_6089 lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨aux_sym_8407, -⟩, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, aux_sym_4990 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le aux_sym_5404
  choose E e using fun P => aux_sym_2767 D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (aux_sym_17 (aux_sym_8270 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, aux_sym_6438⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (aux_sym_6438 P m) (sq_nonneg _)), k.2⟩,
      of_complex_lem_370 (aux_sym_5862 D M _ _ _ M0 aux_sym_7414 (C.base M M0 aux_sym_7414).1 s ζ F b f aux_sym_8407 aux_sym_6691 P (aux_sym_9087 P m)) (aux_le_lem_9750 a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, aux_lem_9548 w ((one_div_le p c0).2 aux_sym_5404)⟩

end aux_sym_4729.AuxNs475.MvpolyPolyNs52
