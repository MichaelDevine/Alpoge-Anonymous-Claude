import Proofs.CoreArithmetic.CoreArithmeticNs1734CardExistsPred116
import Proofs.MatrixLinear.CoreArithmeticNs2980MvpolyPolyLe
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart5
import Proofs.CoreArithmetic.KArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)
variable {p n m N N' M : ℕ} {a b : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} {q : primeDef_186 p} {r : ℝ}

theorem artin_galois_lt_of_deriv_lem (h : m ≠ 0) : ∀ x : PolynomialRingsNs402 p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : primeDef_186 p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : PolynomialRingsNs402 p) (q : primeDef_186 p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : primeDef_186 p => K.core_arithmetic_lt_lem_222 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, core_arithmetic_le_lem_1694⟩ : ∃ y : PolynomialRingsNs402 p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : primeDef_186 p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : primeDef_186 p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, core_arithmetic_le_lem_1694 q⟩ : ℤ_[q.1.1]) (K.core_arithmetic_lt_lem_222 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (core_arithmetic_le_lem_1694 q)).trans_eq (polynomial_rings_exists_of_coeff_lem_6 hl ⟨q.1, c⟩).symm]
theorem prime_norm_eq_lem (h : m ≠ 0) (u : IsNormLePred52 1 a 0) : ∃ A : CoreArithmeticNs1920 n ℤ, IsNormLePred52 m (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) a := by
  choose z hz using fun i j => artin_galois_lt_of_deriv_lem h (a i j) fun q => matrix_linear_iff_lem_100.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem matrix_norm_iff_of_prime_lem (hp : p.Prime) {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 M A B) : IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 B)) := by
  choose Z IsConvexMeasureExistsPred82 using h
  refine core_arithmetic_eq_of_prime_lem_62 hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [matrixMatrixDef_106] using congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
theorem schemes_curves_iff_lem_200 (h : 0 < N) : CoreArithmeticNs816 q (‖(N : ℚ_[q.1.1])‖ * r) ((N : PolynomialRingsNs402 p) • a) ↔ CoreArithmeticNs816 q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.core_arithmetic_lt_lem_222 q h))
theorem core_arithmetic_eq_lem_12878 (e : a = b) (h : CoreArithmeticNs816 q r b) : CoreArithmeticNs816 q r a := e ▸ h
theorem combinatorics_graph_prop_of_mvpoly_poly_lem_126 (h : CoreArithmeticNs2324 N a) (h' : CoreArithmeticNs2324 N' b) : CoreArithmeticNs2324 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  matrix_linear_iff_lem_100.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (matrix_linear_iff_lem_100.1 h.2.2.1 q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 h'.2.2.1 q),
  matrix_linear_iff_lem_100.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (matrix_linear_iff_lem_100.1 h'.2.2.2 q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (CoreArithmeticNs1920 n (PolynomialRingsNs402 p))ˣ
def LinearRecurrenceNs14 (N : ℕ) (u : U n p) : Prop := CoreArithmeticNs2324 N u.1
variable {g u x y : U n p}
theorem polynomial_rings_exists_lem_14 : LinearRecurrenceNs14 N u ↔ 0 < N ∧ ∀ q, CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • u.1) ∧ CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • u⁻¹.1) := by
  simp only [LinearRecurrenceNs14, CoreArithmeticNs2324, matrix_linear_iff_lem_100, u.isUnit, true_and, coe_units_inv, forall_and]
theorem core_arithmetic_iff_lem_510 : LinearRecurrenceNs14 1 u ↔ ∀ q, CoreArithmeticNs816 q 1 u.1 ∧ CoreArithmeticNs816 q 1 u⁻¹.1 := by simp only [polynomial_rings_exists_lem_14, one_pos, true_and, Nat.cast_one, one_smul]
theorem LinearRecurrenceNs14.mul (h : LinearRecurrenceNs14 N x) (h' : LinearRecurrenceNs14 N' y) : LinearRecurrenceNs14 (N * N') (x * y) := combinatorics_graph_prop_of_mvpoly_poly_lem_126 h h'
theorem LinearRecurrenceNs14.core_arithmetic_eq_lem_90 (h : LinearRecurrenceNs14 N x) : LinearRecurrenceNs14 N x⁻¹ := polynomial_rings_exists_lem_14.2 ⟨h.1, fun q => ((polynomial_rings_exists_lem_14.1 h).2 q).symm⟩
theorem LinearRecurrenceNs14.convexMeasureDef_16 (h : LinearRecurrenceNs14 N x) (e : x = y) (e' : N = N' := by ring) : LinearRecurrenceNs14 N' y := e ▸ e' ▸ h
variable (p) in
def artin_galois_le_lem_2710 : (CoreArithmeticNs1920 n ℚ)ˣ →* U n p := Units.map (coeff_sum_mem_lem_80 p).mapMatrix.toMonoidHom
theorem core_arithmetic_eq_lem_7400 {α : CoreArithmeticNs1920 n ℚ} (h : ∃ A, matrixMatrixDef_106 A = (N : ℚ) • α) : CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • matrix_linear_prop_lem_860 p α) :=
  let ⟨A, e⟩ := h; matrix_iff_lem_102 (p := p) N α ▸ e ▸ core_arithmetic_eq_lem_18032 A
theorem core_arithmetic_eq_lem_8622 {α : (CoreArithmeticNs1920 n ℚ)ˣ} (h : CoreArithmeticNs3878 N α.1) : LinearRecurrenceNs14 N (artin_galois_le_lem_2710 p α) := let ⟨a, _, A, B, c, d⟩ := h
  polynomial_rings_exists_lem_14.2 ⟨a, fun _ => ⟨core_arithmetic_eq_lem_7400 ⟨A, c⟩, core_arithmetic_eq_lem_7400 (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem CoreArithmeticNs3878.tensor_liouville_prop_lem_2 {α : CoreArithmeticNs1920 n ℚ} (h : CoreArithmeticNs3878 N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem core_arithmetic_eq_of_norm_lem_38 (h : LinearRecurrenceNs14 N g) (c : CoreArithmeticNs816 q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : CoreArithmeticNs816 q 1 (g⁻¹.1 * b * g.1)) : CoreArithmeticNs816 q 1 (g⁻¹.1 * a * g.1) := by
  refine CoreArithmeticNs816.core_arithmetic_eq_lem_12460 ((schemes_curves_iff_lem_200 (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((polynomial_rings_exists_lem_14.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((polynomial_rings_exists_lem_14.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem norm_eq_lem_24 (h : LinearRecurrenceNs14 N g) (c : IsNormLePred52 (N ^ 2) x.1 1) (q) : CoreArithmeticNs816 q 1 (g⁻¹ * x * g).1 :=
  core_arithmetic_eq_of_norm_lem_38 h (norm_le_lem_270.1 c q) (by rw [mul_one, g.inv_mul]; exact matrix_linear_mem_lem_1998)
theorem mvpoly_poly_ne_zero_lem_320 (h : LinearRecurrenceNs14 N x) (c : ∀ q : primeDef_186 p, CoreArithmeticNs816 q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : PolynomialRingsNs402 p) • y.1 - (N : PolynomialRingsNs402 p) • x.1)) :
    IsNormLePred52 M (x⁻¹ * y).1 1 := norm_le_lem_270.2 fun q => (schemes_curves_iff_lem_200 h.1).1 ((schemes_curves_iff_lem_200 h.1).1 (by
  have := ((polynomial_rings_exists_lem_14.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, LinearRecurrenceNs14 N (u ^ j)) (m0 : 0 < M) : ∃ m, IsNormLePred52 M (u ^ (m + 1)).1 1 ∧ IsNormLePred52 M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => prime_norm_eq_lem (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((norm_le_lem_270.1 (hA _) q).symm.trans (norm_le_lem_270.1 (matrix_norm_iff_of_prime_lem hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (norm_le_lem_270.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ mvpoly_poly_ne_zero_lem_320 (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ mvpoly_poly_ne_zero_lem_320 (h _) fun q => (this q).symm⟩
theorem LinearRecurrenceNs14.pow (h : LinearRecurrenceNs14 1 u) (j : ℕ) : LinearRecurrenceNs14 1 (u ^ j) := LinearRecurrenceNs14.convexMeasureDef_16 (N := 1 ^ j) (x := u ^ j) (CoreArithmeticNs2324.pow h j) rfl (one_pow j)
theorem computable_eq_lem {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem core_arithmetic_eq_of_prime_lem_114 (hp : p.Prime) (h : LinearRecurrenceNs14 N g) (h' : LinearRecurrenceNs14 1 u) (c : ∀ q, CoreArithmeticNs816 q 1 (g⁻¹ * u * g).1) : LinearRecurrenceNs14 1 (g⁻¹ * u * g) := core_arithmetic_iff_lem_510.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [computable_eq_lem]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).polynomial_rings_eq_of_matrix_lem_20 (norm_eq_lem_24 h e q)⟩

theorem matrix_exists_lem_270 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (e : Loc p) (h2 : 2 < p) {z : CoreArithmeticNs1920 n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : CoreArithmeticNs1920 n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (PureShimura.CoreArithmeticNs2980.matrix_linear_eq_zero_of_norm_lem_2 e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.matrixDetDef_36 _).1 y.2)).ne this
theorem core_arithmetic_eq_lem_1532 (grp : IsMatrixLinearExistsPred648) (red : IsArtinGaloisExistsPred504) (rat : MvpolyPolyAnalyticStruct4) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsPolynomialRingsEventuallyPred20 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J matrix_eq_zero_lem_168 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have mvpolyPolyDef_950 := fun η η' => (r1 _ _ (matrix_eq_zero_lem_168 η)).1 _ _ (matrix_eq_zero_lem_168 η')
  have core_arithmetic_eq_lem_9840 := fun η : S => (r1 _ _ (matrix_eq_zero_lem_168 η)).2 (h η η.2).2.2.1
  have prop_fld_68 : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (matrix_eq_zero_lem_168 _)).1 _ _ (mvpolyPolyDef_950 η η').1).2.1 rfl
  let φ : S →* CoreArithmeticNs1920 e.s.N e.K := ⟨⟨J, by
    have := (polynomial_rings_mem_lem_516 e.hH.1 (core_arithmetic_eq_lem_9840 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← prop_fld_68, one_mul]⟩, prop_fld_68⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, matrix_linear_iff_lem_100.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (norm_le_lem_270.1 b q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 3) matrix_linear_mem_lem_1998⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 (by omega)) (core_arithmetic_eq_lem_9840 η).1
  obtain ⟨f, hf⟩ := e.IsSubmoduleIffPred e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := matrix_exists_lem_270 coeff_nat_deg_sum_iff_lem e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (core_arithmetic_eq_lem_9840 _).2.1 (core_arithmetic_eq_lem_9840 _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((mvpolyPolyDef_950 _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
