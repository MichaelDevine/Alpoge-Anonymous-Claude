import Proofs.MatrixLinear.MatrixLinearNs718
import Proofs.ArtinGalois.ArtinGaloisNs1208ComplexAnalytic58
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1208
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def core_arithmetic_le_lem_14 (W : ValuationSubring K) : W →+* PolynomialRingsNs1156 W := IsLocalRing.residue W
theorem matrix_linear_eq_lem_8380 (a : W) : matrixLinearDef_666 W a = core_arithmetic_le_lem_14 W a := dif_pos a.2
theorem matrix_linear_mem_lem_1366 (h : a ∈ W) (k : b ∈ W) : matrixLinearDef_666 W (a * b) = matrixLinearDef_666 W a * matrixLinearDef_666 W b :=
  (matrix_linear_eq_lem_8380 (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (matrix_linear_eq_lem_8380 _).symm (matrix_linear_eq_lem_8380 _).symm))
theorem matrix_linear_mem_lem_1624 (h : a ∈ W) (k : b ∈ W) : matrixLinearDef_666 W (a + b) = matrixLinearDef_666 W a + matrixLinearDef_666 W b :=
  (matrix_linear_eq_lem_8380 (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (matrix_linear_eq_lem_8380 _).symm (matrix_linear_eq_lem_8380 _).symm))
theorem sum_mem_lem_1288 (h : a ∈ W) (n : ℕ) : matrixLinearDef_666 W (a ^ n) = matrixLinearDef_666 W a ^ n :=
  (matrix_linear_eq_lem_8380 (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (matrix_linear_eq_lem_8380 _).symm))
theorem matrix_linear_eq_zero_lem_638 : matrixLinearDef_666 W 0 = 0 := (matrix_linear_eq_lem_8380 0).trans (map_zero _)
theorem matrix_det_ne_zero_lem_8 (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : matrixLinearDef_666 W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((matrix_linear_mem_lem_1366 h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((matrix_linear_eq_lem_8380 1).trans (map_one _))))
theorem matrix_det_eq_lem_374 {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : matrixLinearDef_666 W A.det = (Matrix.of fun i j => matrixLinearDef_666 W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, matrix_linear_eq_lem_8380, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (matrix_linear_eq_lem_8380 ⟨_, h i j⟩).symm)
theorem matrix_eq_lem_1402 [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : ArtinGaloisNs2824 V W]
    [o' : ArtinGaloisNs2824 V W'] [h_step_hyp_44458 : ArtinGaloisNs2824 W W'] (c : PolynomialRingsNs1156 V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : PolynomialRingsNs1156 W', c • x = matrixLinearDef_666 W' q * x ∧ c • x = matrixLinearDef_666 W q • x) ∧
      ∀ u : σ → PolynomialRingsNs1156 W, (matrixLinearDef_666 W q, matrixLinearDef_666 W q) ∈ PolynomialRingsNs1928 u i := by
  obtain ⟨q, rfl⟩ : ∃ q, core_arithmetic_le_lem_14 V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (core_arithmetic_le_lem_14 V q) = matrixLinearDef_666 W' q.1 := matrix_linear_eq_lem_8380 q ▸ o'.mvpoly_poly_le_lem_86.2 q
  refine ⟨q, o.mvpoly_poly_le_lem_86.1.ge q.2, o'.mvpoly_poly_le_lem_86.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [h_step_hyp_44458.mvpoly_poly_le_lem_86.2, map_ratCast]
  · rw [show matrixLinearDef_666 W q.1 = o.β (core_arithmetic_le_lem_14 V q) from matrix_linear_eq_lem_8380 q ▸ (o.mvpoly_poly_le_lem_86.2 q).symm]
    exact artin_galois_mem_lem_1220 (W := V.toSubring) (o.β.comp (core_arithmetic_le_lem_14 V)) q
theorem matrix_linear_eq_lem_696 {z : σ → L} {C C' : L →+ L} (h : MatrixLinearNs240 p z C) (h' : MatrixLinearNs240 p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem matrix_linear_prop_of_prime_lem_12 (matrix_linear_eq_lem_536 : IsMatrixLinearExistsPred424) (polynomial_rings_prop_of_matrix_det_lem_6 : IsDetExistsPred26) (matrix_linear_eq_lem_3254 : IsDerivNormExistsPred6) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : MatrixLinearNs718 (k := F) (β ∘ v) D) (f' : MatrixLinearNs718 (k := F) v D') {z C} (c : MatrixLinearNs240 p z C) (n : matrix_linear_eq_lem_128 D z ≠ 0) {h x : L} {y}
    (e : (matrixLinearDef_180 β (h ^ p * matrix_linear_eq_lem_128 D z * x), y) ∈ PolynomialRingsNs1928 v i) : ∃ y, (matrixLinearDef_180 β (h * matrix_linear_eq_lem_128 D z * C x), y) ∈ PolynomialRingsNs1928 v i := by
  obtain ⟨C₁, c₁⟩ := matrix_linear_eq_lem_536 p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := matrix_linear_eq_lem_536 p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := polynomial_rings_prop_of_matrix_det_lem_6 p F L σ _ D hp f C₁ z c₁ n
  rw [matrix_linear_eq_lem_696 c c₃, mul_assoc, mul_comm (matrix_linear_eq_lem_128 D z), ← k, ← c₁.lin, (matrix_linear_eq_lem_3254 p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact artin_galois_exists_of_prod_lem hp.pos c₂.lin c₂.mon e
variable {W : CoreArithmeticNs2910} (R : PolynomialRingsNs6 W) [PolynomialRingsNs1660 K] [PolynomialRingsNs1660 L] {v : σ → K}
include R
theorem matrix_linear_eventually_lem_88 (h : (a, b) ∈ PolynomialRingsNs1928 v i) : ∀ᶠ p in CombinatoricsGraphNs812, a ∈ W K p ∧ b ∈ W K p ∧ (matrixLinearDef_666 (W K p) a, matrixLinearDef_666 (W K p) b) ∈ PolynomialRingsNs1928 (matrixLinearDef_666 (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := InjStruct4 h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show matrixLinearDef_666 _ a = _ from matrix_linear_eq_lem_8380 ⟨a, x⟩, show matrixLinearDef_666 _ b = _ from matrix_linear_eq_lem_8380 ⟨b, y⟩, show matrixLinearDef_666 (W K p) ∘ v = core_arithmetic_le_lem_14 _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => matrix_linear_eq_lem_8380 ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem matrix_linear_eventually_lem_4 [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ PolynomialRingsNs1928 v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W L p)], matrixLinearDef_666 (W L p) x ∈ span ((PolynomialRingsNs1928 (matrixLinearDef_666 (W K p) ∘ v) i).map (RingHom.fst _ _)) (matrixLinearDef_666 (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => matrix_linear_eq_zero_lem_638 (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [matrix_linear_mem_lem_1624 c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, matrix_linear_eventually_lem_88 R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, matrix_linear_mem_lem_1366 (W := W L p) (a := algebraMap K L c) (o.mvpoly_poly_le_lem_86.1.ge b.1) d, ← o.mvpoly_poly_le_lem_86.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (PolynomialRingsNs1928 (matrixLinearDef_666 (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem matrix_linear_eventually_of_submodule_lem_2 (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48) [PolynomialRingsNs1660 ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ℚ p) (W L p)],
    IsPolynomialRingsExistsPred102 (W ℚ p) (W L p) (G ^ n * H) = IsPolynomialRingsExistsPred102 _ _ G ^ n * IsPolynomialRingsExistsPred102 _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((matrix_linear_eq_lem_7804 W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [PolynomialRingsNs1660 K] in
theorem core_arithmetic_prop_lem_12 {u : σ → L} {D} (f : MatrixLinearNs718 (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : PolynomialRingsNs1660 K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ MatrixLinearNs718 (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := ArtinGaloisStruct12 u f.fin
  choose D' h using fun a => deriv_sum_eq_of_coeff_lem top (D a) (f.dual a)
  refine ⟨K, _, ⟨(separable_finite_lem top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (separable_finite_lem top).2.1,
    (separable_finite_lem top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (PolynomialRingsNs1660.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48) (matrix_linear_eq_lem_8648 : IsFinrankEventuallyPred2) (matrix_linear_eq_lem_536 : IsMatrixLinearExistsPred424) (polynomial_rings_prop_of_matrix_det_lem_6 : IsDetExistsPred26) (matrix_linear_eq_lem_3254 : IsDerivNormExistsPred6) : IsFinrankLogAbsExistsPred := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg sum_exists_lem_330 M O u i D w polynomial_rings_iff_lem_218 tac_step_4 f val_iff_lem_160 polynomial_rings_lt_lem_158 hy g artinGaloisDef_1108
  refine or_iff_not_imp_left.2 fun schemes_curves_prop_lem_1272 => ?_
  have : PolynomialRingsNs1660 ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := core_arithmetic_prop_lem_12 f
  obtain ⟨A, h, n, m, κ, T, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, ConvexMeasureNs1902, h_step_hyp_62068, hT, lt, n1, polynomial_rings_not_lem_24⟩ := pre f'.ind top O val_iff_lem_160.1 val_iff_lem_160.2.1 val_iff_lem_160.2.2 I fg sum_exists_lem_330 polynomial_rings_iff_lem_218 s0 polynomial_rings_lt_lem_158 hy artinGaloisDef_1108 (not_lt.1 schemes_curves_prop_lem_1272)
  refine ⟨_, lt, ?_⟩
  obtain ⟨core_arithmetic_eq_lem_10966, rfl⟩ := id polynomial_rings_iff_lem_218
  obtain ⟨tendstoDef_4, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (sum_exists_lem_330 r)
  choose y hy using fun x : m => matrix_linear_ne_zero_of_mvpoly_poly_lem_16 _ (n1 x x.2).1
  have k := matrix_linear_eq_lem_7804 W R ℚ L
  filter_upwards [tac_step_4, (matrix_linear_eq_lem_7804 W R K L).1, (matrix_linear_eq_lem_7804 W R ℚ K).1, k.2.2.1 _ core_arithmetic_eq_lem_10966.finite_toSet, k.2.2.1 _ tendstoDef_4.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((matrix_linear_eventually_of_submodule_lem_2 R matrix_linear_eq_lem_7804 fg (sum_exists_lem_330 r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (matrix_linear_eventually_lem_4 R matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (polynomial_rings_not_lem_24 r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ polynomial_rings_iff_lem_218 polynomial_rings_iff_lem_218).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (matrix_linear_eq_lem_8648 W R K L).1 fin, (matrix_linear_eq_lem_8648 W R L L).2 σ _ D f,
    (matrix_linear_eq_lem_8648 W R K K).2 σ v D' f', R.mem L h, R.mem L (matrix_linear_eq_lem_128 D z), R.mem L (matrix_linear_eq_lem_128 D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), matrix_linear_eventually_lem_88 R h_step_hyp_62068,
    (eventually_all_finset core_arithmetic_eq_lem_10966).2 fun x a => (R.mem L x).and (matrix_linear_eventually_lem_88 R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((matrix_linear_eventually_lem_88 R (hy x)).and ((eventually_all_finset tendstoDef_4).2 fun γ a => (R.mem L γ).and
      (matrix_linear_eventually_lem_4 R matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p tac_step_4 ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG idealDef_142 mvpoly_poly_le_of_submodule_lem tr fL artinGaloisDef_710 log_height_discr_finrank_exists_lem h_step_hyp_22870 h_step_hyp_48402 witt_subspace_eq_lem_2366 h_step_hyp_62068 core_arithmetic_le_lem_5014 em lp hp
  intro _ C c j r h_val_hyp_42 combinatorics_graph_eq_lem_5482 γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := artinGaloisDef_710
  have h_step_hyp_43616 : matrix_linear_eq_lem_128 D₁ (matrixLinearDef_666 (W L p) ∘ z) = matrixLinearDef_666 _ (matrix_linear_eq_lem_128 D z) := by
    refine .trans ?_ (matrix_det_eq_lem_374 fun a b => (d₁ a _ (witt_subspace_eq_lem_2366 b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (witt_subspace_eq_lem_2366 b)).2)
  rw [show matrixLinearDef_666 (W L p) ∘ algebraMap K L ∘ v = o.β ∘ matrixLinearDef_666 (W K p) ∘ v from funext fun j => (o.mvpoly_poly_le_lem_86.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) h_val_hyp_42
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := matrix_eq_lem_1402 (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (matrixLinearDef_180 o.β (matrixLinearDef_666 _ h ^ p * matrix_linear_eq_lem_128 D₁ (matrixLinearDef_666 (W L p) ∘ z) * γ), y) ∈ PolynomialRingsNs1928 (matrixLinearDef_666 (W K p) ∘ v) i := by
    rw [h_step_hyp_43616, show matrixLinearDef_666 (W L p) h ^ p = (matrixLinearDef_666 _ h ^ s) ^ j * matrixLinearDef_666 _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← combinatorics_graph_eq_lem_5482], mul_assoc (_ ^ j)]
    refine artin_galois_exists_of_submodule_lem (k := PolynomialRingsNs1156 (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := matrixLinearDef_666 _ '' tendstoDef_4)
      (t' := matrixLinearDef_666 _ '' t r) (m := matrixLinearDef_666 _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, matrix_linear_eq_lem_9940, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ matrix_linear_eq_lem_9940.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← sum_mem_lem_1288 log_height_discr_finrank_exists_lem, ← matrix_linear_mem_lem_1366 (pow_mem log_height_discr_finrank_exists_lem s) (e2 γ b).1, ← matrix_linear_mem_lem_1366 (mul_mem (pow_mem log_height_discr_finrank_exists_lem s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (idealDef_142 r h_val_hyp_42).2.2 x a
      rw [mul_right_comm, ← sum_mem_lem_1288 log_height_discr_finrank_exists_lem, ← matrix_linear_mem_lem_1366 (pow_mem log_height_discr_finrank_exists_lem _) e1, ← matrix_linear_mem_lem_1366 (mul_mem (pow_mem log_height_discr_finrank_exists_lem _) e1) h_step_hyp_22870]
      exact e2
    · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := idealDef_142 r h_val_hyp_42
      rwa [← bG.1, ← mvpoly_poly_eq_lem_1986.1, ht, polynomial_rings_eq_lem_4406, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := matrix_linear_prop_of_prime_lem_12 matrix_linear_eq_lem_536 polynomial_rings_prop_of_matrix_det_lem_6 matrix_linear_eq_lem_3254 hp o.β f₁ f₂ c (h_step_hyp_43616 ▸ matrix_det_ne_zero_lem_8 ConvexMeasureNs1902 h_step_hyp_22870 h_step_hyp_48402) b
  obtain ⟨x, wittSubspaceDef_836, h_step_hyp_41734, -, e, d⟩ : ∃ x ∈ span ℚ (core_arithmetic_eq_lem_10966 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ matrixLinearDef_666 _ x = C γ ∧
      (matrixLinearDef_666 _ κ * Algebra.trace _ _ (matrixLinearDef_666 _ h * matrixLinearDef_666 _ (matrix_linear_eq_lem_128 D z) * C γ), matrixLinearDef_666 _ (T x)) ∈ PolynomialRingsNs1928 (matrixLinearDef_666 (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (core_arithmetic_eq_lem_10966 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ matrixLinearDef_666 _ x = y ∧
      (matrixLinearDef_666 _ κ * Algebra.trace _ _ (matrixLinearDef_666 _ h * matrixLinearDef_666 _ (matrix_linear_eq_lem_128 D z) * y), matrixLinearDef_666 _ (T x)) ∈ PolynomialRingsNs1928 (matrixLinearDef_666 (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, matrix_linear_eq_zero_lem_638, by
        rw [mul_zero, map_zero, mul_zero, map_zero, matrix_linear_eq_zero_lem_638]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (tac_step_4 C c _ r h_val_hyp_42 combinatorics_graph_eq_lem_5482 γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, matrix_linear_eq_lem_9940⟩ := core_arithmetic_le_lem_5014 x a
      have := tr.2 _ (mul_mem (mul_mem log_height_discr_finrank_exists_lem h_step_hyp_22870) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← matrix_linear_mem_lem_1366 log_height_discr_finrank_exists_lem h_step_hyp_22870, ← matrix_linear_mem_lem_1366 (mul_mem log_height_discr_finrank_exists_lem h_step_hyp_22870) e1, this.2, ← matrix_linear_mem_lem_1366 h_step_hyp_62068.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, polynomial_rings_le_lem_1128⟩ ⟨x', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl, polynomial_rings_exists_lem_690⟩
      refine ⟨x + x', add_mem a1 mvpoly_poly_eq_lem_1986, add_mem a2 polynomial_rings_eq_lem_4406, map_add T x x' ▸ add_mem a3 polynomial_rings_eq_lem_3516, matrix_linear_mem_lem_1624 a2 polynomial_rings_eq_lem_4406, ?_⟩
      rw [map_add, matrix_linear_mem_lem_1624 a3 polynomial_rings_eq_lem_3516, mul_add, map_add, mul_add]
      exact add_mem polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690
    · rintro c _ - ⟨x, a1, a2, a3, rfl, polynomial_rings_le_lem_1128⟩
      obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, matrix_linear_mem_lem_1366 core_arithmetic_exists_lem_182 a2, matrix_linear_mem_lem_1366 witt_subspace_eq_lem_336 a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem core_arithmetic_exists_lem_182 a2, mul_mem witt_subspace_eq_lem_336 a3, (e _).1.symm, mul_mem (b _) polynomial_rings_le_lem_1128⟩
  rw [h_step_hyp_43616] at b
  obtain ⟨x', a1, a2, a3⟩ := (mvpoly_poly_le_of_submodule_lem x wittSubspaceDef_836 h_step_hyp_41734).2 ((o.mvpoly_poly_le_lem_86.2 _).symm.trans (by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_8 f₂.ind d (mul_mem h_step_hyp_62068.2.2 b), matrix_linear_eq_zero_lem_638, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1208
theorem MatrixLinearNs2160.MatrixLinearNs718.val (matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48) (matrix_linear_eq_lem_8648 : IsFinrankEventuallyPred2) (matrix_linear_eq_lem_536 : IsMatrixLinearExistsPred424) (polynomial_rings_prop_of_matrix_det_lem_6 : IsDetExistsPred26) (matrix_linear_eq_lem_3254 : IsDerivNormExistsPred6) : IsFinrankLogAbsExistsPred := ArtinGaloisNs1208.val matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648 matrix_linear_eq_lem_536 polynomial_rings_prop_of_matrix_det_lem_6 matrix_linear_eq_lem_3254
