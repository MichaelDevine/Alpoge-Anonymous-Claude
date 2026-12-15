import Proofs.CoreArithmetic.CoreArithmeticNs1874CoreArithmeticNs1036
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282 PolynomialRingsNs244)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ Λ' : ArtinGaloisFramesNs l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : CoreArithmeticNs1920 n R} {v : Rˣ}
def matrixLinearDef_1312 (A : Subring R) : Subring (CoreArithmeticNs1920 n R) := (A.subtype.mapMatrix : CoreArithmeticNs1920 n A →+* CoreArithmeticNs1920 n R).range
theorem core_arithmetic_iff_lem_516 : M ∈ matrixLinearDef_1312 A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem convex_measure_eq_lem_158 {a : R} (h : a ∈ A) (k : M ∈ matrixLinearDef_1312 A) : a • M ∈ matrixLinearDef_1312 A := core_arithmetic_iff_lem_516.2 fun i j => mul_mem h (core_arithmetic_iff_lem_516.1 k i j)
theorem core_arithmetic_mem_lem_400 (γ : CoreArithmeticNs1036 H A) (h : M ∈ G H Λ A) : M ∈ matrixLinearDef_1312 A := core_arithmetic_iff_lem_516.2 (MatrixLinearNs2.matrix_linear_mem_lem_2114 γ.d.two h)
variable (A v) in
def ConvexMeasureNs1758 (M N : CoreArithmeticNs1920 n R) : Prop := v⁻¹.1 • (M - N) ∈ matrixLinearDef_1312 A
theorem ConvexMeasureNs1758.rfl : ConvexMeasureNs1758 A v M M := by rw [ConvexMeasureNs1758, sub_self, smul_zero]; exact zero_mem _
theorem ConvexMeasureNs1758.mul (h : ConvexMeasureNs1758 A v M N) (h' : ConvexMeasureNs1758 A v M' N') (a : M' ∈ matrixLinearDef_1312 A) (b : N ∈ matrixLinearDef_1312 A) : ConvexMeasureNs1758 A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [ConvexMeasureNs1758, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem ConvexMeasureNs1758.IsSubmoduleAbsExistsPred2 (h : ConvexMeasureNs1758 A v M N) (a : v.1 ∈ A) (b : N ∈ matrixLinearDef_1312 A) : M ∈ matrixLinearDef_1312 A := by
  simpa [smul_smul] using add_mem (convex_measure_eq_lem_158 a h) b
theorem ConvexMeasureNs1758.val_lt_lem_128 (h : ConvexMeasureNs1758 A v M N) {k k' : CoreArithmeticNs1920 n R} (a : k ∈ matrixLinearDef_1312 A) (b : k' ∈ matrixLinearDef_1312 A) : ConvexMeasureNs1758 A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [ConvexMeasureNs1758, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem mvpoly_poly_tot_deg_iff_lem_10 {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem combinatorics_graph_exists_lem_224 (γ : CoreArithmeticNs1036 H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ CombinatoricsGraphNs300 H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.toArtinGaloisNs636
  have hj := matrix_linear_ne_zero_lem_768 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.artin_galois_exists_lem_268 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := det_eq_lem_278 γ.d.toArtinGaloisNs636 hm
  obtain ⟨r, r1, r2⟩ := core_arithmetic_exists_lem_974 up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨core_arithmetic_exists_lem_1256 c (artin_galois_mem_lem_760 e h) (-(r * a⁻¹.1)) a.1, _, core_arithmetic_prop_lem_1438 δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, core_arithmetic_le_lem_3198 c (artin_galois_mem_lem_760 e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (matrix_linear_eq_lem_7682 δ hj _), mul_one, ← mul_assoc, matrix_linear_eq_lem_7682 δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : CoreArithmeticNs1920 n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem ideal_iff_lem_10 : PolynomialRingsNs244 O v g ↔ ConvexMeasureNs1758 O.toSubring v g 1 := by
  simp only [PolynomialRingsNs244, ConvexMeasureNs1758, core_arithmetic_iff_lem_516, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem val_lt_of_mvpoly_poly_lem_10 (d : IsIdealExistsPred O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem abelianHeightsDef_410 (d : IsIdealExistsPred O v) {M : CoreArithmeticNs1920 n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ ConvexMeasureNs1758 O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [ConvexMeasureNs1758, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, core_arithmetic_iff_lem_516, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (val_lt_of_mvpoly_poly_lem_10 d _)
theorem core_arithmetic_exists_lem_936 (γ : CoreArithmeticNs1036 H O.toSubring) (d : IsIdealExistsPred O v) (h : g ∈ G H Λ ⊤) (c : ConvexMeasureNs1758 O.toSubring v g 1) :
    ∃ a ∈ CoreArithmeticNs3786 H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ CoreArithmeticNs3786 H Λ ⊤ 1, g = a * t * a' ∧ ConvexMeasureNs1758 O.toSubring v a 1 ∧
      ConvexMeasureNs1758 O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.d.two (γ.d.int h (core_arithmetic_iff_lem_516.1 (c.IsSubmoduleAbsExistsPred2 (core_arithmetic_eq_lem_4108 d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := matrix_linear_exists_lem_162 γ.d.toArtinGaloisNs636 m
  rw [← abelianHeightsDef_410 d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.abelianHeightsDef_4 γ.d (residue _) (fun a b => core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.d.submodule_eq_lem_354 a b trivial)
    (matrix_linear_mem_lem_466 γ.d.toArtinGaloisNs636 m) e (matrix_linear_mem_lem_1222 m) (matrix_linear_mem_lem_1222 m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 (γ.map (residue _)).d (one_mem _) core_arithmetic_eq_lem_19852 (by rw [one_mul, mul_one, combinatorics_graph_lt_lem_458]) (one_mem _)
    (combinatorics_graph_mem_lem_258 _ γ.d.two a1) (core_arithmetic_mem_lem_750 _ (fun _ _ => trivial) t1) (combinatorics_graph_mem_lem_258 _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, combinatorics_graph_mem_lem_258 _ γ.d.two a1, _, core_arithmetic_mem_lem_750 _ (fun a _ => a.2) t1, _, combinatorics_graph_mem_lem_258 _ γ.d.two a2, rfl, (abelianHeightsDef_410 d).1 f.symm, (abelianHeightsDef_410 d).1 f'.symm⟩
end
variable (E : WittSubspaceNs282 p ε K F) {a : K} {r : ℤ} {g g' : CoreArithmeticNs1920 n K}
def injDef_42 : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem absDef_32 : (0 : ℤ) < ε := Int.natCast_pos.2 E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2
theorem val_le_of_mvpoly_poly_lem : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.val_exists_of_mvpoly_poly_lem.2.2.2.1, ← map_natCast E.ι, ← E.val_exists_of_mvpoly_poly_lem.2.2.1]; rfl)
theorem core_arithmetic_eq_lem_630 (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← val_le_of_mvpoly_poly_lem, ← map_zpow]; rfl
theorem core_arithmetic_iff_lem_424 (q) : (H.tensorPower q E.ϖ).map E.ι = H.tensorPower ((ε : ℤ) • q) E.v := (convex_measure_eq_of_matrix_lem_154 E.ι q _).trans (by rw [val_le_of_mvpoly_poly_lem, witt_subspace_eq_lem_2484])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (mvpoly_poly_tot_deg_iff_lem_10 b).trans ((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, core_arithmetic_eq_lem_630, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem matrix_linear_exists_lem_686 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, absDef_32 E])
theorem prime_le_lem_88 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem core_arithmetic_iff_lem_430 : g.map E.ι ∈ matrixLinearDef_1312 E.O.toSubring ↔ g ∈ matrixLinearDef_1312 E.W.toSubring := by
  rw [core_arithmetic_iff_lem_516, core_arithmetic_iff_lem_516]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def absDef_436 : CoreArithmeticNs1920 n K →* CoreArithmeticNs1920 n F where
  toFun g := H.tensorPower (-ν) E.v * g.map E.ι * H.tensorPower ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, core_arithmetic_eq_lem_15172]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.tensorPower ν E.v), combinatorics_graph_eq_lem_540, one_mul]
theorem inj_card_abs_le_lem : absDef_436 H ν E g = H.tensorPower (-ν) E.v * g.map E.ι * H.tensorPower ν E.v := rfl
theorem core_arithmetic_eq_lem_15434 (i j) : absDef_436 H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := core_arithmetic_eq_lem_988 _ _ _ i j
variable (γ : CoreArithmeticNs1036 H E.W.toSubring)
include γ
theorem convexMeasureDef_680 : CoreArithmeticNs1036 H K := γ.map E.W.toSubring.subtype
theorem core_arithmetic_eq_lem_11810 : CoreArithmeticNs1036 H E.O.toSubring := γ.map (injDef_42 E)
theorem diffOnDiffProdDef : CoreArithmeticNs1036 H F := (convexMeasureDef_680 E γ).map E.ι
theorem core_arithmetic_mem_lem_968 (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := combinatorics_graph_mem_lem_60 _ (convexMeasureDef_680 E γ).d.two (fun _ _ => trivial) h
theorem core_arithmetic_mem_lem_1224 (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := combinatorics_graph_mem_lem_60 _ (convexMeasureDef_680 E γ).d.two (fun a => (E.int a).2) h
theorem core_arithmetic_mem_lem_1130 (h : g ∈ G H Λ ⊤) : absDef_436 H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _)) (core_arithmetic_mem_lem_968 E γ h)) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _))
theorem core_arithmetic_mem_lem_1190 {Ψ} (h : g ∈ U H ⊤ Ψ) : absDef_436 H ν E g ∈ U H ⊤ Ψ := core_arithmetic_mem_lem_612 (combinatorics_graph_mem_lem_258 _ (convexMeasureDef_680 E γ).d.two h)
theorem abs_le_lem_708 (i) : absDef_436 H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [inj_card_abs_le_lem, show (x H i a).map E.ι = _ from matrix_eq_lem_446 E.ι (convexMeasureDef_680 E γ).d.two i a, matrix_linear_eq_zero_lem_672, mul_assoc, core_arithmetic_eq_lem_15172, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem sum_eq_lem_52 (h : g ∈ G H Λ ⊤) (c : ConvexMeasureNs1758 E.O.toSubring E.v (absDef_436 H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : PolynomialRingsNs1660 H Λ 1 := core_arithmetic_eq_lem_14434 γ.d.submodule_eq_lem_354
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := core_arithmetic_exists_lem_936 (core_arithmetic_eq_lem_11810 E γ) E.val_exists_of_mvpoly_poly_lem.2.1 (core_arithmetic_mem_lem_1130 E γ h) c
  refine γ.d.int h (core_arithmetic_iff_lem_516 (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (convexMeasureDef_680 E γ).d.combinatorics_graph_exists_lem_480 r.mvpoly_poly_eq_lem_14 r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 (diffOnDiffProdDef E γ).d (core_arithmetic_mem_lem_1190 E γ b) (matrix_linear_mem_lem_466 (diffOnDiffProdDef E γ).d.toArtinGaloisNs636 (core_arithmetic_mem_lem_1130 E γ s1)) (by
    have := CombinatoricsGraphNs4.matrix_linear_le_lem_378 (w := w) (g := absDef_436 H ν E s) (fun i j f => by rw [core_arithmetic_eq_lem_15434, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (core_arithmetic_mem_lem_1190 E γ b') a1 (core_arithmetic_mem_lem_592 t1) a2 e
  have k : ∀ {ρ u}, u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ → ConvexMeasureNs1758 E.O.toSubring E.v (absDef_436 H ν E u) 1 → u ∈ matrixLinearDef_1312 E.W.toSubring := fun b c =>
    core_arithmetic_iff_lem_516.2 (γ.d.core_arithmetic_mem_lem_1016 b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (core_arithmetic_mem_lem_474 (convexMeasureDef_680 E γ).d.toArtinGaloisNs636 b i).symm ▸ one_mem _
      have := core_arithmetic_iff_lem_516.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, core_arithmetic_eq_lem_15434, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact matrix_linear_exists_lem_686 E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((core_arithmetic_iff_lem_430 E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← combinatorics_graph_eq_lem_540 ν E.v, ← mul_assoc, core_arithmetic_eq_lem_13956 (core_arithmetic_mem_lem_592 t1) (core_arithmetic_mem_lem_1110 _ _), ← f, inj_card_abs_le_lem]
    simp only [mul_assoc, combinatorics_graph_eq_lem_540, mul_one]
    rw [← mul_assoc, combinatorics_graph_eq_lem_540, one_mul]]
  exact core_arithmetic_mem_lem_400 (core_arithmetic_eq_lem_11810 E γ) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (Λ := Λ) t1)
theorem matrix_linear_eq_of_matrix_lem_4 (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : WittSubspaceNs754 H Λ E.W.toSubring E.ϖ g 0)
    (c : absDef_436 H ν E g ∈ matrixLinearDef_1312 E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, ConvexMeasureNs1758 E.O.toSubring E.v (absDef_436 H ν E g) (k.map E.ι) := by
  have σ := γ.d.submodule_eq_lem_354
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have φ := core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ matrixLinearDef_1312 E.O.toSubring := fun a => (core_arithmetic_iff_lem_430 E).2 (core_arithmetic_mem_lem_400 γ a)
  let J : Submonoid (CoreArithmeticNs1920 n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, ConvexMeasureNs1758 E.O.toSubring E.v (absDef_436 H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.IsSubmoduleAbsExistsPred2 φ.mem (ci a')) (ci a)⟩ }
  have h_le_hyp_14828 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 core_arithmetic_le_lem_4728 b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← core_arithmetic_eq_lem_630, ← map_mul] at b
      refine ⟨_, MatrixLinearNs2.matrix_linear_le_lem_2054 i0 ((L _).2 ⟨core_arithmetic_le_lem_4728, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [abs_le_lem_708 E γ, e, ← core_arithmetic_eq_lem_630, ← map_mul, ← matrix_eq_lem_446 E.ι h_zmod_eq_hyp_30.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [abs_le_lem_708 E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine matrix_eq_lem_446 E.O.toSubring.subtype (core_arithmetic_eq_lem_11810 E γ).d.two i ⟨_, b⟩ ▸ (abelianHeightsDef_410 E.val_exists_of_mvpoly_poly_lem.2.1).1 ?_
    rw [matrix_eq_lem_446 _ (core_arithmetic_eq_lem_11810 E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.2.1 _).2 (by
      have := prime_le_lem_88 E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), matrix_linear_ne_zero_lem_14]
  obtain ⟨u, u1, _, ⟨s, s0, j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, rfl⟩, rfl⟩ := SchemesCurvesNs32 h_zmod_eq_hyp_30 σ (Z := {z | ∃ s ∈ CombinatoricsGraphNs300 H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi linear_recurrence_eq_lem_486 e a _ ⟨s, ⟨s1, w, s2⟩, y, core_arithmetic_le_lem_1694, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := s2.1.pass h_zmod_eq_hyp_30 s1 hi linear_recurrence_eq_lem_486
    obtain ⟨j', -, e2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := s2.1.pass h_zmod_eq_hyp_30 s1 (matrix_linear_ne_zero_lem_768 e hi) (artin_galois_mem_lem_760 e linear_recurrence_eq_lem_486)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, core_arithmetic_ne_zero_lem_70]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (h_le_hyp_14828 _ _ p1 p2 f) core_arithmetic_le_lem_1694, mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_592 p1 p2 trivial) y2, rfl⟩, by
        rw [matrix_linear_ne_zero_lem_14, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := combinatorics_graph_exists_lem_224 γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, CombinatoricsGraphNs300.mul ⟨s1, w, s2⟩ r1, _, mul_mem (h_le_hyp_14828 j' (c * a⁻¹.1) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 ?_) core_arithmetic_le_lem_1694,
      mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_592 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, matrix_linear_eq_zero_lem_1654 e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (matrix_linear_mem_lem_466 h_zmod_eq_hyp_30 s1) witt_subspace_eq_lem_336 (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (core_arithmetic_eq_lem_14434 σ) ⟨1, CombinatoricsGraphNs300.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, CombinatoricsGraphNs300.mul (CombinatoricsGraphNs300.tor (matrix_linear_mem_lem_2716 t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.convex_measure_mem_lem_12
  obtain ⟨q, s, s1, w, s2, rfl⟩ := core_arithmetic_exists_lem_190 (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.1) γ s0
  obtain ⟨μ, hμ⟩ := det_sum_exists_lem w ν
  have hq := core_arithmetic_mem_lem_1134 (core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.1) γ ((WittSubspaceNs754.CoreArithmeticNs3786 u1).artin_galois_eq_lem_766 (((WittSubspaceNs754.tensorPower q).core_arithmetic_mem_lem_500 (.G s1)).core_arithmetic_mem_lem_500 (.U core_arithmetic_eq_lem_9840))) h
  have e1 : absDef_436 H ν E (H.tensorPower q E.ϖ * s) = H.tensorPower (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [inj_card_abs_le_lem, Matrix.map_mul, core_arithmetic_iff_lem_424, ← mul_assoc, core_arithmetic_eq_lem_15122, mul_assoc, CombinatoricsGraphNs4.tensorPower (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, core_arithmetic_eq_lem_15122]
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_162 h_matrix_hyp_46 (mul_mem (core_arithmetic_mem_lem_1224 E γ s1) ((core_arithmetic_eq_lem_11810 E γ).d.int (core_arithmetic_mem_lem_1130 (ν := ν) E γ (matrix_linear_le_lem_1520 core_arithmetic_eq_lem_9840))
    (core_arithmetic_iff_lem_516.1 (mvpolyPolyDef_950.elim fun _ a => a.2.IsSubmoduleAbsExistsPred2 φ.mem (ci a.1)))))
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (core_arithmetic_eq_lem_11810 E γ).d.core_arithmetic_mem_lem_1198 (core_arithmetic_mem_lem_1190 (ν := ν) E γ u1) (core_arithmetic_mem_lem_1110 (-ν + (ε : ℤ) • q + μ) E.v) (core_arithmetic_iff_lem_516.1 (by
    have := mul_mem c (core_arithmetic_mem_lem_400 (core_arithmetic_eq_lem_11810 E γ) core_arithmetic_le_lem_1694)
    rwa [map_mul, map_mul, e1, mul_assoc (H.tensorPower _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := matrix_linear_eq_lem_6816 φ σ fun i => by
    have := MatrixLinearNs2.matrix_linear_mem_lem_2114 (core_arithmetic_eq_lem_11810 E γ).d.two (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (Λ := Λ) polynomial_rings_eq_lem_4406) i i
    rwa [ArtinGaloisNs1828.tensorPower, diagonal_apply_eq] at this
  obtain ⟨s', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_exists_lem_162 h_zmod_eq_hyp_30 s1
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := combinatorics_graph_exists_of_abs_lem (Λ' := Λ') σ (absDef_32 E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.core_arithmetic_eq_lem_90 witt_subspace_eq_lem_3180).ex h_zmod_eq_hyp_30 witt_subspace_eq_lem_2272 i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, linear_recurrence_eq_lem_486, w', linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := combinatorics_graph_exists_lem_374 γ.x matrix_linear_le_lem_2040
  obtain ⟨k', linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := matrix_linear_exists_lem_162 h_zmod_eq_hyp_30 linear_recurrence_eq_lem_486
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, core_arithmetic_eq_lem_12000, one_mul]; exact .rfl⟩ mvpolyPolyDef_950) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := h_zmod_eq_hyp_30.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs ((core_arithmetic_iff_lem_422 h_zmod_eq_hyp_30).1 u1)
    refine submodule_abs_mem_lem_6 fun i c => h_le_hyp_14828 i _ (matrix_linear_ne_zero_lem_148 ((hs i).1 c)) ((hs i).1 c).1 (core_arithmetic_mem_lem_724 h_matrix_hyp_46 (core_arithmetic_eq_lem_11810 E γ).d.toArtinGaloisNs636 nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := MatrixLinearNs2.matrix_linear_mem_lem_2114 (core_arithmetic_eq_lem_11810 E γ).d.two (MatrixLinearNs2.matrix_linear_le_lem_2096 mvpoly_poly_eq_lem_1986)
    simpa only [MatrixLinearNs1452.F, map_list_prod, List.map_map, Function.comp_def, abs_le_lem_708 E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 linear_recurrence_eq_lem_372, mul_assoc]
    exact mul_mem linear_recurrence_eq_lem_844 (core_arithmetic_le_lem_2802 (derivDef_60 γ.x γ.d (ν := ν) (mul_mem (core_arithmetic_le_lem_2802 linear_recurrence_eq_lem_486 fun i a => ((L _).1 a).1) s1) fun a b f =>
      linear_recurrence_eq_lem_500.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, linear_recurrence_eq_lem_320, polynomial_rings_le_lem_1078, hμ])) fun i a =>
        (L _).2 ⟨a.1, (core_arithmetic_iff_lem_902.1 a).2 ▸ dvd_zero _⟩)
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
