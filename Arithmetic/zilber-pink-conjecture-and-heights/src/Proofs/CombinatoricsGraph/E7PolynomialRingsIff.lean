import Proofs.ArtinGalois.E7ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 IsUltrametricDist
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : MatrixMatrixSumStruct n} {𝔥 : CoreArithmeticNs2466 n ℚ_[l]} {g g' ε : CoreArithmeticNs1920 n ℚ_[l]} {r : ℝ}
abbrev IsPolynomialRingsIffPred (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem matrixDef_726 (h : ‖g‖ ≤ r) (a : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have abelianHeightsDef_526 := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((norm_le_lem_1184 abelianHeightsDef_526).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) abelianHeightsDef_526)
theorem rho : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem norm_le_lem_1166 : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ abelianHeightsDef_526.le matrixDef_4.le
theorem det_eq_lem_342 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem norm_le_lem_658 (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : MatrixLinearNs16 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem norm_le_lem_742 (h : MatrixLinearNs16 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : MatrixLinearNs16 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, det_eq_lem_342 (by
  rw [← sub_mulVec, rho]; exact (matrixDef_726 d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem artin_galois_prop_of_mvpoly_poly_lem_414 (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : MatrixLinearNs16 𝔥 m g) (h' : MatrixLinearNs16 𝔥 m g') : MatrixLinearNs16 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have matrix_linear_eq_lem_12938 : ‖c - 0‖ ≤ 1 := det_eq_lem_342 (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (rho.trans_le norm_le_lem_1166)))
    (by rw [sub_zero]; exact (matrixDef_726 b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at matrix_linear_eq_lem_12938)
  refine ⟨d, d1, det_eq_lem_342 ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (matrixDef_726 b _).trans (by rwa [one_mul])
theorem norm_le_lem_294 (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (matrixLinearDef_216 a _).trans b
variable (L l) in
def MatrixLinearNs770 : Subgroup (IsPolynomialRingsIffPred n l) where
  carrier := {g | MatrixLinearNs2814 L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, norm_le_lem_294 a.2.1 b.2.1, norm_le_lem_294 b.2.2 a.2.2⟩
  one_mem' := ⟨(IsSubmoduleAbsExistsPred30 L).one_mem.2, polynomial_rings_le_lem_8, polynomial_rings_le_lem_8⟩
  inv_mem' {g} a := ⟨a.1.core_arithmetic_eq_lem_90 g.mul_inv, a.2.2, a.2.1⟩
theorem combinatorics_graph_eq_lem_3920 {u : IsPolynomialRingsIffPred n l} (k : u ∈ MatrixLinearNs770 l L) (h : MatrixLinearNs16 𝔥 m u.1) : MatrixLinearNs16 𝔥 m u⁻¹.1 := by
  obtain ⟨j, ideal_zmod_eventually_lem, d⟩ := tensorPower (G := (MatrixLinearNs770 l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (MatrixLinearNs770 l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (abelianHeightsDef_526 (l := l)) m)
  have p : ∀ i, MatrixLinearNs16 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact norm_le_lem_658 fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ artin_galois_prop_of_mvpoly_poly_lem_414 (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt ideal_zmod_eventually_lem
  refine norm_le_lem_742 (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (norm_sum_eq_lem_28 k.2.2 _).trans d.le
variable (L 𝔥 m) in
def CoreArithmeticNs170 : Subgroup (IsPolynomialRingsIffPred n l) where
  carrier := {g | g ∈ MatrixLinearNs770 l L ∧ MatrixLinearNs16 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, artin_galois_prop_of_mvpoly_poly_lem_414 a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, norm_le_lem_658 fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, combinatorics_graph_eq_lem_3920 a.1 a.2⟩
theorem combinatorics_graph_iff_of_norm_lem {a b : IsPolynomialRingsIffPred n l} (p : a ∈ MatrixLinearNs770 l L) (q : b ∈ MatrixLinearNs770 l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ CoreArithmeticNs170 m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, norm_le_lem_742 (CoreArithmeticNs170 m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (matrixLinearDef_216 p.2.2 _).trans d)⟩
theorem combinatorics_graph_iff_lem_472 {u : IsPolynomialRingsIffPred n l} : u ∈ MatrixLinearNs770 l L ↔ matrixDef_514 L u.1 := by
  rw [matrixDef_514, ← coe_units_inv, MatrixLinearNs2018.norm_iff_lem_2 one_pos.le, MatrixLinearNs2018.norm_iff_lem_2 one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem combinatorics_graph_exists_lem_194 (h : matrixDef_514 L g) : ∃ u ∈ MatrixLinearNs770 l L, u.1 = g := ⟨h.1.1.unit, combinatorics_graph_iff_lem_472.2 h, rfl⟩
variable (L l) in
def CombinatoricsGraphNs332 : Subgroup (IsPolynomialRingsIffPred n l) where
  carrier := {g | MatrixLinearNs2814 L g.1 ∧ g.1 ∈ mvpolyPolyDef_42 L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(IsSubmoduleAbsExistsPred30 L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.core_arithmetic_eq_lem_90 g.mul_inv, matrix_linear_mem_lem_1048 a.2 g.mul_inv⟩
def MatrixLinearNs1772 (c : ε ∈ coeff_eq_lem_6 L ℚ_[l]) (i : ε * ε = ε) : CombinatoricsGraphNs332 l L →* IsPolynomialRingsIffPred n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => tensor_liouville_eq_lem ε g.1.1, linear_recurrence_eq_lem_594⟩, fun a _ => linear_recurrence_eq_lem_72 i (polynomial_rings_iff_lem_98.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ coeff_eq_lem_6 L ℚ_[l]} {i : ε * ε = ε} {u : CombinatoricsGraphNs332 l L}
theorem norm_le_lem_652 (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : MatrixLinearNs1772 c i u ∈ MatrixLinearNs770 l L :=
  have e : ‖1 - ε‖ ≤ 1 := det_eq_lem_342 (b := 0) (by rw [sub_zero]; exact polynomial_rings_le_lem_8) (by rwa [zero_sub, norm_neg])
  ⟨linear_recurrence_eq_lem_142 c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem prime_iff_lem_36 (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : MatrixLinearNs16 𝔥 m (MatrixLinearNs1772 c i u).1 ↔ MatrixLinearNs16 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (MatrixLinearNs1772 c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, polynomial_rings_iff_lem_98.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (linear_recurrence_mem_lem_110 i (polynomial_rings_iff_lem_98.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem matrix_linear_eq_lem_7024 {N N' : ℕ} {α β : CoreArithmeticNs1920 n ℚ} (a : CoreArithmeticNs3878 N α) (b : CoreArithmeticNs3878 N' β) : CoreArithmeticNs3878 (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, polynomial_rings_le_lem_1128⟩ := a
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, B, B', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := b
  refine ⟨Nat.mul_pos a1 mvpoly_poly_eq_lem_1986, det_mul α β ▸ mul_ne_zero a2 polynomial_rings_eq_lem_4406, A * B, B' * A', (map_mul (IsAbsPropPred2 ℚ) _ _).trans ?_, (map_mul (IsAbsPropPred2 ℚ) _ _).trans ?_⟩
  · rw [show IsAbsPropPred2 ℚ A = _ from a3, show IsAbsPropPred2 ℚ B = _ from polynomial_rings_eq_lem_3516, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show IsAbsPropPred2 ℚ B' = _ from polynomial_rings_exists_lem_690, show IsAbsPropPred2 ℚ A' = _ from polynomial_rings_le_lem_1128, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem det_prime_card_exists_lem (γ : matrixLinearDef_768 n) : CoreArithmeticNs3878 1 (CoreArithmeticNs2568.submoduleZmodDef_2 γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (CoreArithmeticNs2568.submoduleZmodDef_2 γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem abelian_heights_eq_lem_8 {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : PolynomialRingsNs280} {𝔥 : CoreArithmeticNs2466 D.n ℚ_[l]} {γ : matrixLinearDef_768 D.n} {ε T : CoreArithmeticNs1920 D.n ℚ_[l]}
abbrev primeDef_142 (l : ℕ) [Fact l.Prime] : matrixLinearDef_768 n →* IsPolynomialRingsIffPred n l := (CoreArithmeticNs2568.convexMeasureDef_662 l).comp CoreArithmeticNs2568.submoduleZmodDef_2
theorem combinatorics_graph_eq_lem_6340 (γ : matrixLinearDef_768 n) : (primeDef_142 l γ).1 = matrixLinearDef_1552 l γ.1 := matrix_norm_le_lem_2 _
variable (m 𝔥) in
def polynomialRingsDef_1168 : Subgroup (matrixLinearDef_768 D.n) := D.core_arithmetic_eq_of_matrix_lem_476 3 ⊓ (CoreArithmeticNs170 m D.L 𝔥).comap (primeDef_142 l)
theorem combinatorics_graph_mem_lem_140 {M : ℕ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : primeDef_142 l γ ∈ MatrixLinearNs770 l D.L :=
  ⟨combinatorics_graph_eq_lem_6340 (l := l) γ ▸ matrix_linear_eq_lem_11240 (((card_abs_eq_lem_4 D M).1 γ).1 h).1, combinatorics_graph_eq_lem_6340 (l := l) γ ▸ nz _, by rw [← map_inv, combinatorics_graph_eq_lem_6340]; exact nz _⟩
theorem combinatorics_graph_le_lem_1702 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (c : MatrixLinearNs774 (l ^ m) γ.1 1) : γ ∈ polynomialRingsDef_1168 m 𝔥 := ⟨h, combinatorics_graph_mem_lem_140 h, norm_le_lem_742 (CoreArithmeticNs170 m D.L 𝔥).one_mem.2 (by
  rw [combinatorics_graph_eq_lem_6340, Units.val_one, ← matrix_eq_lem_1458]; exact (norm_le_lem_1184 (by positivity)).2 (norm_iff_lem_60.1 c))⟩
theorem combinatorics_graph_exists_lem_438 {j : ℕ} (h : m ≤ j) : ConvexMeasureCellNs8 D (polynomialRingsDef_1168 m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (artinGaloisDef j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => combinatorics_graph_le_lem_1702 (MatrixLinearNs1720.core_arithmetic_le_lem_6248 (Dvd.dvd.mul_right (by decide) _) u) (core_arithmetic_eq_lem_21510 ((pow_dvd_pow l h).mul_left 15) (((card_abs_eq_lem_4 D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem IsArtinGaloisLtPred2 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 D) : ∃ r > 0, ∀ (𝔥 : CoreArithmeticNs2466 D.n ℚ_[l]) (m : ℕ) (s : Finset (CoreArithmeticNs1920 D.n ℚ_[l])),
    (∀ g ∈ s, matrixDef_514 D.L g ∧ ArtinGaloisNs2082 r g 1 ∧ ∀ g' ∈ s, MatrixLinearNs16 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (polynomialRingsDef_1168 m 𝔥).relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) := by
  obtain ⟨r, submodule_mem_lem_106, H⟩ := MatrixLinearNs1604.val_lt_lem_294 D l (D.core_arithmetic_eq_of_matrix_lem_476 3) le_rfl (submodule_abs_exists_lem_76 IsMvpolyPolyCardExistsPred10 core_arithmetic_le_lem_4224 three_pos dvd_rfl)
  refine ⟨r, submodule_mem_lem_106, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (abelianHeightsDef_526 (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 core_arithmetic_eq_lem_20322 using fun g : s => combinatorics_graph_exists_lem_194 (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(artinGaloisDef m).ne'⟩
  haveI : ((polynomialRingsDef_1168 m 𝔥).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.core_arithmetic_eq_of_matrix_lem_476 3).subtype).ker) fun γ q =>
      combinatorics_graph_le_lem_1702 γ.2 (matrix_norm_iff_of_prime_lem.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * primeDef_142 l (f g) ∈ CoreArithmeticNs170 m D.L 𝔥 := fun g => combinatorics_graph_iff_of_norm_lem (u1 g) (combinatorics_graph_mem_lem_140 (f1 g)) (core_arithmetic_eq_lem_20322 g ▸ ((matrix_norm_iff_lem p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ (polynomialRingsDef_1168 m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show primeDef_142 l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * primeDef_142 l (f g) * ((primeDef_142 l (f g))⁻¹ * primeDef_142 l (f g')) * ((u g')⁻¹ * primeDef_142 l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← core_arithmetic_eq_lem_20322, ← core_arithmetic_eq_lem_20322, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem submodule_le_lem_132 {g : CoreArithmeticNs2568.MatrixLinearNs1452 D.n} (a : D.Hom D g.1) (b : g.1 ∈ mvpolyPolyDef_42 D.L ℚ) : g ∈ CoreArithmeticNs2568.Q D :=
  ⟨⟨⟨a.1, MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1 g.mul_inv⟩, fun X c => (matrix_linear_iff_lem_962.1 b X c).symm, fun X c => (matrix_linear_iff_lem_962.1 (matrix_linear_mem_lem_1048 b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem combinatorics_graph_mem_lem_168 (ul : IsPrimeCoprimeLePred4) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 ∈ mvpolyPolyDef_42 D.L ℚ :=
  matrix_linear_iff_lem_962.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (matrix_linear_mem_lem_1630 two_pos h))
theorem combinatorics_graph_mem_lem_40 {g : CoreArithmeticNs2568.MatrixLinearNs1452 D.n} (h : g ∈ CoreArithmeticNs2568.Q D) : CoreArithmeticNs2568.convexMeasureDef_662 l g ∈ CombinatoricsGraphNs332 l D.L :=
  have a : MatrixLinearNs2814 D.L g.1 := h.1.1.1
  have b : g.1 ∈ mvpolyPolyDef_42 D.L ℚ := matrix_linear_iff_lem_962.2 fun X c => (h.1.2.1 X c).symm
  show MatrixLinearNs2814 D.L (mvpolyPolyMvpolyDef_106 ℚ_[l] g.1) ∧ mvpolyPolyMvpolyDef_106 ℚ_[l] g.1 ∈ mvpolyPolyDef_42 D.L ℚ_[l] from ⟨matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) a, prime_iff_lem_28 b⟩
omit [Fact l.Prime] in
theorem matrix_linear_eq_lem_12632 {Γ Ξ h_step_hyp_16826 d} (h : IsSumExistsPred4 D Γ h_step_hyp_16826 d) (e : Ξ ⊆ h_step_hyp_16826) : IsSumExistsPred4 D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def polyDef_4 (c : ε ∈ coeff_eq_lem_6 D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (CoreArithmeticNs2568.MatrixLinearNs1452 D.n) := {δ | δ ∈ CoreArithmeticNs2568.Q D ∧ δ ≠ 1 ∧ CoreArithmeticNs3878 N δ.1 ∧
  ∃ κ : CombinatoricsGraphNs332 l D.L, (CoreArithmeticNs2568.convexMeasureDef_662 l δ * κ.1).1 = κ.1.1 * T ∧ MatrixLinearNs1772 c i κ ∈ CoreArithmeticNs170 m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem card_exists_of_norm_lem_2 (matrixLinearDef_184 : CoreArithmeticNs2568.IsCardAbsExistsPred6) (ul : IsPrimeCoprimeLePred4) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.CoreArithmeticNs40 D 3 w z Δ) (N : ℕ) (c : ε ∈ coeff_eq_lem_6 D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (CoreArithmeticNs1920 D.n ℚ_[l])) Ξ,
    (∀ g, matrixDef_514 D.L g → g * T = T * g → ∃ g' ∈ s, matrixDef_514 D.L g' ∧ MatrixLinearNs16 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ polyDef_4 m 𝔥 T c i N, coreArithmeticDef_224 δ.1 y = y) → IsSumExistsPred4 D (polynomialRingsDef_1168 m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, matrixLinearDef_184⟩ := matrixLinearDef_184 D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs h_step_hyp_60028 => ?_⟩
  have lq : ∀ g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map CoreArithmeticNs2568.submoduleZmodDef_2, g ∈ CoreArithmeticNs2568.Q D ∧ CoreArithmeticNs3878 1 g.1 ∧ CoreArithmeticNs2568.convexMeasureDef_662 l g ∈ MatrixLinearNs770 l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨submodule_le_lem_132 (matrix_linear_mem_lem_1630 two_pos u).1 (combinatorics_graph_mem_lem_168 ul u), det_prime_card_exists_lem γ, combinatorics_graph_mem_lem_140 u⟩
  have mvpolyPolyDef_862 : ∀ u : CombinatoricsGraphNs332 l D.L, u.1 ∈ MatrixLinearNs770 l D.L → MatrixLinearNs1772 c i u ∈ MatrixLinearNs770 l D.L := fun u k => norm_le_lem_652 b (norm_le_lem_294 b k.2.1) (norm_le_lem_294 b k.2.2)
  refine matrix_linear_eq_lem_12632 (matrixLinearDef_184 D w r z Δ N _ s.card (polynomialRingsDef_1168 m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map CoreArithmeticNs2568.submoduleZmodDef_2 ∧ g⁻¹ * δ.1 * g ∈ polyDef_4 m 𝔥 T c i N}) le_rfl em (combinatorics_graph_exists_lem_438 le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := h_step_hyp_60028 y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ CoreArithmeticNs2568.Q D ∧ CoreArithmeticNs3878 N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using matrix_linear_eq_lem_7024 (matrix_linear_eq_lem_7024 (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map CoreArithmeticNs2568.submoduleZmodDef_2 → g⁻¹ * δ.1 * g ∈ polyDef_4 m 𝔥 T c i N → ∃ κ g' : CombinatoricsGraphNs332 l D.L, g'.1 = CoreArithmeticNs2568.convexMeasureDef_662 l g ∧
        MatrixLinearNs1772 c i κ ∈ CoreArithmeticNs170 m D.L 𝔥 ∧ (CoreArithmeticNs2568.convexMeasureDef_662 l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, combinatorics_graph_mem_lem_40 (lq g u).1⟩, rfl, a', show _ * (CoreArithmeticNs2568.convexMeasureDef_662 l g * κ.1).1 = (CoreArithmeticNs2568.convexMeasureDef_662 l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map CoreArithmeticNs2568.submoduleZmodDef_2 ∧ g⁻¹ * δ.1 * g ∈ polyDef_4 m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨inf_place_fld_8, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : MatrixLinearNs1772 c i (g₁ * inf_place_fld_8) ∈ MatrixLinearNs770 l D.L := map_mul (MatrixLinearNs1772 c i) _ _ ▸ mul_mem (mvpolyPolyDef_862 _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * inf_place_fld_8 = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := abelian_heights_eq_lem_8 (s := s) (S := {g | g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map CoreArithmeticNs2568.submoduleZmodDef_2 ∧ g⁻¹ * δ.1 * g ∈ polyDef_4 m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : CombinatoricsGraphNs332 l D.L) (u : IsPolynomialRingsIffPred D.n l), g'.1 = CoreArithmeticNs2568.convexMeasureDef_662 l g ∧ u.1 = t ∧ u⁻¹ * ((MatrixLinearNs1772 c i v)⁻¹ * MatrixLinearNs1772 c i g') ∈ CoreArithmeticNs170 m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : MatrixLinearNs1772 c i (v⁻¹ * (g' * κ)) ∈ MatrixLinearNs770 l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (mvpolyPolyDef_862 _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, matrix_linear_le_lem_2088⟩ := hs _ (combinatorics_graph_iff_lem_472.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := combinatorics_graph_exists_lem_194 t2
        have := mul_mem (show u'⁻¹ * _ ∈ CoreArithmeticNs170 m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at matrix_linear_le_lem_2088⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, matrix_linear_eq_lem_9940, p'⟩ := s2 g u.2
    obtain ⟨γ, w, matrix_linear_eq_lem_662⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext matrix_linear_eq_lem_9940, show (u'⁻¹ * ((MatrixLinearNs1772 c i v)⁻¹ * MatrixLinearNs1772 c i g''))⁻¹ * (u'⁻¹ * ((MatrixLinearNs1772 c i v)⁻¹ * MatrixLinearNs1772 c i g')) = (MatrixLinearNs1772 c i g'')⁻¹ * MatrixLinearNs1772 c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, combinatorics_graph_mem_lem_140 w, ?_⟩, matrix_linear_eq_lem_662⟩
    rw [MonoidHom.comp_apply, matrix_linear_eq_lem_662, map_mul, map_inv, ← e1, ← e2]
    have r := (prime_iff_lem_36 h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end PureShimura.E7
