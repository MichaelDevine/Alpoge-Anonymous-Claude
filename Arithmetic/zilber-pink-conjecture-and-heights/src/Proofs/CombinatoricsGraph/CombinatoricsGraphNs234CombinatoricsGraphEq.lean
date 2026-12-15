import Proofs.MatrixLinear.CombinatoricsGraphNs234MvpolyPolyCoeff

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.CombinatoricsGraphNs234
open MvPolynomial hiding funext
open MatrixLinearNs2372.F MatrixLinearNs1042 CombinatoricsGraphNs618
open MatrixLinearNs68 (core_arithmetic_prop_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_448 ev matrix_linear_le_lem_1134)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : CombinatoricsGraphNs618 G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem combinatorics_graph_eq_lem_5368 {τ : Type} {s s' : A → τ → ℂ} (h : IsMvpolyPolyEqZeroPred10 W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : IsMvpolyPolyEqZeroPred10 W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (PolynomialRingsNs1828.matrix_linear_eq_of_mvpoly_poly_lem_4 p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def PolynomialRingsNs2058 (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, IsMvpolyPolyEqZeroPred10 W fun y => z y ∘ I
theorem PolynomialRingsNs2058.mono (h : PolynomialRingsNs2058 z W n) (l : W ⊆ W') : PolynomialRingsNs2058 z W' n := h.imp fun _ p => combinatorics_graph_eq_lem_5368 p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem matrix_linear_eq_lem_120 (l : g ∈ T.CoreArithmeticNs1946 r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ IsNormAbsLtPred (T.Γ a) Y) : ∀ x ∈ IsNormAbsLtPred (T.Γ b) B, g • x ∈ IsNormAbsLtPred (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using matrix_linear_mem_lem_608 (T.val_lt_lem_128 r a b e g l γ p) (h x m)
theorem combinatorics_graph_mem_lem_130 (s : T.ConvexMeasureGenNs a W) (l : B ⊆ W) (IsMvpolyPolyCardExistsPred10 : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.CoreArithmeticNs1946 r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ IsNormAbsLtPred (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ IsNormAbsLtPred (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ matrix_linear_subset_lem_36 s (matrix_linear_eq_lem_120 (IsMvpolyPolyCardExistsPred10 α p) le_rfl (fun x q => matrix_linear_mem_lem_2522 (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (IsMvpolyPolyCardExistsPred10 _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem IsAbsPropPred {H : Subgroup G} (polynomial_rings_lt_lem_158 : 0 < w) (matrixLinearDef_184 : a ≤ b) (bN : b ≤ N) (s : T.LinearRecurrenceNs128 N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ IsNormAbsLtPred (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, finrank_card_le_of_norm_lem (T.F a (K + w * C)) B m →
      finrank_card_le_of_norm_lem (T.F b K) (IsNormAbsLtPred (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, matrix_linear_le_lem_238⟩ := abelian_heights_eq_lem_8 (T.sum_le_lem_556 (T.prop_fld_2402 a) b)
  have IsCoreArithmeticLtPred24 := (matrix_linear_exists_lem_608 bN s.1).1
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.subsetEqualIndicator (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ IsNormAbsLtPred (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact abs_mem_lem_424 (T.prop_fld_2402 a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN IsCoreArithmeticLtPred24)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := matrixDef_2 (T.subsetEqualIndicator (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ IsNormAbsLtPred (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact abs_mem_lem_424 (T.prop_fld_2402 a _ (inv_mem (r1 _))) le_rfl IsCoreArithmeticLtPred24)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (mvpoly_poly_iff_lem_122 s.1 core_arithmetic_le_lem_1694), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (matrix_linear_eq_lem_8488 (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (matrix_linear_le_lem_238 _ _ u)) (mvpoly_poly_iff_lem_122 s.1 core_arithmetic_le_lem_1694)) w polynomial_rings_lt_lem_158
  refine ⟨C, fun K m u => polynomial_rings_prop_lem_1776 (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (card_le_lem_604
    (T.sum_le_lem_556 (H := T.Γ a ⊓ H) (fun g p => T.prop_fld_2402 a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (matrix_linear_le_lem_238 _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := PolynomialRingsNs1828.sum_ne_zero_of_card_lem_2 u _ (fun i t => trace r1 r2 matrix_linear_le_lem_238 ((T.finrankDef_12 b).matrixLinearDef_1292.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have linear_recurrence_eq_lem_96 := polynomial_rings_mem_lem_2 (T.finrankDef_12 b).matrixLinearDef_1292 hf c
  have := matrix_det_sum_eq_lem (T.finrankDef_12 N).matrixLinearDef_1292 (matrix_linear_exists_lem_1158 (T.finrankDef_12 N) s) (fun i j : {q // σ q ∈ H} => submodule_mem_lem_52 (T.prop_fld_2402 a _ (r1 j)) bN (x i).1)
    (fun j => submodule_mem_lem_52 (T.prop_fld_2402 a _ (r1 j)) bN linear_recurrence_eq_lem_96) core_arithmetic_le_lem_1694 (fun i j => (artin_galois_eq_zero_lem_526 (mvpoly_poly_iff_lem_122 s.1 core_arithmetic_le_lem_1694)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [idealIdealDef, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, matrix_linear_mem_lem_2522 (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [idealIdealDef, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (linear_recurrence_eq_lem_96.2 _ t _ (T.mem (σ q) y (mvpoly_poly_iff_lem_122 s.1 m))).trans (mul_eq_zero_of_right _
    ((artin_galois_eq_zero_lem_526 (mvpoly_poly_iff_lem_122 s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure CombinatoricsGraphStruct44 (T : CombinatoricsGraphNs618 G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  polynomial_rings_lt_lem_158 : 0 < w
  polynomial_rings_iff_lem_218 : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), IsMvpolyPolyCoeffExistsPred16 T.Ω k f z
  polynomial_rings_eq_of_mvpoly_poly_lem_620 : MatrixLinearStruct106
  linear_recurrence_eq_lem_486 : CoreArithmeticNs124
  linear_recurrence_eq_lem_500 : CoreArithmeticNs234
variable (Z : CombinatoricsGraphStruct44 T z w)
include Z
theorem combinatorics_graph_iff_lem_438 (s : T.LinearRecurrenceNs128 a W) : n ≤ T.matrixLinearDef_510 a W ↔ PolynomialRingsNs2058 z W (n + 1) := by
  have M := T.finrankDef_12 a
  refine (matrix_linear_eq_lem_6798 Z.linear_recurrence_eq_lem_486 Z.linear_recurrence_eq_lem_500 T.tensorKronecker M.finrankDef_12.1 s n).trans ⟨fun ⟨I, p⟩ => Z.polynomial_rings_eq_of_mvpoly_poly_lem_620 _ _ _ _ _ _ _ _ _ M.matrixLinearDef_1292 (matrix_linear_exists_lem_1158 M s) M.finrankDef_12.2.1 Z.polynomial_rings_lt_lem_158 (fun _ => M.finrankDef_12.2.2 _)
    (fun i => matrix_linear_iff_lem_222 a.zero_le (Z.polynomial_rings_iff_lem_218 i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (mvpoly_poly_iff_lem_122 s.1 m)⟩,
    fun ⟨I, p⟩ => Z.polynomial_rings_eq_of_mvpoly_poly_lem_620 _ _ _ _ _ _ _ _ _ M.matrixLinearDef_1292 (matrix_linear_exists_lem_1158 M s) Z.polynomial_rings_lt_lem_158 M.finrankDef_12.2.1 (fun _ => matrix_linear_iff_lem_222 a.zero_le (Z.polynomial_rings_iff_lem_218 _)) M.finrankDef_12.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (mvpoly_poly_iff_lem_122 s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem combinatorics_graph_le_lem_438 (l : B ⊆ T.Ω) (h : PolynomialRingsNs2058 z (IsNormAbsLtPred (T.Γ a) B) n) : PolynomialRingsNs2058 z B n := h.imp fun I p => combinatorics_graph_eq_lem_5368 p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.polynomial_rings_iff_lem_218 _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem combinatorics_graph_eq_lem_1170 (s : T.LinearRecurrenceNs128 N B) (l : g ∈ T.CoreArithmeticNs1946 r) (e : 2 * r ≤ N) (h : PolynomialRingsNs2058 z B n) : PolynomialRingsNs2058 (fun y i => T.idealIdealDef g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.polynomial_rings_eq_of_mvpoly_poly_lem_620 _ _ _ _ _ _ _ _ _ (T.finrankDef_12 N).matrixLinearDef_1292 (matrix_linear_exists_lem_1158 (T.finrankDef_12 N) s) Z.polynomial_rings_lt_lem_158 Z.polynomial_rings_lt_lem_158 (fun _ => matrix_linear_iff_lem_222 N.zero_le (Z.polynomial_rings_iff_lem_218 _))
    (fun i => submodule_mem_lem_52 l (by omega) (Z.polynomial_rings_iff_lem_218 i)) p fun f q => (Z.int _ _ _ (submodule_mem_lem_52 (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := mvpoly_poly_iff_lem_122 s.1 m
  have ideal_zmod_eventually_lem := pow_ne_zero w (T.IsAbsPropPred42 g g y o).1
  have mvpolyPolyDef_950 : T.J 1 y = 1 := by simpa [(T.IsAbsPropPred42 1 1 y o).1] using (T.IsAbsPropPred42 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [matrix_linear_mem_lem_518 o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.idealIdealDef g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ ideal_zmod_eventually_lem).symm, show T.idealIdealDef 1 (w * w) f y = f y by simp [idealIdealDef, mvpolyPolyDef_950]] at v
  exact (mul_eq_zero.1 ((PolynomialRingsNs1828.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ ideal_zmod_eventually_lem)
theorem sum_le_lem_4 {H : Subgroup G} {β : G} {r' : ℕ} (s : T.LinearRecurrenceNs128 N B) (l : ∀ h ∈ H, h ∈ T.CoreArithmeticNs1946 r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.CoreArithmeticNs1946 r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : PolynomialRingsNs2058 z B (e + 1)) :
    ∃ C, ∀ k, IsSumExistsPred28 (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := abelian_heights_eq_lem_8 (T.sum_le_lem_556 (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := combinatorics_graph_eq_lem_1170 Z s l' (by omega) rk
  obtain ⟨y, core_arithmetic_le_lem_1694⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := matrixDef_2 (T.tensorKronecker _ _ _ _ _ (T.finrankDef_12 b).finrankDef_12.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (mvpoly_poly_iff_lem_122 s.1 core_arithmetic_le_lem_1694), id⟩)
    (matrix_linear_eq_lem_8488 (fun q => (l _ (r1 q)).2.1) (T.val_lt_lem_128 r' 0 b (by omega) β l') matrix_linear_le_lem_238 (mvpoly_poly_iff_lem_122 s.1 core_arithmetic_le_lem_1694)) w Z.polynomial_rings_lt_lem_158
  have matrix_linear_le_lem_2338 := fun i => submodule_mem_lem_52 (b := b) l' (by omega) (Z.polynomial_rings_iff_lem_218 (I i))
  refine ⟨C, fun k => matrix_linear_prop_of_mvpoly_poly_lem_448 (T.finrankDef_12 b).matrixLinearDef_1292 matrix_linear_le_lem_2338 (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (matrix_det_sum_eq_lem (T.finrankDef_12 N).matrixLinearDef_1292 (matrix_linear_exists_lem_1158 (T.finrankDef_12 N) s) (fun j i => submodule_mem_lem_52 (l _ (r1 j)).1 e2 (x i).1) (fun i => matrix_linear_iff_lem_222 (by omega) (MatrixLinearNs68.convex_measure_mem_lem_12 (T.finrankDef_12 b).matrixLinearDef_1292 matrix_linear_le_lem_2338 (h i)))
      core_arithmetic_le_lem_1694 (fun j i => ((artin_galois_eq_zero_lem_526 (mvpoly_poly_iff_lem_122 s.1 core_arithmetic_le_lem_1694)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := mvpoly_poly_iff_lem_122 s.1 m
  have ideal_zmod_eventually_lem := (T.IsAbsPropPred42 β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [ideal_zmod_eventually_lem])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.idealIdealDef β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.idealIdealDef β w (z · (I i)) y from
    funext fun i => matrix_linear_eq_lem_7006 (Z.polynomial_rings_iff_lem_218 _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (PolynomialRingsNs1828.matrix_linear_eq_of_mvpoly_poly_lem_4 (h i) _ _)).symm
  rw [idealIdealDef, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ ideal_zmod_eventually_lem), mul_comm]; rfl
def AbelianHeightsNs314 (T : CombinatoricsGraphNs618 G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.LinearRecurrenceNs128 N B → B ⊆ W → W ⊆ IsNormAbsLtPred (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.CoreArithmeticNs1946 r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.CoreArithmeticNs1946 r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.CoreArithmeticNs1946 c) {S : Finset G}
  (hS : ∀ g ∈ T.CoreArithmeticNs1946 c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem IsArtinGaloisLtPred2 (s : T.LinearRecurrenceNs128 a W) (s0 : T.LinearRecurrenceNs128 N B) (coreArithmeticDef_1432 : a ≤ N) (l : B ⊆ W) (l' : W ⊆ IsNormAbsLtPred (T.Γ a) B) (IsMvpolyPolyCardExistsPred10 : AbelianHeightsNs314 T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : PolynomialRingsNs2058 z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, IsSumExistsPred28 (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.prop_fld_2402 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => matrix_linear_prop_of_mvpoly_poly_lem_448 (T.finrankDef_12 a).matrixLinearDef_1292 (fun i => matrix_linear_iff_lem_222 a.zero_le (Z.polynomial_rings_iff_lem_218 (I i))) (g := fun _ _ => 1) (fun _ => (T.finrankDef_12 a).matrixLinearDef_1292.IsAbelianHeightsLePred24 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, IsMvpolyPolyCardExistsPred10⟩ := IsMvpolyPolyCardExistsPred10
  obtain ⟨B₁, s1, p1, witt_subspace_eq_lem_336⟩ := tow (b := N + 4 * r) s0 (by omega) (combinatorics_graph_le_lem_2430 (by omega) s0.1) matrix_linear_mem_lem_2522
  have abelianHeightsDef_260 : W ⊆ IsNormAbsLtPred (T.Γ a) B₁ := l'.trans (matrix_linear_subset_lem_54 le_rfl (witt_subspace_eq_lem_336.trans (matrix_linear_subset_lem_54 (T.anti coreArithmeticDef_1432) matrix_linear_mem_lem_2522)))
  have MatrixLinearNs2444 := fun α => IsMvpolyPolyCardExistsPred10 α _ _ (by omega) s1 (p1.trans l) abelianHeightsDef_260
  obtain ⟨H, h1, h2⟩ := combinatorics_graph_mem_lem_130 s.1 (p1.trans l) MatrixLinearNs2444
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => MatrixLinearNs2444 h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, core_arithmetic_exists_lem_182⟩ := tow (b := J + 2 * r) s1 (by omega) (combinatorics_graph_le_lem_2430 (by omega) s1.1) matrix_linear_mem_lem_2522
  have complexAnalyticDef_38 : W ⊆ IsNormAbsLtPred (T.Γ a) B₂ := abelianHeightsDef_260.trans (matrix_linear_subset_lem_54 le_rfl (core_arithmetic_exists_lem_182.trans (matrix_linear_subset_lem_54 (T.anti (by omega)) matrix_linear_mem_lem_2522)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.CoreArithmeticNs1946 r₀, (∀ x ∈ B₂, δ • x ∈ IsNormAbsLtPred (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    matrix_linear_eq_lem_120 p (by omega) (fun x m => matrix_linear_subset_lem_54 (T.anti (by omega)) (p2.trans matrix_linear_mem_lem_2522) (q x m)) x (core_arithmetic_exists_lem_182 m)
  have h_le_hyp_5452 : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.prop_fld_2402 _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have CoreArithmeticNs896 : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) h_le_hyp_5452
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ IsNormAbsLtPred (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (matrix_linear_exists_lem_608 (a := a) (by omega) (matrix_linear_exists_lem_608 (by omega) s2.1).1).2 _ r α _ s2 (MatrixLinearNs2444 α p) le_rfl fun x m =>
      matrix_linear_subset_lem_54 le_rfl (matrix_linear_mem_lem_2522.trans matrix_linear_mem_lem_2522) (complexAnalyticDef_38 (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.prop_fld_2402 _ _ u) _ (MatrixLinearNs2444 α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := sum_le_lem_4 Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := IsNormAbsLtPred (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨MatrixLinearNs2444 h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using matrix_linear_mem_lem_608 (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (matrix_linear_subset_lem_54 CoreArithmeticNs896 matrix_linear_mem_lem_2522 (t x q))⟩)
    l' (by omega) le_rfl (combinatorics_graph_le_lem_438 Z (mvpoly_poly_iff_lem_122 s2.1) (rk.mono complexAnalyticDef_38))
  obtain ⟨C₂, up⟩ := IsAbsPropPred (a := a) Z.polynomial_rings_lt_lem_158 (by omega) (by omega) s2 h_le_hyp_5452 fun δ p => toH 0 r.zero_le δ (T.prop_fld_2402 _ _ p)
  have i0 := T.sum_le_lem_556 (fun h m => MatrixLinearNs2444 h (h2 h m)) J
  have core_arithmetic_le_lem_4728 := Subgroup.relIndex_mul_relIndex _ _ H CoreArithmeticNs896 inf_le_right
  have core_arithmetic_le_lem_2850 := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.val_lt_lem_128 r' 0 J (by omega) β l') h_le_hyp_5452) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have core_arithmetic_le_lem_3670 := card_le_lem_604 (right_ne_zero_of_mul (core_arithmetic_le_lem_4728 ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have core_arithmetic_le_lem_3792 := (core_arithmetic_le_lem_1162 (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at core_arithmetic_le_lem_2850
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← val_iff_lem, ← add_assoc, mul_add, mul_add] at n
  have core_arithmetic_le_lem_5312 := matrix_linear_le_lem_1134 (lo k) (up _ m (polynomial_rings_prop_lem_1776 n le_rfl (p2.trans (p1.trans l))))
  have core_arithmetic_le_lem_5848 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (core_arithmetic_le_lem_4728 ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self core_arithmetic_le_lem_5848) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans core_arithmetic_le_lem_3670)).trans_eq (core_arithmetic_le_lem_4728.trans core_arithmetic_le_lem_2850.symm)).trans (Nat.mul_le_mul_left _ core_arithmetic_le_lem_3792))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ core_arithmetic_le_lem_5312)
theorem polynomial_rings_prop_lem_952 {Y : Set A} {δ n : ℕ} {x : A} (c : T.ConvexMeasureGenNs a Y) (s' : T.LinearRecurrenceNs128 N B) (m' : x ∈ B) (coreArithmeticDef_1432 : a + 2 * r ≤ N) (rk : PolynomialRingsNs2058 z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.matrixLinearDef_510 a i = e ∧ Maximal (fun W => T.LinearRecurrenceNs128 a W ∧ W ⊆ Y) i) ∧
      ∀ k, IsSumExistsPred28 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (IsMvpolyPolyCardExistsPred10 : ∀ (α : G) W, T.LinearRecurrenceNs128 a W → α • x ∈ W → W ⊆ Y → AbelianHeightsNs314 T a W ∧ ¬ PolynomialRingsNs2058 z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.CoreArithmeticNs1946 r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 coreArithmeticDef_1432 s' (hα j).2
  have matrix_linear_eq_lem_12938 := fun j => IsMvpolyPolyCardExistsPred10 _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have combinatoricsGraphDef_634 : ∀ j, C j ⊆ IsNormAbsLtPred (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.matrixLinearDef_510 a (C j) = e := fun j => by
    have o := abs_mem_lem_74 s' (hα j).1 coreArithmeticDef_1432
    obtain ⟨I, p⟩ := combinatorics_graph_eq_lem_1170 Z s' (hα j).1 (by omega) rk
    have u := (combinatorics_graph_iff_lem_438 Z o).2 ⟨I, combinatorics_graph_eq_lem_5368 p fun x q => ⟨α j • x, matrix_linear_mem_lem_2522 (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.matrixLinearDef_510 a (C j) ≤ e := not_lt.1 fun q => (matrix_linear_eq_lem_12938 j).2 ((combinatorics_graph_iff_lem_438 Z (c1 j).1.1).1 q)
    have l : IsNormAbsLtPred (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (matrix_linear_subset_lem_54 le_rfl fun x q => matrix_linear_mem_lem_2522 (by simpa using c2 j _ q)) (matrix_linear_subset_lem_36 (c1 j).1.1.1)
    have : IsNormAbsLtPred (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.tensorKronecker _ _ _ _ _ (T.finrankDef_12 _).finrankDef_12.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, IsSumExistsPred28 (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, matrix_linear_le_lem_2088⟩ := tow (c1 j).1.1 (by omega) (abs_mem_lem_424 (T.inv _ _ (hα j).1) le_rfl s'.1) (combinatoricsGraphDef_634 j).1
    exact IsArtinGaloisLtPred2 Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) matrix_linear_le_lem_2088 (matrix_linear_eq_lem_12938 j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((combinatorics_graph_iff_lem_438 Z (c1 j).1.1).1 (combinatoricsGraphDef_634 j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (linear_recurrence_eq_lem_486 R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, linear_recurrence_eq_lem_500 _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(combinatoricsGraphDef_634 j).2, c1 j⟩
theorem combinatorics_graph_prop_of_mono_sum_lem (combinatoricsGraphDef_40 : NcardStruct4) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.LinearRecurrenceNs128 a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, IsSumExistsPred28 (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → PolynomialRingsNs64 (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.LinearRecurrenceNs128 a T.Ω ∧ T.matrixLinearDef_510 a T.Ω = d ∧ PolynomialRingsNs64 (T.F a) T.Ω d (Δ a)) (mvpolyPolyDef_182 : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.CoreArithmeticNs1946 (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (linear_recurrence_eq_lem_96 : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (matrix_det_eq_lem_252 : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (IsMvpolyPolyCardExistsPred10 : ∀ (α : G) a W, T.LinearRecurrenceNs128 a W → α • y ∈ W → W ≠ T.Ω → AbelianHeightsNs314 T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨PolynomialRingsNs988, IsConvexMeasureExistsPred82⟩ : ∃ PolynomialRingsNs988 : ℕ → Set A, ∀ i, PolynomialRingsNs988 i = {x ∈ T.Ω | ∀ g ∈ (T.idealIdealDef · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have matrixMatrixDef_208 : ∀ i x, x ∈ PolynomialRingsNs988 i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [IsConvexMeasureExistsPred82]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => artin_galois_eq_zero_lem_526 m)
  have tm : ∀ i, (T.idealIdealDef · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact submodule_mem_lem_52 (ln i α p) (by omega) hf
  have zc : ∀ i, T.ConvexMeasureGenNs (2 * ℓ i) (PolynomialRingsNs988 i) := fun i => linear_recurrence_iff_lem_94.2 ⟨fun x m => ((matrixMatrixDef_208 i x).1 m).1, fun x m n => by_contra fun c =>
    n ((IsConvexMeasureExistsPred82 i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((IsConvexMeasureExistsPred82 i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.LinearRecurrenceNs128 N W ∧ α • y ∈ W ∧ W ⊆ PolynomialRingsNs988 i ∧ PolynomialRingsNs2058 z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have core_arithmetic_exists_lem_920 : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((combinatorics_graph_iff_lem_438 Z (top 0).1).2 (rk.mono (mvpoly_poly_iff_lem_122 s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.tensorKronecker _ _ _ _ _ (T.finrankDef_12 _).finrankDef_12.1).1).2.1 _ (zc _)).2.subset ((matrixMatrixDef_208 _ y).2 ⟨hy, matrix_det_eq_lem_252⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (combinatorics_graph_iff_lem_438 Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (core_arithmetic_exists_lem_920 _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, sqrtNormIntegralDef⟩ := matrix_linear_exists_lem_1300 (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := top (2 * ℓ i)
  have mvpoly_poly_eq_lem_1986 := combinatoricsGraphDef_40 _ _ _ _ _ _ _ (T.finrankDef_12 (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at matrix_linear_le_lem_2088) (tm i) v0 Z.polynomial_rings_lt_lem_158
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, matrix_linear_iff_lem_222 (Nat.zero_le _) (Z.polynomial_rings_iff_lem_218 j), u⟩
  rw [← IsConvexMeasureExistsPred82, show dim _ _ T.Ω = d from t2] at mvpoly_poly_eq_lem_1986
  refine ⟨i, id, fun n α hα => polynomial_rings_prop_lem_952 Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (combinatorics_graph_le_lem_438 Z (mvpoly_poly_iff_lem_122 s'.1) (rk.mono sqrtNormIntegralDef))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) mvpoly_poly_eq_lem_1986).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (core_arithmetic_exists_lem_920 _ _ p1)) (Nat.pow_le_pow_right (by omega) (core_arithmetic_exists_lem_920 _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (matrixMatrixDef_208 i _).2 ⟨T.mem _ _ (mvpoly_poly_iff_lem_122 s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨IsMvpolyPolyCardExistsPred10 _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := linear_recurrence_eq_lem_96
    exact core_arithmetic_le_lem_5742 (by simpa using ((matrixMatrixDef_208 i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((matrixMatrixDef_208 _ x).1 (l (l1 q))).2 _ (mul_mem (mvpolyPolyDef_182 i.le_succ u) (hα j))
end PureShimura.PolynomialRingsNs606.CombinatoricsGraphNs234
