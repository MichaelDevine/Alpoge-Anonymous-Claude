import Proofs.MatrixLinear.CombinatoricsGraphNs12DerivExistsPred14
import Proofs.CoreArithmetic.CoreArithmeticNs3380MatrixEq2668

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix MatrixLinearNs2200 MatrixLinearNs1520
open L (MatrixLinearNs2814 matrix_eq_lem_1910 matrix_linear_eq_lem_11984)

theorem IsArtinGaloisLtPred2 {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K} {a h x y : IsPolynomialRingsEqPred490 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : CoreArithmeticNs1920 n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (IsPolynomialRingsEqPred490 n K)}
theorem matrix_linear_mem_lem_2660 (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  abelian_heights_eq_lem_6 ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [matrix_eq_lem_1910]
    exact neg_mem (abelian_heights_eq_lem_6 ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => submodule_le_lem_150 (by omega) (MatrixLinearNs1282.matrix_linear_ne_zero_lem_444 q p)) p)) q
theorem core_arithmetic_iff_lem_206 (g : GL (Fin n) K) (y : IsPolynomialRingsEqPred490 n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem IsIdealIffPred14 (g : GL (Fin n) K) (y : IsPolynomialRingsEqPred490 n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := core_arithmetic_iff_lem_206 g⁻¹ y
theorem core_arithmetic_le_lem_90 (g u : GL (Fin n) K) (y : IsPolynomialRingsEqPred490 n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem matrix_linear_iff_lem_1266 (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [core_arithmetic_iff_lem_206] using MatrixLinearNs1282.matrix_linear_mem_of_matrix_lem_32 ((MatrixLinearNs1282.submodule_iff_lem_66.1 (inv_mem m)).1 _) p, MatrixLinearNs1282.matrix_linear_mem_of_matrix_lem_32 ((MatrixLinearNs1282.submodule_iff_lem_66.1 m).1 h)⟩
theorem matrix_linear_iff_lem_1032 (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [core_arithmetic_iff_lem_206] using matrix_linear_le_lem_996 ((MatrixLinearNs1282.submodule_iff_lem_66.1 (inv_mem m)).1 _) p, matrix_linear_le_lem_996 ((MatrixLinearNs1282.submodule_iff_lem_66.1 m).1 h)⟩
theorem matrix_linear_mem_lem_640 (m : g ∈ G L K) (z : MatrixLinearNs2588 L c h) : MatrixLinearNs2588 L c (g.1 *ᵥ h) := top_unique fun y _ => IsIdealIffPred14 g y ▸
  MatrixLinearNs1282.matrix_linear_eq_of_abs_lem_14 z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((matrix_linear_iff_lem_1266 m).2 p)) _
theorem matrix_linear_le_lem_2282 (z : MatrixLinearNs2588 L c h) : MatrixLinearNs2588 L c (-h) := top_unique fun y _ => MatrixLinearNs1282.matrix_linear_eq_of_abs_lem_14 z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (coeff_iff_lem_68.2 (by rw [matrix_linear_eq_lem_11984, neg_mulVec, coeff_iff_lem_68.1 p, Int.cast_neg, neg_smul]))) y
theorem matrix_linear_eq_lem_2992 (p : 0 ≤ r) (m : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r) {s : ℝ} (q : 0 ≤ s) (w : ConvexMeasureSitesNs v s x) : ConvexMeasureSitesNs v s (g.1 *ᵥ x) ∧ ConvexMeasureSitesNs v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, log_sum_prod_exists_lem⟩ := (CoreArithmeticNs3380.core_arithmetic_iff_lem_560 p).1 m
  refine ⟨one_mul s ▸ m1.1.suppCoeffDef w one_pos.le q, ?_⟩
  have := (CoreArithmeticNs3380.matrix_eq_lem_1926 log_sum_prod_exists_lem).suppCoeffDef w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def CoreArithmeticNs2534 (L : MatrixMatrixSumStruct n) (V : Submodule K (IsPolynomialRingsEqPred490 n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem mvpoly_poly_eq_lem_1986 (ok : ConvexMeasureSitesNs2 L v c b) : 1 ≤ b ∧ (matrix_linear_mem_lem_2370 L K).det ≠ 0 ∧ ∀ k, ConvexMeasureSitesNs2 L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (matrix_linear_mem_lem_2370 L K).det)
  have : v.ν ((2 * c).factorial * (matrix_linear_mem_lem_2370 L K).det) ≤ 1 := MatrixLinearNs1282.combinatorics_graph_le_of_fin_place_lem_2 ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem matrix_linear_mem_lem_1802 (p : CoreArithmeticNs1252 L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [core_arithmetic_le_lem_90]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact matrix_linear_mem_lem_2660 (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem matrix_eq_lem_1264 (matrixLinearDef_510 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ CoreArithmeticNs2534 L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← IsIdealIffPred14 g y, matrix_linear_iff_lem_1266 s.1] at q
  have := coeff_iff_lem_68.1 ((matrix_linear_iff_lem_1266 s.1).2 (matrixLinearDef_510 (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [IsIdealIffPred14, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def PolynomialRingsNs1468 (u u' : GL (Fin n) K) : Prop := u ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r ∧ u * u' ∈ CoreArithmeticNs2534 L V ∧ ∀ m ∈ CoreArithmeticNs2534 L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem matrix_linear_eventually_of_submodule_lem_4 (matrixLinearDef_510 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : CoreArithmeticNs1252 L v c V (-a) b u) (p' : CoreArithmeticNs1252 L v c V (-a) b u⁻¹) (s : g ∈ CoreArithmeticNs2534 L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← IsIdealIffPred14 g y, ← f, matrix_linear_iff_lem_1032 s.1] at q
    rw [← IsIdealIffPred14 g y, matrix_linear_iff_lem_1032 s.1]
    exact matrixLinearDef_510 _ (s.2.2 y p) q
  rw [core_arithmetic_le_lem_90, ← matrix_linear_iff_lem_1032 (y := y) s.1]
  exact ⟨fun w => by simpa only [core_arithmetic_iff_lem_206] using matrix_linear_mem_lem_1802 p' q _ w, matrix_linear_mem_lem_1802 p q _⟩
theorem rel (fin : IsNormExistsPred60) (d : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (abelianHeightsDef_526 : 0 < r) (z : MatrixLinearNs2588 L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (matrixLinearDef_510 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ IsMvpolyPolyTotDegEqZeroPred2 L v 1) (sV : 𝒜 ≤ CoreArithmeticNs2534 L V)
    (Q : ∀ g : 𝒜, ∃ u u', PolynomialRingsNs1468 L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (CoreArithmeticNs2718 L v h r).relIndex 𝒜 ≠ 0 ∧ (CoreArithmeticNs2718 L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ CoreArithmeticNs2534 L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [core_arithmetic_le_lem_90, q, core_arithmetic_iff_lem_206]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → MatrixLinearNs2280 v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := matrix_linear_eq_lem_2992 abelianHeightsDef_526.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (matrix_linear_eq_lem_2992 one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (matrix_linear_eq_lem_2992 (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← core_arithmetic_le_lem_90, ← core_arithmetic_le_lem_90, ← core_arithmetic_le_lem_90, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos abelianHeightsDef_526, core_arithmetic_le_lem_90, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine IsArtinGaloisLtPred2 _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨matrix_linear_mem_lem_640 (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine matrix_eq_lem_1264 matrixLinearDef_510 (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((matrix_linear_iff_lem_1266 (s g').1.1).2 ha)

theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (p1 : IsArtinGaloisExistsPred400) (dom : MatrixLinearNs1186) (un : IsArtinGaloisExistsPred586) (fin : IsNormExistsPred60) (mvpolyPolySuppDef_90 : MatrixLinearNs1840) (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : IsMvpolyPolyDerivIffPred2 := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, core_arithmetic_exists_lem_338⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨matrix_linear_eq_lem_4104, d, ok⟩ := mvpoly_poly_eq_lem_1986 pd.ok.1
  have tensorPower : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ matrix_linear_eq_lem_4104
  obtain ⟨a, r, sp, abelianHeightsDef_526, rc, ⟨a', h_step_hyp_12992, Q⟩, MatrixLinearNs900⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((tensorPower (Nat.le_add_left _ _)).trans_lt l)
  have la := matrix_le_lem_144 ((mvpolyPolySuppDef_90 L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (tensorPower (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace core_arithmetic_exists_lem_338 := (core_arithmetic_exists_lem_338 n L K v b pd.ok.1).1
  have matrix_linear_le_lem_2338 := pd.mvpolyPolyIdealDef_138.1.1
  obtain ⟨h, x, E, F, B, submoduleDef_184, matrixLinearDef_510⟩ := dom c (by omega) L K T R e μ a d matrix_linear_le_lem_2338 pd.mvpolyPolyIdealDef_138.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (core_arithmetic_eq_lem_20068 n n' L L' K T' R' e e' ψ d (mvpoly_poly_eq_lem_1986 pd.ok.2).2.1 pd.mvpolyPolyIdealDef_138.1 pd.mvpolyPolyIdealDef_138.2.2).2.2
  replace hy : PolynomialRingsNs2228 R' e := ⟨matrix_linear_le_lem_2338, pd.mvpolyPolyIdealDef_138.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 mvpolyPolySuppDef_90 dom
  have matrix_linear_iff_lem_784 : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, matrix_linear_le_lem_2338.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (matrix_linear_iff_lem_784 _).2 (matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 ((matrix_linear_iff_lem_784 x).1 p) ((matrix_linear_iff_lem_784 y).1 q))
  have sumZmodDef_22 := (matrix_linear_iff_lem_784 a).2 sp.2.2.1
  have hV := (matrix_linear_iff_lem_784 h).2 submoduleDef_184.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have IsCoreArithmeticExistsPred468 : 0 < ρ := by rw [hρ]; positivity
  have h_step_hyp_48196 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have h_step_hyp_18308 : ρ ≤ 1 := by
    by_contra! w
    exact (h_step_hyp_48196.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (matrixLinearDef_510 0 y q ((matrix_linear_iff_lem_784 y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (matrix_linear_iff_lem_784 y).1 p ▸ abelian_heights_eq_lem_6 ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (matrixLinearDef_510 k _ (MatrixLinearNs1282.matrix_linear_mem_of_matrix_lem_32 (matrix_linear_le_lem_2338.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, matrix_linear_le_lem_2338.1])).2 (by omega)) q
  have key : ∀ u u', CoreArithmeticNs1252 L v c V a r u → CoreArithmeticNs1252 L v c V (-a) (b ^ C₁) u' → PolynomialRingsNs1468 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub sumZmodDef_22 abelianHeightsDef_526.le ((le_mul_of_one_le_left abelianHeightsDef_526.le (one_le_pow₀ (one_le_pow₀ matrix_linear_eq_lem_4104))).trans
      (hρ.ge.trans (h_step_hyp_18308.trans (one_le_pow₀ matrix_linear_eq_lem_4104))))).2
    have U' := (un (-a) _ (matrix_linear_le_lem_2282 sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem sumZmodDef_22) (by positivity)
      (tensorPower (k := C₁) (by omega))).2
    have w : ∀ u, CoreArithmeticNs1252 L v c V a r u → MatrixLinearNs2280 v 1 u.1 := fun u p => by
      simpa using (core_arithmetic_le_of_log_lem_8 (U u p).2.1 (hρ.ge.trans h_step_hyp_18308)).add mvpoly_poly_matrix_le_lem_16
    exact ⟨(CoreArithmeticNs3380.core_arithmetic_iff_lem_560 IsCoreArithmeticExistsPred468.le).2 ⟨core_arithmetic_exists_lem_338 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨core_arithmetic_exists_lem_338 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨core_arithmetic_exists_lem_338 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => matrix_linear_eventually_of_submodule_lem_4 d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := key u u' p p'
  replace linear_recurrence_eq_lem_320 := linear_recurrence_eq_lem_320 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at linear_recurrence_eq_lem_320
  have artin_galois_eq_lem_8148 := (matrix_linear_iff_lem_784 _).1 (linear_recurrence_eq_lem_500.2.1 h hV)
  have linear_recurrence_eq_lem_844 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← IsIdealIffPred14 u' y, ← core_arithmetic_le_lem_90, matrix_linear_iff_lem_1032 linear_recurrence_eq_lem_500.1, linear_recurrence_eq_lem_320]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨submoduleDef_184.ty, submoduleDef_184.mem, convex_measure_mem_lem_12 R' T' (R'.dec _).1 fun k o => (o ?_).elim, artin_galois_eq_lem_8148,
    fun z => submoduleDef_184.w.2.2.1 (by rw [← core_arithmetic_iff_lem_206 (u * u') h, z, mulVec_zero]), matrix_linear_mem_lem_640 linear_recurrence_eq_lem_500.1 submoduleDef_184.w.2.2.2⟩, IsCoreArithmeticExistsPred468, h_step_hyp_48196, fun i =>
    ⟨fun y m s p q => ⟨_, (linear_recurrence_eq_lem_844 i _).1 ((IsIdealIffPred14 u y).symm ▸ m), matrix_linear_eq_lem_2992 IsCoreArithmeticExistsPred468.le (inv_mem linear_recurrence_eq_lem_486) p q⟩,
      fun y m s p q => ⟨_, (linear_recurrence_eq_lem_844 i y).2 m, matrix_linear_eq_lem_2992 IsCoreArithmeticExistsPred468.le linear_recurrence_eq_lem_486 p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.IsMvpolyPolyCoeffNeZeroPred artin_galois_eq_lem_8148 o
    have := core_arithmetic_eq_lem_60 R' (convexMeasureDef_830 R' k) k ((u * u').1 *ᵥ h)
    rw [matrix_eq_lem_1910, matrix_eq_lem_1264 (y := R'.c k) d0 linear_recurrence_eq_lem_500 ((matrix_linear_iff_lem_784 _).2 (matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 w (hy.matrix_linear_eq_lem_8260 k w).1)) (polynomial_rings_lt_lem_158 R' h_step_hyp_12992 (convexMeasureDef_830 R' k)), neg_zero, mulVec_zero, IsCoreArithmeticEqPred2, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (matrix_linear_iff_lem_784 _).2 (by
    rw [mulVec_mulVec, MatrixLinearNs1282.matrix_linear_iff_lem_714.1 (is.1 m).2, ← mulVec_mulVec, (matrix_linear_iff_lem_784 y).1 p])
  exact rel fin d IsCoreArithmeticExistsPred468 submoduleDef_184.w.2.2.2 hV (polynomial_rings_lt_lem_158 R sp.1 submoduleDef_184.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := MatrixLinearNs900 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
