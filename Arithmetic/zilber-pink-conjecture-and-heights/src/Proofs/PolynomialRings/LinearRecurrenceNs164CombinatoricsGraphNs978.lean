import Proofs.CoreArithmetic.CoreArithmeticNs3602CardEq462
import Proofs.MatrixLinear.MatrixLinearNs1232ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open MvPolynomial Set
open MatrixLinearNs2372.F hiding Closed2 Subvariety dim defect Optimal chains_2
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 CombinatoricsGraphNs30)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop} {V S : Set A}

abbrev CombinatoricsGraphNs978 (PolynomialRingsNs272 : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => PolynomialRingsNs272 S ∧ S ⊆ V
theorem polynomial_rings_subset_lem_18 (h : 𝓕 ⊆ 𝓕') (c : MatrixLinearNs2372.F.Closed2 X 𝓕 V) : MatrixLinearNs2372.F.Closed2 X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem polynomial_rings_le_lem_676 (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : IsMvpolyPolyCoeffExistsPred32 θ K ⊆ IsMvpolyPolyCoeffExistsPred32 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕)
include n1 n
theorem prime_spectrum_fin_place_log_height_ne_zero_lem {W W'} (a : MatrixLinearNs2372.F.Subvariety X 𝓕 W) (b : MatrixLinearNs2372.F.Subvariety X 𝓕 W') (l : W ⊆ W') (d : MatrixLinearNs2372.F.dim X 𝓕 W' ≤ MatrixLinearNs2372.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem abs_exists_lem_112 (s : IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272) (h : CombinatoricsGraphNs978 PolynomialRingsNs272 V S) : MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, PolynomialRingsNs272 T ∧ S ⊆ T ∧ MatrixLinearNs2372.F.dim X 𝓕 T = m} ≤ MatrixLinearNs2372.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := Nat.sInf_mem (s := {m | ∃ T, PolynomialRingsNs272 T ∧ W ⊆ T ∧ MatrixLinearNs2372.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : MatrixLinearNs2372.F.dim X 𝓕 W < MatrixLinearNs2372.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨prime_spectrum_fin_place_log_height_ne_zero_lem n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold MatrixLinearNs2372.F.defect
  omega⟩
theorem matrix_linear_exists_lem_796 (s : ∀ S, PolynomialRingsNs272 S → MatrixLinearNs2372.F.Subvariety X 𝓕 S) (h : PolynomialRingsNs272 S) (l : S ⊆ V) : ∃ Q, CombinatoricsGraphNs978 PolynomialRingsNs272 V Q ∧ S ⊆ Q := by
  have IsMvpolyPolyCardExistsPred10 : BddAbove (MatrixLinearNs2372.F.dim X 𝓕 '' {T | (PolynomialRingsNs272 T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨MatrixLinearNs2372.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (linear_recurrence_iff_lem_94.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (PolynomialRingsNs272 T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ IsMvpolyPolyCardExistsPred10
  exact ⟨Q, ⟨a, fun T t u => (prime_spectrum_fin_place_log_height_ne_zero_lem n1 n (s Q a.1) (s T t.1) u ((le_csSup IsMvpolyPolyCardExistsPred10 ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem abs_finite_lem_10 (s : ∀ S, PolynomialRingsNs272 S → MatrixLinearNs2372.F.Subvariety X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, MatrixLinearNs2372.F.Closed2 X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | CombinatoricsGraphNs978 PolynomialRingsNs272 Y S}.Finite) (u : ∀ S, PolynomialRingsNs272 S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | CombinatoricsGraphNs978 PolynomialRingsNs272 V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem abs_finite_lem_8 (s : ∀ S, PolynomialRingsNs272 S → MatrixLinearNs2372.F.Subvariety X 𝓕 S) (v : MatrixLinearNs2372.F.Closed2 X 𝓕 V)
    (h : ∀ Y, MatrixLinearNs2372.F.Subvariety X 𝓕 Y → Y ⊆ V → {S | CombinatoricsGraphNs978 PolynomialRingsNs272 Y S}.Finite) : {S | CombinatoricsGraphNs978 PolynomialRingsNs272 V S}.Finite :=
  abs_finite_lem_10 n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : CombinatoricsGraphNs30 a Λ X 𝓕 𝓕') (s : ∀ S, PolynomialRingsNs272 S → MatrixLinearNs2372.F.Subvariety X 𝓕 S)
  (s2 : ∀ S', h_step_hyp_12926 S' ↔ ∃ S, PolynomialRingsNs272 S ∧ S' = IsAbsExistsPred10 a ⊤ S)
include c s s2
theorem abs_finite_lem_2 (n' : ArtinGaloisStruct628 X 𝓕') (s1 : ∀ S, PolynomialRingsNs272 S → ∀ γ, PolynomialRingsNs272 (a γ '' S))
    (h : ∀ V, MatrixLinearNs2372.F.Subvariety X 𝓕' V → {S | CombinatoricsGraphNs978 h_step_hyp_12926 V S}.Finite) (V₀) (v₀ : MatrixLinearNs2372.F.Subvariety X 𝓕 V₀) : {S | CombinatoricsGraphNs978 PolynomialRingsNs272 V₀ S}.Finite := by
  by_contra schemes_curves_prop_lem_1272
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | MatrixLinearNs2372.F.Subvariety X 𝓕 V ∧ ¬ {S | CombinatoricsGraphNs978 PolynomialRingsNs272 V S}.Finite} ⟨V₀, v₀, schemes_curves_prop_lem_1272⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have matrixLinearDef_1370 := fun {W} (w : MatrixLinearNs2372.F.Subvariety X 𝓕 W) => CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_70 c.act (linear_recurrence_iff_lem_94.1 w.1).1
  refine hV (abs_finite_lem_10 n1 n s (((h _ (c.core_arithmetic_prop_lem_12 v)).biUnion fun S' u => (c.polynomial_rings_eq_lem_4466 _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine abs_finite_lem_8 n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, core_arithmetic_le_lem_5742⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, core_arithmetic_le_lem_5742.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := matrix_linear_exists_lem_796 n1 n' (PolynomialRingsNs272 := h_step_hyp_12926) (fun S' t => (f2 S' t).symm ▸ c.core_arithmetic_prop_lem_12 (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_8 l)
    obtain ⟨γ, -, y, core_arithmetic_le_lem_1694, y2⟩ := (f2 Q q.1.1).le (l' (matrixLinearDef_1370 (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, core_arithmetic_le_lem_1694, y2.symm⟩
theorem abs_eq_lem_1476 (h : ∀ V, MatrixLinearNs2372.F.Subvariety X 𝓕 V → {S | CombinatoricsGraphNs978 PolynomialRingsNs272 V S}.Finite) (v : MatrixLinearNs2372.F.Closed2 X 𝓕' V) : {S | CombinatoricsGraphNs978 h_step_hyp_12926 V S}.Finite :=
  ((abs_finite_lem_8 n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (IsAbsExistsPred10 a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := matrix_linear_exists_lem_796 n1 n s u ((CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_70 c.act (linear_recurrence_iff_lem_94.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_8 q.1.2).trans ((c.cl V).1 v).2.le⟩ (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_8 l)).antisymm
      (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_8 l)⟩
end

theorem core_arithmetic_lt_lem_330 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem matrix_linear_eq_lem_3008 {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem matrix_linear_eq_lem_12252 {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem polynomial_rings_eq_lem_3490 {E d} {x y : κ → ℂ} (h : PolynomialRingsDegreesNs E d x) (e : ConvexMeasureNs1122 x y) : PolynomialRingsDegreesNs E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem mvpoly_poly_iff_lem_160 {c₀} (h : θ p c₀ ≠ 0) : ConvexMeasureNs1122 (θ p) (linear_recurrence_le_lem θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem polynomial_rings_iff_of_mvpoly_poly_lem_18 {x y : κ → ℂ} (e : ConvexMeasureNs1122 x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem artin_galois_eq_lem_7434 (h : ArtinGaloisNs4 X θ σ p q) : ArtinGaloisNs4 X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, matrix_linear_eq_lem_3008 ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem polynomial_rings_iff_of_mvpoly_poly_lem_68 (h : ArtinGaloisNs4 X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_18 h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem coeff_mem_lem_164 (h : ArtinGaloisNs4 X θ σ p q) {x y} (h' : ArtinGaloisNs4 X θ σ x y) (m : x ∈ core_arithmetic_eq_lem_236 X θ AlgebraicNumbers p) : y ∈ core_arithmetic_eq_lem_236 X θ AlgebraicNumbers q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (polynomial_rings_iff_of_mvpoly_poly_lem_68 (artin_galois_eq_lem_7434 h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((polynomial_rings_iff_of_mvpoly_poly_lem_68 (artin_galois_eq_lem_7434 h) a).2 z))⟩
theorem abs_le_lem_6 {E : Subfield ℂ} (h : MatrixLinearNs2372.F.Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : MatrixLinearNs2372.F.Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine linear_recurrence_iff_lem_94.2 ⟨fun _ a => (linear_recurrence_iff_lem_94.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((linear_recurrence_iff_lem_94.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end PureShimura.LinearRecurrenceNs164
