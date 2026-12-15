import Proofs.ComplexAnalytic.MatrixLinearNs1010MatrixLinearEq
import Proofs.PolynomialRings.TLift
import Proofs.PolynomialRings.MMvpolyPolyMem

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.T
open MvPolynomial Filter Topology Set MatrixLinearNs2372.F
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MixedShimura.T (linear_recurrence_iff_lem_94 polynomial_rings_mem_lem_384)
open MixedShimura.M (polynomial_rings_prop_of_diff_lem)
open MixedShimura.MatrixLinearNs1010 (matrix_linear_eq_lem_3008 core_arithmetic_ne_zero_lem_678 matrix_linear_eq_lem_12252 mvpoly_poly_iff_lem_150 artin_galois_mem_of_mvpoly_poly_lem_104)
variable {A A' κ κ' : Type}

def SchemesCurvesNs30 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
  zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}
theorem den (sp : InjStruct50) (deriv_norm_integral_le_lem_2 : SchemesCurvesNs30) [Fintype κ] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (φ : MvPolynomial κ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure {y | ∃ ψ : R →+* ℂ, ψ h ≠ 0 ∧ ∀ f, ψ (φ f) = eval y f} := by
  have : Algebra.FiniteType φ.range R := .of_restrictScalars_finiteType ℂ _ _
  obtain ⟨⟨_, d, rfl⟩, d0, hd⟩ := sp φ.range R Subtype.val_injective h h0
  refine (deriv_norm_integral_le_lem_2 κ _ d (RingHom.ker_isPrime φ) fun z => d0 (Subtype.ext z)).trans (closure_mono fun y ⟨u, v⟩ => ?_)
  obtain ⟨χ, e⟩ : ∃ χ : φ.range →+* ℂ, ∀ f, χ (φ.rangeRestrict f) = eval y f :=
    ⟨φ.rangeRestrict.toRingHom.liftOfSurjective φ.rangeRestrict_surjective ⟨eval y, fun f z => u f (congrArg Subtype.val z)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  obtain ⟨ψ, a, b⟩ := hd ℂ χ ((e d).trans_ne v)
  exact ⟨ψ, a, fun f => (b (φ.rangeRestrict f)).trans (e f)⟩
theorem artin_galois_eq_lem_7100 (sp : InjStruct50) (deriv_norm_integral_le_lem_2 : SchemesCurvesNs30) [Fintype κ] [Fintype κ'] {P : Ideal (MvPolynomial κ' ℂ)} (pr : P.IsPrime) (Q : κ → MvPolynomial κ' ℂ) {g h}
    (matrixLinearDef_936 : g ∉ P) (h0 : h ∉ P) {y : κ → ℂ}
    (hy : ∀ f, (∀ x ∈ zeroLocus ℂ P, eval x g ≠ 0 → eval (fun i => eval x (Q i) / eval x g) f = 0) → eval y f = 0) :
    y ∈ closure {y | ∃ x ∈ zeroLocus ℂ P, eval x g ≠ 0 ∧ eval x h ≠ 0 ∧ y = fun i => eval x (Q i) / eval x g} := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors (x := Ideal.Quotient.mk P g) (mt Ideal.Quotient.eq_zero_iff_mem.1 matrixLinearDef_936)
  let R := Localization.Away (Ideal.Quotient.mk P g)
  have : IsDomain R := IsLocalization.isDomain_localization le
  have : Algebra.FiniteType ℂ R := .trans (S := MvPolynomial κ' ℂ ⧸ P) inferInstance inferInstance
  let ι : MvPolynomial κ' ℂ →+* R := (algebraMap _ R).comp (Ideal.Quotient.mk P)
  obtain ⟨v, core_arithmetic_iff_lem_206⟩ : ∃ v, ι g * v = 1 := ⟨_, IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P g)⟩
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval fun i => ι (Q i) * v
  have cc : ∀ z, φ (C z) = ι (C z) := fun z => (algHom_C φ z).trans (IsScalarTower.algebraMap_apply ℂ (MvPolynomial κ' ℂ ⧸ P) R z)
  have key : ∀ (ψ : R →+* ℂ) x, (∀ G, ψ (ι G) = eval x G) → eval x g ≠ 0 ∧ ∀ i, ψ (φ (X i)) = eval x (Q i) / eval x g := fun ψ x e => by
    have := congrArg ψ core_arithmetic_iff_lem_206
    rw [map_mul, map_one, e] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, fun i => by rw [aeval_X, map_mul, e, eq_inv_of_mul_eq_one_right this, div_eq_mul_inv]⟩
  refine closure_mono ?_ (den sp deriv_norm_integral_le_lem_2 φ (h := ι h) (fun z => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (IsLocalization.injective R le
    (z.trans (map_zero _).symm)))) fun f z => hy f fun x u w => ?_)
  · rintro y ⟨ψ, a, b⟩
    have e : ∀ G, ψ (ι G) = eval (fun i => ψ (ι (X i))) G := RingHom.congr_fun (f := ψ.comp ι)
      (ringHom_ext (fun z => ((congrArg ψ (cc z)).symm.trans (b _)).trans ((eval_C z).trans (eval_C z).symm)) fun i => by rw [eval_X]; rfl)
    refine ⟨_, fun G m => (e G).symm.trans ?_, (key ψ _ e).1, e h ▸ a, funext fun i => ((b _).trans (eval_X i)).symm.trans ((key ψ _ e).2 i)⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero]
  · obtain ⟨ψ, e⟩ : ∃ ψ : R →+* ℂ, ∀ G, ψ (ι G) = eval x G :=
      ⟨IsLocalization.Away.lift (Ideal.Quotient.mk P g) (g := Ideal.Quotient.lift P (eval x) u) (Ne.isUnit w),
        fun G => IsLocalization.Away.lift_eq _ _ _⟩
    refine (RingHom.congr_fun (f := ψ.comp φ) (ringHom_ext (fun z => ((congrArg ψ (cc z)).trans (e _)).trans
      ((eval_C z).trans (eval_C z).symm)) fun i => ((key ψ x e).2 i).trans (by rw [eval_X])) f).symm.trans ?_
    exact (congrArg ψ z).trans (map_zero _)
theorem polynomial_rings_dvd_lem_56 (v : κ → ℂ) : ConvexMeasureNs1122 v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem hyp (X : Set A) (Θ : A → κ → ℂ) {n : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous n) :
    Closed2 X (polynomial_rings_iff_lem_218 Θ) {p ∈ X | eval (Θ p) P = 0} :=
  linear_recurrence_iff_lem_94.2 ⟨fun _ u => u.1, fun _ a b => ⟨n, P, h, fun _ u => u.2, fun z => b ⟨a, z⟩⟩⟩

variable (X : Set A) (X' : Set A') (Θ : A → κ → ℂ) (witt_fld : A' → κ' → ℂ) (J : A → A')
def up (Z : Set A) : Set A' := {w ∈ X' | ∃ p ∈ Z, ConvexMeasureNs1122 (witt_fld (J p)) (witt_fld w)}
def abs_lt_lem_58 (W : Set A') : Set A := {q ∈ X | ∃ p ∈ X, ConvexMeasureNs1122 (Θ p) (Θ q) ∧ J p ∈ W}
variable [TopologicalSpace A]
structure ConvexMeasureNs1758 : Prop where
  mvpolyPolyDef_182 : ∃ 𝒯, ArtinGaloisNs80 X Θ 𝒯
  prop_fld_1252 : ∃ 𝒯, ArtinGaloisNs80 X' witt_fld 𝒯
  mem : MapsTo J X X'
  cl : Closed2 X' (polynomial_rings_iff_lem_218 witt_fld) (up X' witt_fld J X)
  reg : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (witt_fld (J q)) Q = μ q * Θ q i
  fin : ∀ W, Closed2 X' (polynomial_rings_iff_lem_218 witt_fld) W → ∃ 𝒞 : Set (Set A'), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, Closed2 X' (polynomial_rings_iff_lem_218 witt_fld) Y ∧ dim X' (polynomial_rings_iff_lem_218 witt_fld) Y = dim X' (polynomial_rings_iff_lem_218 witt_fld) W) ∧ ∀ q ∈ X, q ∈ abs_lt_lem_58 X Θ J W ↔ J q ∈ ⋃₀ 𝒞
  matrix_linear_le_lem_368 : (∀ c, ContinuousOn (Θ · c) X) ∧ ∀ c, ContinuousOn (fun p => witt_fld (J p) c) X
  matrix_linear_prop_lem_1924 : ∀ p ∈ X, ∀ c, Θ p c ≠ 0 → ∃ K ⊆ X, IsCompact K ∧
    ∀ᶠ u in 𝓝 (linear_recurrence_le_lem Θ c p), ∀ z ∈ X, Θ z c ≠ 0 → linear_recurrence_le_lem Θ c z = u → ∃ q ∈ K, ConvexMeasureNs1122 (Θ q) (Θ z)
variable {X X' Θ witt_fld J} (h : ConvexMeasureNs1758 X X' Θ witt_fld J) {V Z : Set A} {W W' : Set A'}
include h
theorem ConvexMeasureNs1758.matrix_linear_eq_of_matrix_lem_4 {p q : A} (a : p ∈ X) (b : q ∈ X) : ConvexMeasureNs1122 (witt_fld (J p)) (witt_fld (J q)) → ConvexMeasureNs1122 (Θ p) (Θ q) := by
  rintro ⟨s, s0, e⟩
  obtain ⟨m, μ, m0, k⟩ := h.reg p a
  have w : ∀ i, μ q * Θ q i = s ^ m * μ p * Θ p i := fun i => by
    obtain ⟨Q, u, v⟩ := k i
    rw [← v q b, e, PureShimura.MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 u, v p a, mul_assoc]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (h.mvpolyPolyDef_182.choose_spec.ne p a)
  have z := mul_ne_zero (pow_ne_zero m s0) m0
  have q0 : μ q ≠ 0 := left_ne_zero_of_mul ((w i).trans_ne (mul_ne_zero z n))
  exact ⟨s ^ m * μ p / μ q, div_ne_zero z q0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w, mul_div_cancel_left₀ _ q0]⟩
theorem ConvexMeasureNs1758.polynomial_rings_mem_lem_128 (c : Closed2 X (polynomial_rings_iff_lem_218 Θ) Z) : Closed2 X' (polynomial_rings_iff_lem_218 witt_fld) (up X' witt_fld J Z) := linear_recurrence_iff_lem_94.2 ⟨fun _ u => u.1, fun w a n => by
  by_cases y : w ∈ up X' witt_fld J X
  · obtain ⟨-, p, u, v⟩ := y
    obtain ⟨k, P, hP, z, z0⟩ := (linear_recurrence_iff_lem_94.1 (MixedShimura.T.lift (φ' := fun q => witt_fld (J q)) c h.reg)).2 p u fun m => n ⟨a, p, m, v⟩
    exact ⟨k, P, hP, fun q ⟨_, t, m, e⟩ => (polynomial_rings_prop_of_diff_lem hP e).2 (z t m), mt (polynomial_rings_prop_of_diff_lem hP v).1 z0⟩
  · obtain ⟨k, P, hP, z, z0⟩ := (linear_recurrence_iff_lem_94.1 h.cl).2 w a y
    exact ⟨k, P, hP, fun q ⟨o, t, m, e⟩ => z q ⟨o, t, (linear_recurrence_iff_lem_94.1 c).1 m, e⟩, z0⟩⟩
theorem ConvexMeasureNs1758.ex (c : Closed2 X' (polynomial_rings_iff_lem_218 witt_fld) W) (s : W ⊆ up X' witt_fld J X) {w} (m : w ∈ W) :
    ∃ p ∈ abs_lt_lem_58 X Θ J W, J p ∈ W ∧ ConvexMeasureNs1122 (witt_fld (J p)) (witt_fld w) :=
  let ⟨_, p, u, v⟩ := s m
  have t := polynomial_rings_mem_lem_384 c m (h.mem u) (matrix_linear_eq_lem_3008 v)
  ⟨p, ⟨u, p, u, polynomial_rings_dvd_lem_56 _, t⟩, t, v⟩
theorem ConvexMeasureNs1758.polynomial_rings_subset_lem_32 (c : Closed2 X (polynomial_rings_iff_lem_218 Θ) Z) (s : W ⊆ up X' witt_fld J Z) : abs_lt_lem_58 X Θ J W ⊆ Z := fun _ ⟨a, _, b, e, m⟩ =>
  let ⟨_, _, u, v⟩ := s m
  polynomial_rings_mem_lem_384 c (polynomial_rings_mem_lem_384 c u b (h.matrix_linear_eq_of_matrix_lem_4 ((linear_recurrence_iff_lem_94.1 c).1 u) b v)) a e
variable [Fintype κ] [Fintype κ'] [T2Space A] (G : OptimalSubvarieties.PolynomialRingsStruct232)
include G
omit [Fintype κ] in
theorem ConvexMeasureNs1758.matrix_linear_exists_lem_198 (c : Closed2 X' (polynomial_rings_iff_lem_218 witt_fld) W) {K : Set A} (s : K ⊆ X) (k : IsCompact K) : IsCompact (K ∩ abs_lt_lem_58 X Θ J W) := by
  obtain ⟨𝒞, f, a, b⟩ := h.fin W c
  obtain ⟨T, t, e⟩ := ((G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ h.prop_fld_1252.choose_spec).1).2.2.1 𝒞 f fun Y u => (a Y u).1).1
  convert k.inter_right (isClosed_biInter (s := T) (f := fun F => K ∩ (fun p => F (J p)) ⁻¹' {0}) fun F u => ?_) using 1
  · exact Set.ext fun q => and_congr_right fun m => (b q (s m)).trans (by
      rw [e]; exact ⟨fun u => mem_biInter fun F v => ⟨m, u.2 F v⟩, fun u => ⟨h.mem (s m), fun F v => (mem_iInter₂.1 u F v).2⟩⟩)
  · obtain ⟨_, P, -, -, rfl⟩ := t u
    exact ((P.continuous_eval.comp_continuousOn (continuousOn_pi.2 h.matrix_linear_le_lem_368.2)).mono s).preimage_isClosed_of_isClosed k.isClosed
      isClosed_singleton
variable (deriv_norm_integral_le_lem_2 : SchemesCurvesNs30)
include deriv_norm_integral_le_lem_2
theorem ConvexMeasureNs1758.mvpoly_poly_eq_zero_lem_12 (o : Subvariety X' (polynomial_rings_iff_lem_218 witt_fld) W) (s : W ⊆ up X' witt_fld J X) : Closed2 X (polynomial_rings_iff_lem_218 Θ) (abs_lt_lem_58 X Θ J W) :=
    linear_recurrence_iff_lem_94.2 ⟨fun _ u => u.1, fun p a n => by_contra fun z => n (by
  have z : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ q ∈ abs_lt_lem_58 X Θ J W, eval (Θ q) P = 0) → eval (Θ p) P = 0 :=
    fun k P u v => by_contra fun w => z ⟨k, P, u, v, w⟩
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mvpolyPolyDef_182
  obtain ⟨h_step_hyp_59978, prop_fld_1252⟩ := h.prop_fld_1252
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne p a)
  obtain ⟨q₀, b, q0, polynomial_rings_lt_lem_158⟩ : ∃ q ∈ X, Θ q c ≠ 0 ∧ J q ∈ W := by_contra fun y => c0 ((eval_X c).symm.trans (z 1 _ (isHomogeneous_X ℂ c)
    fun q ⟨_, t, u, e, m⟩ => (eval_X c).trans (by_contra fun x => y ⟨t, u, core_arithmetic_ne_zero_lem_678 e x, m⟩)))
  obtain ⟨m, μ, m0, k⟩ := h.reg q₀ b
  choose Q hQ coreArithmeticDef_482 using k
  obtain ⟨c', c1⟩ := Function.ne_iff.1 (prop_fld_1252.ne _ (h.mem b))
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (G.f.val_fld_1576 _ _ X' witt_fld h_step_hyp_59978 prop_fld_1252).2 c'
  obtain ⟨pr, hW, T, t, χ⟩ := linear_recurrence_eq_lem_486 W o ⟨_, polynomial_rings_lt_lem_158, c1⟩
  have ev : ∀ q ∈ X, ∀ i, eval (linear_recurrence_le_lem witt_fld c' (J q)) (Q i) = (witt_fld (J q) c')⁻¹ ^ m * μ q * Θ q i := fun q u i => by
    rw [mul_assoc, ← coreArithmeticDef_482 i q u, ← PureShimura.MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hQ i)]
    exact congrArg (eval · _) (funext fun _ => div_eq_inv_mul _ _)
  have IsMvpolyPolyCoeffNeZeroPred : ∀ q ∈ X, eval (linear_recurrence_le_lem witt_fld c' (J q)) (Q c) ≠ 0 → Θ q c ≠ 0 ∧
      (fun i => eval (linear_recurrence_le_lem witt_fld c' (J q)) (Q i) / eval (linear_recurrence_le_lem witt_fld c' (J q)) (Q c)) = linear_recurrence_le_lem Θ c q := fun q u v => by
    simp only [ev q u] at v ⊢
    exact ⟨right_ne_zero_of_mul v, funext fun i => mul_div_mul_left _ _ (left_ne_zero_of_mul v)⟩
  have nz : ∀ q ∈ X, eval (witt_fld (J q)) (.X c' * Q c) ≠ 0 → witt_fld (J q) c' ≠ 0 ∧ eval (linear_recurrence_le_lem witt_fld c' (J q)) (Q c) ≠ 0 := fun q u v => by
    rw [map_mul, eval_X, coreArithmeticDef_482 c q u, mul_ne_zero_iff] at v
    exact ⟨v.1, by rw [ev q u, mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero v.1)) v.2⟩
  have n0 : eval (witt_fld (J q₀)) (.X c' * Q c) ≠ 0 := by rw [map_mul, eval_X, coreArithmeticDef_482 c _ b]; exact mul_ne_zero c1 (mul_ne_zero m0 q0)
  have hc := (isHomogeneous_X ℂ c').mul (hQ c)
  suffices cl : linear_recurrence_le_lem Θ c p ∈ closure (linear_recurrence_le_lem Θ c '' {z ∈ abs_lt_lem_58 X Θ J W | Θ z c ≠ 0}) by
    obtain ⟨K, s1, s2, witt_subspace_eq_lem_2272⟩ := h.matrix_linear_prop_lem_1924 p a c c0
    obtain ⟨q, ⟨u, -, q', u', e', v⟩, w, e⟩ := MixedShimura.MatrixLinearNs1010.IsSubmoduleIffPred (W := abs_lt_lem_58 X Θ J W) (h.matrix_linear_exists_lem_198 G o.1 s1 s2) (fun x u => mvpolyPolyDef_182.ne x (s1 u.1))
      (fun c => (h.matrix_linear_le_lem_368.1 c).mono fun x u => s1 u.1) (witt_subspace_eq_lem_2272.mono fun y u x ⟨v, t, t1, t2, matrix_linear_le_lem_2088⟩ w e => let ⟨q, k, l⟩ := u x v w e
        ⟨q, ⟨k, s1 k, t, t1, matrix_linear_eq_lem_12252 t2 (matrix_linear_eq_lem_3008 l), matrix_linear_le_lem_2088⟩, l⟩) cl
    exact ⟨a, q', u', matrix_linear_eq_lem_12252 e' (mvpoly_poly_iff_lem_150 w c0 e), v⟩
  refine closure_mono ?_ (artin_galois_eq_lem_7100 G.f.val_fld_460 deriv_norm_integral_le_lem_2 pr Q (fun x => (nz _ b n0).2 (artin_galois_mem_of_mvpoly_poly_lem_104.1 x _ polynomial_rings_lt_lem_158 c1)) χ fun f y => ?_)
  · rintro _ ⟨x, u, v, w, rfl⟩
    obtain ⟨y, core_arithmetic_le_lem_1694, -, rfl⟩ := (linear_recurrence_eq_lem_500 _ fun f u => artin_galois_mem_of_mvpoly_poly_lem_104.2 fun y v => artin_galois_mem_of_mvpoly_poly_lem_104.1 u y ((linear_recurrence_iff_lem_94.1 o.1).1 v)).1 x u ⟨T, t, by
      simpa only [map_prod, eval_X] using w⟩
    obtain ⟨q, witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334⟩ := h.ex o.1 s (hW.le core_arithmetic_le_lem_1694)
    rw [show linear_recurrence_le_lem witt_fld c' y = linear_recurrence_le_lem witt_fld c' (J q) from funext (OptimalSubvarieties.C.mvpoly_poly_iff_lem_160 matrix_linear_ne_zero_lem_334 c')] at v ⊢
    exact ⟨q, ⟨witt_subspace_eq_lem_336, (IsMvpolyPolyCoeffNeZeroPred q witt_subspace_eq_lem_336.1 v).1⟩, (IsMvpolyPolyCoeffNeZeroPred q witt_subspace_eq_lem_336.1 v).2.symm⟩
  · obtain ⟨n, F, f1, f2⟩ := OptimalSubvarieties.C.tensor_liouville_iff_of_mvpoly_poly_lem_8 f c
    refine (f2 _).1 (z n F f1 fun q u => (h.polynomial_rings_subset_lem_32 (hyp X Θ f1) ((o.2.2 _ _ (h.polynomial_rings_mem_lem_128 (hyp X Θ f1)) (hyp X' witt_fld hc) fun w v =>
      or_iff_not_imp_right.2 fun x => ?_).resolve_right fun x => n0 (x polynomial_rings_lt_lem_158).2) u).2) c0
    obtain ⟨t, ⟨t1, -⟩, t2, matrix_linear_le_lem_2088⟩ := h.ex o.1 s v
    obtain ⟨r1, r2⟩ := nz t t1 fun e => x ⟨(s v).1, (polynomial_rings_prop_of_diff_lem hc matrix_linear_le_lem_2088).2 e⟩
    exact ⟨(s v).1, t, ⟨t1, (f2 _).2 fun _ => (congrArg (eval · f) (IsMvpolyPolyCoeffNeZeroPred t t1 r2).2).symm.trans
      (y _ (fun P u => artin_galois_mem_of_mvpoly_poly_lem_104.1 u _ t2 r1) r2)⟩, matrix_linear_le_lem_2088⟩)⟩
theorem ConvexMeasureNs1758.polynomial_rings_eq_lem_2318 (o : Subvariety X' (polynomial_rings_iff_lem_218 witt_fld) W) (s : W ⊆ up X' witt_fld J X) : Subvariety X (polynomial_rings_iff_lem_218 Θ) (abs_lt_lem_58 X Θ J W) :=
  ⟨h.mvpoly_poly_eq_zero_lem_12 G deriv_norm_integral_le_lem_2 o s, let ⟨_, m⟩ := o.2.1; (h.ex o.1 s m).imp fun _ u => u.1, fun _ _ y z t =>
    (o.2.2 _ _ (h.polynomial_rings_mem_lem_128 y) (h.polynomial_rings_mem_lem_128 z) fun _ m => let ⟨p, u, _, v⟩ := h.ex o.1 s m
      (t u).imp (fun k => ⟨(s m).1, p, k, v⟩) fun k => ⟨(s m).1, p, k, v⟩).imp (h.polynomial_rings_subset_lem_32 y) (h.polynomial_rings_subset_lem_32 z)⟩
theorem ConvexMeasureNs1758.polynomial_rings_eq_lem_832 (o : Subvariety X' (polynomial_rings_iff_lem_218 witt_fld) W) (s : W ⊆ up X' witt_fld J X) : dim X (polynomial_rings_iff_lem_218 Θ) (abs_lt_lem_58 X Θ J W) = dim X' (polynomial_rings_iff_lem_218 witt_fld) W := by
  obtain ⟨-, -, convexMeasureDef_106, -, polynomial_rings_le_lem_1756⟩ := G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ h.mvpolyPolyDef_182.choose_spec).1
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ h.prop_fld_1252.choose_spec).1
  have mono : ∀ {Y Y' : Set A'}, Y ⊆ Y' → abs_lt_lem_58 X Θ J Y ⊆ abs_lt_lem_58 X Θ J Y' := fun t _ ⟨a, p, b, e, m⟩ => ⟨a, p, b, e, t m⟩
  have le : ∀ n W, Subvariety X' (polynomial_rings_iff_lem_218 witt_fld) W → W ⊆ up X' witt_fld J X → n ∈ chains_2 X (polynomial_rings_iff_lem_218 Θ) (abs_lt_lem_58 X Θ J W) → n ≤ dim X' (polynomial_rings_iff_lem_218 witt_fld) W := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rintro W o s ⟨c, c1, c2⟩
      obtain ⟨v, t⟩ := c2 (Fin.last n).castSucc
      obtain ⟨f, e⟩ := log_sum_prod_exists_lem _ (m1 _ _ o.1 (h.polynomial_rings_mem_lem_128 v.1))
      obtain ⟨_, ⟨Y, ⟨⟨core_arithmetic_le_lem_1694, y2⟩, -⟩, rfl⟩, y⟩ := (convexMeasureDef_106 _ (f.image (abs_lt_lem_58 X Θ J)) (forall_mem_image.2 fun Y y =>
        h.mvpoly_poly_eq_zero_lem_12 G deriv_norm_integral_le_lem_2 y.1.1 fun w m => s (y.1.2 m).1)).2 _ v fun q m => by
          obtain ⟨a, p, b, k, l⟩ := t m
          obtain ⟨Y, y, u⟩ := e.le ⟨l, h.mem b, p, polynomial_rings_mem_lem_384 v.1 m b (matrix_linear_eq_lem_3008 k), polynomial_rings_dvd_lem_56 _⟩
          exact ⟨_, ⟨Y, y, rfl⟩, a, p, b, k, u⟩
      refine (ih Y core_arithmetic_le_lem_1694 (fun w m => s (y2 m).1) ⟨fun i => c i.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
        ⟨(c2 _).1, Subset.trans (c1.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last)) y⟩⟩).trans_lt ((val_fld_5106 Y core_arithmetic_le_lem_1694).2 W o
        ⟨fun w m => (y2 m).1, fun k => (c1 (Fin.castSucc_lt_last _)).2 ((c2 _).2.trans (h.polynomial_rings_subset_lem_32 v.1 fun w m => (y2 (k m)).2))⟩)
  refine le_antisymm (le _ W o s (polynomial_rings_le_lem_1756 _ (h.polynomial_rings_eq_lem_2318 G deriv_norm_integral_le_lem_2 o s)).1.1) ((polynomial_rings_le_lem_1756 _ (h.polynomial_rings_eq_lem_2318 G deriv_norm_integral_le_lem_2 o s)).1.2 ?_)
  obtain ⟨c, c1, c2⟩ := (val_fld_5106 W o).1.1
  refine ⟨fun i => abs_lt_lem_58 X Θ J (c i), fun i k l => ⟨mono (c1 l).1, fun t => ?_⟩, fun i =>
    ⟨h.polynomial_rings_eq_lem_2318 G deriv_norm_integral_le_lem_2 (c2 i).1 ((c2 i).2.trans s), mono (c2 i).2⟩⟩
  obtain ⟨𝒞, f, a, b⟩ := h.fin _ (c2 i).1.1
  obtain ⟨Y, y, u⟩ := (abelian_heights_eq_lem_2914 𝒞 f fun Y u => (a Y u).1).2 _ (c2 k).1 fun w m => by
    obtain ⟨p, u, -, v⟩ := h.ex (c2 k).1.1 ((c2 k).2.trans s) m
    obtain ⟨Y, y, z⟩ := (b p u.1).1 (t u)
    exact ⟨Y, y, polynomial_rings_mem_lem_384 (a Y y).1 z (s ((c2 k).2 m)).1 v⟩
  exact ((val_fld_5106 _ (c2 i).1).2 _ (c2 k).1 (c1 l)).not_ge ((val_fld_1812 _ _ u).trans_eq (a Y y).2)
end MixedShimuraBounds.T
