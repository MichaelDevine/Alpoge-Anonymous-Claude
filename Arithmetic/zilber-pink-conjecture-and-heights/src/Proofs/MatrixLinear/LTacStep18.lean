import Proofs.MatrixLinear.LMatrixLinearSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {N V Q : Submodule K (IsPolynomialRingsEqPred490 n K)} {z : IsPolynomialRingsEqPred490 n K}

theorem tac_step_18 : IsSubmoduleAbsSubmoduleExistsPred2 L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem tac_step_2 (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] V, ad L K x *ᵥ v ∈ (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k + 1] V :=
  tac_step_18.1 (Function.iterate_succ_apply' _ k V).ge
theorem matrix_linear_mem_lem_1502 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] V, ad L K z *ᵥ v ∈ (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (tac_step_18 (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (matrix_linear_eq_lem_128 z x w)).mpr (add_mem (tac_step_2 k _ (h x a) w b) (tac_step_2 k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem mono_eq_lem_20 (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => tac_step_18.2 fun x a v b => tac_step_18.1 le_rfl x a v (l b)) (tac_step_18.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem matrix_linear_eq_lem_12494 (φ : R →ₗ[K] K) (A : CoreArithmeticNs1920 n K) (w : IsPolynomialRingsEqPred490 n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem submodule_matrix_mem_lem (x : IsPolynomialRingsEqPred490 n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem witt_subspace_mem_lem_272 {y : IsPolynomialRingsEqPred490 n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (IsPolynomialRingsEqPred490 n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
include matrix_eq_zero_lem_168
theorem matrix_linear_prop_lem_1802 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (submodule_matrix_mem_lem z)).mp (matrix_linear_prop_of_submodule_lem_30 _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (IsPolynomialRingsEqPred490 n K)))).map (matrixDef_478 L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, matrix_linear_eq_lem_4996 _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, submodule_matrix_mem_lem]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_eq_lem_13744 matrix_eq_zero_lem_168 y
  rw [← abelianHeightsDef_260]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((matrix_linear_eq_lem_2948 _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← matrix_linear_eq_lem_12494, show matrix_linear_mem_lem_2370 L R = (matrix_linear_mem_lem_2370 L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [matrix_eq_lem_1910, neg_mem_iff, ← matrix_linear_eq_lem_12494, ← submodule_matrix_mem_lem, matrix_eq_lem_1910, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (det_ne_zero_lem_14 (R := R) matrix_eq_zero_lem_168).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((complexAnalyticDef_38 _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((matrix_linear_eq_lem_2948 u v).trans (matrix_linear_eq_lem_12614 v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact witt_subspace_mem_lem_272 (neg_mem v1) φ

theorem matrix_linear_eq_lem_1496 {m : ℕ} (e : (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : IsPolynomialRingsEqPred490 n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := K) matrix_eq_zero_lem_168
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (IsPolynomialRingsEqPred490 n K), (∀ k : ℕ, G (k + 1) = (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] N) :=
    ⟨fun j => if 0 < j then (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[(j - 1).toNat] N else o ((IsSubmoduleAbsSubmoduleExistsPred2 L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have coreArithmeticDef_2204 : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have artin_galois_eq_lem_10278 : ∀ k : ℕ, G (k + 1 + 1) = (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k + 1] N := fun k => g1 (k + 1)
  have artin_galois_eq_lem_1364 : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(artin_galois_eq_lem_10278 k).trans ((congrArg o (g2 (k + 1))).trans (polynomial_rings_le_lem_1078 _)).symm, artin_galois_eq_lem_1364.trans ((congrArg o (g2 0)).trans (polynomial_rings_le_lem_1078 _)).symm,
      (coreArithmeticDef_2204 k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have matrix_linear_eq_lem_6810 := mono_eq_lem_20 fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [artin_galois_eq_lem_10278, g1]
      exact matrix_linear_eq_lem_6810 k.le_succ
    · rw [artin_galois_eq_lem_1364, g2]
      exact fun z a => (matrix_linear_le_lem_2040 _ z).2 fun x b => h x b z a
    · rw [coreArithmeticDef_2204, g2]
      exact fun z a => (matrix_linear_le_lem_2040 _ z).2 fun x b => (matrix_linear_le_lem_2040 _ z).1 a x (matrix_linear_eq_lem_6810 k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [artin_galois_eq_lem_10278, g1]
      exact tac_step_2 k x a
    · rw [artin_galois_eq_lem_1364, g2]
      exact fun z b => matrix_eq_lem_1910 x z ▸ neg_mem (h' z ((matrix_linear_le_lem_2040 _ z).1 b) x a)
    · rw [coreArithmeticDef_2204, g2]
      exact fun z b => (matrix_linear_le_lem_2040 _ _).2 fun v c => neg_eq_zero.1 ((matrix_eq_lem_1636 x v z).symm.trans ((matrix_linear_le_lem_2040 _ z).1 b _ (tac_step_2 k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [matrix_eq_lem_1910, neg_mem_iff]
      refine (tac_step_18 (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910, neg_mem_iff, eq_sub_of_add_eq (matrix_linear_eq_lem_128 x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (matrix_linear_le_lem_2040 _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := matrix_linear_exists_of_submodule_lem_40 matrix_eq_zero_lem_168 G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact matrix_eq_lem_1910 x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, matrix_linear_le_lem_2040]
    intro u v
    rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_eq_lem_1910, neg_dotProduct, neg_eq_zero]
    exact (matrix_linear_le_lem_2040 _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((matrix_linear_le_lem_2040 _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit matrix_eq_zero_lem_168
theorem matrix_linear_eq_lem_8138 : Lie.MatrixLinearNs1244 := by
  rintro n L K _ _ ⟨J, matrix_eq_zero_lem_168⟩ U s - u
  obtain ⟨N, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩, IsMatrixLinearLePred76⟩ := (wellFounded_gt (α := Submodule K (IsPolynomialRingsEqPred490 n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.MatrixLinearNs34 L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
  obtain ⟨m, e⟩ := matrix_linear_exists_of_submodule_lem_30 polynomial_rings_not_lem_24 convexMeasureDef_106
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := K) matrix_eq_zero_lem_168
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := submodule_iff_lem_80 L N
  have l1 : N ≤ Q := fun x a => (core_arithmetic_exists_lem_182 x).2 (polynomial_rings_not_lem_24 x a)
  have sqrtNormIntegralDef : N ≤ o Q := fun x a => (matrix_linear_le_lem_2040 _ x).2 fun z b => (matrix_linear_eq_lem_12614 _ _).trans (matrix_linear_eq_zero_of_submodule_lem_50 (fun k => (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact matrix_linear_mem_lem_1502 ((core_arithmetic_exists_lem_182 z).1 b) (fun _ _ => Submodule.mem_top) _ _ (tac_step_2 k x a v c))
  have core_arithmetic_le_lem_1308 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (matrix_linear_le_lem_2040 _ _).2 fun w c =>
    neg_eq_zero.1 ((matrix_eq_lem_1636 z w x).symm.trans ((matrix_linear_le_lem_2040 _ x).1 b _ (witt_subspace_eq_lem_336 z a w c)))
  have core_arithmetic_le_lem_2090 : Q ⊓ o Q = N := ((le_inf l1 sqrtNormIntegralDef).eq_of_not_lt (IsMatrixLinearLePred76 _ ⟨n1.trans (le_inf l1 sqrtNormIntegralDef), fun x a z b =>
    ⟨witt_subspace_eq_lem_336 x a.1 z b.1, core_arithmetic_le_lem_1308 x a.1 z b.2⟩, fun x a => matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 ((core_arithmetic_exists_lem_182 x).1 a.1) fun w c => (matrix_linear_le_lem_2040 _ x).1 a.2 w ((core_arithmetic_exists_lem_182 w).2 c),
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (IsPolynomialRingsEqPred490 n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have linear_recurrence_eq_lem_486 := k Q fun z c => (core_arithmetic_exists_lem_182 _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (polynomial_rings_le_lem_1608 g a b).ge t
        exact (polynomial_rings_le_lem_1608 g a b).le ⟨_, (core_arithmetic_exists_lem_182 z).1 c x' t', MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a.2 z x'⟩
      rw [Submodule.map_inf _ i, linear_recurrence_eq_lem_486, k _ fun x c => (matrix_linear_le_lem_2040 _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := linear_recurrence_eq_lem_486.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, MatrixLinearNs2814.matrix_linear_mem_lem_2370 a.2 e']
      exact (matrix_linear_le_lem_2040 _ x).1 c z' t'⟩)).symm
  have core_arithmetic_le_lem_6338 : ∀ k, (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => core_arithmetic_le_lem_2090.le ⟨(core_arithmetic_exists_lem_182 v).2 fun x b => matrix_eq_lem_1910 v x ▸ neg_mem (c (tac_step_2 k x b v a)),
        mono_eq_lem_20 (fun x b => core_arithmetic_le_lem_1308 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := matrix_linear_eq_lem_1496 matrix_eq_zero_lem_168 (e N) (fun x a z b => (matrix_linear_le_lem_2040 _ z).1 (sqrtNormIntegralDef b) x (l1 a)) fun z c =>
    (core_arithmetic_exists_lem_182 z).1 ((polynomial_rings_le_lem_1078 Q).le ((matrix_linear_le_lem_2040 _ z).2 fun x a => c x (core_arithmetic_le_lem_6338 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ polynomial_rings_le_lem_1608 g a b⟩

end PureShimura.L
