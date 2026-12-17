import Proofs.Matrix.MatrixSubmoduleLinearMap88

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_5268
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_7990 Submodule
open aux_sym_2962.AuxNs4467 (aux_sym_9224 aux_mem_lem_1004 aux_decl_445 aux_sym_3501)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 aux_sym_995)
open N.A (aux_sym_6353 AuxStruct67 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_1750)
open NormedSpace (exp)
open scoped N.aux_sym_10325
section
variable {D₀ H₀ D H : AuxStruct54} {t₀ : aux_sym_5046 D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_step_36782 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : aux_sym_3583 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : aux_sym_5046 D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem aux_lem_8427 {n : ℕ} : Function.Injective (aux_sym_8218 (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem aux_lem_739 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, matrixDef_334 N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem aux_lem_23574 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, aux_sym_7755 y = (k : ℚ) • A *ᵥ aux_sym_7755 x) :
    matrixDef_334 N A := aux_iff_lem_1642.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [aux_eq_lem_6205]; simp)⟩⟩
theorem aux_sym_1369 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * aux_sym_9261 D.L ℚ * φ - q • aux_sym_9261 H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    trace_eq_lem_82, trace_eq_lem_82, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem aux_sym_1691 (A B : aux_sym_5046 D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * aux_sym_9261 D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← trace_eq_lem_82, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : aux_sym_10140 D₀ H₀ t₀ φ₀ h_step_36782 c₀ q)
section
include Y
theorem aux_sym_10140.aux_decl_444 : ∀ ω ∈ auxDef_2239 D₀, ω * (φ₀ * h_step_36782) = φ₀ * h_step_36782 * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.aux_sym_5619.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, aux_decl_76 Y.q0.ne' Y.p (aux_sym_7990.aux_sym_119 w).aux_sym_9261 (aux_sym_7990.aux_sym_119 w').aux_sym_9261 e]
theorem aux_sym_10140.aux_sym_9445 : ∃ R : ℕ, c₀ ∈ span ℝ (aux_sym_4529 D₀ t₀ R) := by
  have : c₀ ∈ aux_sym_4713 (aux_sym_6671.N.aux_sym_10325.aux_sym_6682 (aux_sym_1100 D₀ t₀)) := aux_lem_33201.2 fun f => ⟨(eq_of_matrix_lem_481 _ _).trans (congrArg aux_sym_8218 ((eq_of_matrix_linear_map_lem_13 f _ _).symm.trans (congrArg _ Y.aux_sym_2616))),
    fun a e => aux_decl_436 (aux_sym_10238 (W := ⊥) (fun a e => (aux_eq_lem_7051 _ a).trans ((congrArg aux_sym_8218 ((aux_eq_lem_3564 f c₀ a).symm.trans (congrArg _ (Y.aux_sym_3991
      ((eq_of_matrix_lem_481 _ a).trans (congrArg aux_sym_8218 e)))))).trans (funext fun i => by simp [aux_sym_8218]))) a (aux_lem_3031 e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (aux_lem_25928 (le_max_left i j) a) (aux_lem_25928 (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, aux_sym_5270, -, e⟩ := aux_le_lem_5732 (aux_lem_739 (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 aux_sym_5270.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg aux_sym_8218 e).trans
      (funext fun i => by simp [aux_sym_8218, aux_sym_7755, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : auxDef_194 D₀) (s : auxDef_194 D) (b : aux_sym_8415 D₀ D ι N X) (xl : aux_sym_1042 ι l t₀) (aux_sym_6377 : aux_sym_1042 ι π (φ₀ * h_step_36782))
include tt
theorem aux_sym_4550 (v) : aux_sym_4062 t₀ *ᵥ aux_sym_4062 (1 + t₀) *ᵥ v = aux_sym_4062 (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← aux_eq_lem_15563, mul_add, mul_one, tt, add_comm]
include b xl
theorem aux_sym_4761 {a} (h : aux_sym_8218 a ∈ aux_sym_1100 D₀ t₀) : aux_sym_4062 ι *ᵥ aux_sym_8218 a ∈ aux_sym_1100 D l := ⟨(eq_of_matrix_lem_355 xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (aux_sym_4062 · *ᵥ v) (aux_sym_1042.eq b ((aux_sym_1042.ad b a).mul (aux_sym_1042.aux_sym_62.add xl)) (aux_sym_1042.aux_sym_62.smul 0) (aux_lem_5426 (aux_sym_3042 fun u => by
    rw [aux_eq_lem_15563, ← mulVec_mulVec, ← aux_eq_lem_11692, eq_of_matrix_lem_110, Rat.cast_zero, zero_smul, zero_mulVec]; exact aux_decl_436 (h.2 _ (aux_sym_4550 tt u)))))
  simp only [aux_eq_lem_15563, ← mulVec_mulVec, ← aux_eq_lem_11692, ← eq_of_matrix_lem_481, eq_of_matrix_lem_110] at this
  rw [eq_of_matrix_lem_295, add_mulVec, aux_eq_lem_4667, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact aux_decl_436 ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem aux_eq_lem_3889 : l * l = 1 ∧ D.AuxNs199 D l := by
  have aux_sym_5243 := aux_sym_1042.eq b (xl.mul xl) .aux_sym_62 tt
  have aux_sym_2211 : aux_sym_10576 D.L l := fun x => by simpa using aux_sym_1042.aux_sym_5416 b xl .aux_sym_62 .aux_sym_62 .aux_sym_62 xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.aux_sym_208 aux_mem_lem_1004).1
  exact ⟨aux_sym_5243, aux_sym_303.2 (.of_mul_eq_one _ aux_sym_5243), rfl, aux_sym_2211, fun y => aux_decl_445 (g := aux_sym_4062 l) (aux_eq_lem_15140 aux_sym_2211) (g' := aux_sym_4062 l) (by rw [← aux_eq_lem_15563, aux_sym_5243, aux_eq_lem_4667]) m
    (Set.mem_of_eq_of_mem ((eq_of_matrix_lem_355 xl.1 _).trans (congrArg _ (Y.aux_sym_208 aux_mem_lem_1004).2)) m)⟩
include aux_sym_6377 in
theorem aux_lem_436 (aux_sym_10256 : F.aux_sym_3740) (sp : aux_sym_2902.auxDef_11408) : ∃ (H : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ matrixDef_334 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), matrixDef_334 N (φ * B) → matrixDef_334 N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (aux_sym_4062 ι *ᵥ c₀) *ᵥ aux_sym_8218 (φ *ᵥ x) = 0) ∧
    aux_sym_4062 φ *ᵥ H.y₀ = aux_sym_4062 ι *ᵥ aux_sym_4062 φ₀ *ᵥ H₀.y₀ ∧ (fun x => aux_sym_816 φ x + aux_sym_4062 ι *ᵥ c₀) '' H.X = aux_sym_4831 D (aux_sym_1372 l) := by
  have pf : φ₀ * h_step_36782 * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.aux_decl_182, Matrix.mul_one]
  have pp := aux_sym_1042.eq b (aux_sym_6377.mul aux_sym_6377) aux_sym_6377 (by rw [← Matrix.mul_assoc, pf])
  have lp := aux_sym_1042.eq b (xl.mul aux_sym_6377) aux_sym_6377 (by rw [← Matrix.mul_assoc, Y.aux_decl_330])
  have aux_sym_5151 := aux_sym_1042.aux_sym_5416 b aux_sym_6377 aux_sym_6377 (aux_sym_1042.aux_sym_62.add xl) .aux_sym_62 aux_sym_6377 (aux_sym_1042.aux_sym_62.add xl) fun x => aux_lem_5426 (aux_sym_3042 fun v => by
    simp only [one_mul, aux_eq_lem_15563, ← mulVec_mulVec, ← aux_eq_lem_11692, ← eq_of_matrix_lem_481]
    rw [aux_eq_lem_10312, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.aux_sym_9157 (aux_sym_4550 tt v) _, ← mulVec_neg, Y.aux_decl_167])
  have aux_sym_6258 : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (aux_sym_5151 u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have aux_sym_10170 : ∀ v ∈ aux_sym_4713 (LinearMap.range π.mulVecLin), ∀ a, aux_sym_4062 l *ᵥ a = a → ⁅a, v⁆ ∈ aux_sym_4713 (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (mem_of_submodule_lem_51 (fun v m a e => aux_sym_7515 (aux_sym_6258 v m a e)) v m a (aux_lem_3031 e))
  have fr : ∀ v ∈ aux_sym_4713 (LinearMap.range π.mulVecLin), aux_sym_4062 l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := linear_map_iff_lem_4.1 m
    rw [mulVec_mulVec, ← aux_eq_lem_15563, lp]
  obtain ⟨x₀, x1, aux_sym_9368, aux_sym_9616⟩ : ∃ x ∈ D.X, aux_sym_4062 l *ᵥ x = x ∧ x = aux_sym_4062 ι *ᵥ aux_sym_4062 φ₀ *ᵥ H₀.y₀ + aux_sym_4062 ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.aux_sym_208 aux_mem_lem_1004).1, (eq_of_matrix_lem_355 xl.1 _).trans (congrArg _ (Y.aux_sym_208 aux_mem_lem_1004).2), mulVec_add _ _ _⟩
  have aux_sym_7755 : aux_sym_4062 ι *ᵥ c₀ ∈ aux_sym_1100 D l := (span_le (p := (aux_sym_1100 D l).comap (aux_sym_4062 ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact aux_sym_4761 tt b xl a) Y.aux_sym_9445.choose_spec
  generalize aux_sym_4062 ι *ᵥ c₀ = c at aux_sym_9616 aux_sym_7755
  have aux_sym_9307 : D.aux_sym_5787 (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => aux_sym_6258 v m a (aux_lem_8427 ((eq_of_matrix_lem_481 _ _).symm.trans (fr _ (aux_sym_7515 k)))),
    fun v m => aux_sym_10170 _ (aux_sym_7515 m) _ aux_sym_9368⟩
  have mU : ∀ ω ∈ auxDef_2239 D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (aux_sym_6377.aux_sym_192 w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have aux_sym_1508 : D.aux_sym_1508 (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ aux_sym_9307.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.aux_sym_1508 _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.aux_sym_1508 _ from ?_) v
    rw [aux_sym_6377.aux_sym_192 w, ← mulVec_mulVec]
    refine (span_le (p := (D.aux_sym_1508 _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((aux_eq_lem_1207 Y.S.hom.1).ge (mem_top (x := h_step_36782 *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 aux_decl_194 v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (aux_sym_7990.aux_sym_119 w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := Top.AuxNs5526.aux_lem_28615 aux_sym_10256 sp aux_sym_9307 aux_sym_1508
  have aux_sym_1384 := (Top.AuxNs5526.aux_eq_lem_6078 aux_sym_5959).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (aux_sym_7081 Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.AuxNs5526.linear_map_eq_of_matrix_lem_2 aux_sym_7635)
  choose f e using fun j => aux_sym_1384.le ⟨Pi.single j 1, rfl⟩
  have e1 : aux_sym_7081 Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.AuxNs5526.aux_eq_lem_1586 aux_sym_4725 ℚ
  have m : ∀ u, aux_sym_4062 (aux_sym_7081 Φ) *ᵥ u ∈ aux_sym_4713 (LinearMap.range π.mulVecLin) := fun u => aux_sym_1384 ▸ linear_map_iff_lem_4.2 ⟨u, rfl⟩
  have aux_sym_6346 : aux_sym_4062 ι *ᵥ aux_sym_4062 φ₀ *ᵥ H₀.y₀ ∈ aux_sym_4713 (LinearMap.range π.mulVecLin) := linear_map_iff_lem_4.2 ⟨_, (eq_of_matrix_lem_355 aux_sym_6377.1 (aux_sym_4062 φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (aux_sym_4062 (φ₀ * h_step_36782)), ← aux_eq_lem_15563, pf])⟩
  have aux_sym_3129 : aux_sym_4062 (aux_sym_7081 Φ) *ᵥ H.y₀ = aux_sym_4062 ι *ᵥ aux_sym_4062 φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.AuxNs5526.aux_eq_zero_lem_700 sp aux_sym_9307 aux_sym_1508 (sub_mem aux_sym_6346 (m H.y₀))
    (aux_iff_lem_1689.2 fun v k => by
      obtain ⟨u, rfl⟩ := linear_map_iff_lem_4.1 (aux_sym_1384 ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (aux_sym_7755.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (aux_decl_436 ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← aux_sym_9616, Top.AuxNs5526.aux_eq_lem_14906, aux_sym_6145, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (aux_sym_4062 (aux_sym_7081 Φ) *ᵥ v)) *ᵥ x₀ = aux_sym_4062 (aux_sym_7081 Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [aux_sym_9616, mulVec_add, ← aux_sym_3129, exp_eq_of_matrix_lem (aux_eq_lem_15140 h v), sub_eq_zero.1 (aux_sym_2902.aux_sym_8566.aux_lem_6415 (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (aux_sym_7755.2 _ (fr _ (m v))))]
  refine ⟨H, aux_sym_7081 Φ, _, e1, aux_decl_336 inj (aux_sym_3042 fun u => ?_), aux_lem_11501 _, fun k N B d => ?_, fun x => ⟨h x, eq_of_matrix_lem_481 _ x ▸ aux_decl_436 (aux_sym_7755.2 _ (fr _ (m _)))⟩,
    aux_sym_3129, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := aux_sym_1384.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = aux_sym_7081 Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, aux_sym_5270, aux_sym_5336, d⟩ := aux_le_lem_5732 d
    refine aux_lem_23574 aux_sym_5270 aux_sym_5336 fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (aux_sym_5959 y).1 (aux_sym_1384.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [aux_sym_6671.aux_sym_7755, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := aux_sym_2787 aux_mem_lem_1004 k
    exact ⟨(ex v ▸ exp_mem_lem_9 _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) aux_sym_7755.1)⟩
  obtain ⟨v, p, rfl, k⟩ := aux_sym_2787 x1 a.1
  have aux_sym_5336 : ⁅x₀, v⁆ ∈ aux_sym_4713 (LinearMap.range π.mulVecLin) := by
    have := k _ (aux_lem_29334 (aux_eq_lem_3889 Y tt b xl).2) a.2 aux_sym_9368
    rw [← lie_skew, aux_sym_9616, lie_add, aux_sym_7755.2 v this, add_zero, ← aux_sym_3129]
    exact neg_mem (aux_sym_10170 _ (m _) _ this)
  obtain ⟨u, rfl⟩ := linear_map_iff_lem_4.1 (aux_sym_1384 ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((aux_lem_18148 D).aux_sym_5344 x₀ v).symm.trans p) ▸ neg_mem (aux_sym_10170 _ aux_sym_5336 _ aux_sym_9368) :)
  exact ⟨_, exp_mem_lem_9 u aux_mem_lem_1004, (ex u).symm⟩
end
variable {D₀ H₀ D H : AuxStruct54} {t₀ : aux_sym_5046 D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_step_36782 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : aux_sym_3583 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : aux_sym_5046 D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem matrix_injective_lem_10 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (aux_sym_4062 A).mulVec :=
  Top.AuxNs5526.matrix_injective_lem_10 (LinearMap.ker_eq_bot.2 (aux_sym_332.1 h))
theorem aux_sym_4593 (Y : aux_sym_10140 D₀ H₀ t₀ φ₀ h_step_36782 c₀ q) (tt : t₀ * t₀ = 1) (s₀ : auxDef_194 D₀) (s : auxDef_194 D) (b : aux_sym_8415 D₀ D ι N X) (xl : aux_sym_1042 ι l t₀)
    (aux_sym_6377 : aux_sym_1042 ι (φ * ψ) (φ₀ * h_step_36782)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (aux_sym_4062 ι *ᵥ c₀) *ᵥ aux_sym_8218 (φ *ᵥ x) = 0)
    (aux_sym_3129 : aux_sym_4062 φ *ᵥ H.y₀ = aux_sym_4062 ι *ᵥ aux_sym_4062 φ₀ *ᵥ H₀.y₀) (aux_sym_4418 : (fun x => aux_sym_816 φ x + aux_sym_4062 ι *ᵥ c₀) '' H.X = aux_sym_4831 D (aux_sym_1372 l)) :
    aux_sym_10140 D H l φ ψ (aux_sym_4062 ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, matrixDef_334 N' (ψ * ι * φ₀) → |(aux_sym_9261 H.L ℤ).det| ≤ X' → aux_sym_8415 H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have aux_sym_7858 : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_6377.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.aux_decl_182, Matrix.mul_one]
  have k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ := sub_eq_zero.1 (aux_lem_10768 fun u v => by
    have := trace_eq_zero_lem_9 b s₀ s (aux_sym_1042.aux_sym_62.aux_sym_60 (aux_sym_6377.smul q)) aux_sym_6377 aux_sym_6377 (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_1369 (fun x => (Y.S.hom.2.2 x).1) Y.aux_decl_182, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, aux_sym_1369 (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • aux_sym_9261 H.L ℚ * ψ = φᵀ * aux_sym_9261 D.L ℚ := by
    have := congrArg (φᵀ * ·) (aux_lem_10768 (B := 0) fun u v => (aux_sym_1691 _ _ u v).symm.trans ((trace_eq_zero_lem_9 b s₀ s .aux_sym_62 aux_sym_6377 (aux_sym_1042.aux_sym_62.aux_sym_60 aux_sym_6377) (fun x y => by
      rw [aux_sym_1691, transpose_mul, Matrix.mul_assoc h_step_36782ᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc h_step_36782, Y.aux_decl_182]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ auxDef_2239 D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← aux_sym_6377.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ auxDef_2239 D, ψ * ω * φ ∈ auxDef_2239 H := fun ω w z => aux_decl_336 inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at aux_sym_7858
  have aux_sym_755 : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, aux_sym_7858, mulVec_mulVec]
  have hg : ∀ P : aux_sym_5898 H.n, (∀ ω ∈ auxDef_2239 D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, aux_sym_6377.aux_sym_192 w, ← mulVec_mulVec, ← aux_sym_755]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have aux_sym_10091 : ∀ N' X' : ℕ, matrixDef_334 N' ι' → |(aux_sym_9261 H.L ℤ).det| ≤ X' → aux_sym_8415 H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    aux_sym_332.2 fun u v e => aux_sym_332.1 Y.S.hom.2.1 (aux_sym_332.1 b.2.1 (by rw [← aux_sym_755, ← aux_sym_755]; exact congrArg _ e)), fun x => aux_decl_336 inj (by
      rw [← Matrix.mul_assoc, aux_sym_7858, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, aux_sym_7858, aux_sym_755, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := aux_sym_4418.ge ⟨b.2.2.2.1 _ (Y.aux_sym_208 m).1, (eq_of_matrix_lem_355 xl.1 _).trans (congrArg _ (Y.aux_sym_208 m).2)⟩
      exact (matrix_injective_lem_10 (aux_sym_332.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change aux_sym_4062 ι *ᵥ _ = aux_sym_4062 φ *ᵥ aux_sym_4062 ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← aux_eq_lem_15563, ← aux_eq_lem_15563, aux_sym_7858])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have aux_sym_10146 : ∀ ω' ∈ auxDef_2239 H, ∃ ω ∈ auxDef_2239 D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := aux_sym_10091 _ _ (aux_lem_739 ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, aux_sym_7098⟩ := aux_sym_215 Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (aux_sym_7990.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((aux_sym_2308 D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := aux_sym_7098 z
      obtain ⟨α', a', a2⟩ := Y.S.aux_sym_5619.2 α a
      obtain ⟨β, a, a3⟩ := aux_eq_lem_13612 s₀ b a'
      refine ⟨_, aux_sym_13.2 (aux_sym_828 w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [aux_sym_1042.aux_sym_192 ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_755, aux_sym_755, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := aux_sym_840 w' (c2 ω (aux_sym_13.1 w))
    refine ⟨ω, aux_sym_13.1 w, (c1 ω (aux_sym_13.1 w)).trans (congrArg _ (sub_eq_zero.1 (aux_lem_361 b' (fun _ u => (aux_sym_7990.aux_sym_119 u).aux_lem_290 (aux_sym_7990.aux_sym_119 k)) (by simp)
      ((aux_lem_4078 Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((aux_sym_1042.aux_sym_192 ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (matrix_injective_lem_10 Y.S.hom.2.1 (matrix_injective_lem_10 b.2.1 (by simp only [← aux_sym_3129, e, mulVec_zero]))), fun U h => ?_⟩, aux_sym_332.2 inj, hm⟩,
    aux_sym_4418, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, aux_sym_10146⟩, q, Y.q0, k⟩, (aux_eq_lem_3889 Y tt b xl).2, Y.q0, k, p⟩, aux_sym_7858, aux_sym_10091⟩
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := aux_sym_3763 (V := U) fun w m k => aux_lem_8427 ((aux_eq_zero_lem_1310 ⟨aux_mem_lem_1004, fun x _ => h x, fun x m => mem_of_submodule_lem_51 (U := ⊤)
    (fun a _ x m => aux_sym_7515 (h a x m)) _ aux_lem_29828 _ (aux_sym_7515 m)⟩ _ (aux_sym_7515 m) (aux_eq_zero_lem_1400 k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := aux_sym_10146 ρ fun z => (aux_sym_1252 _ (-ad H.L ℚ z) (by rw [aux_eq_lem_351, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (aux_lem_3428 s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end aux_sym_6671.aux_sym_6529.aux_sym_5268
