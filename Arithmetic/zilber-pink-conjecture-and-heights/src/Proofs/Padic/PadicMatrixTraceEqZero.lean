import Proofs.Padic.PadicPolyMatrix10

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E.AuxNs4262 aux_sym_6671.Z.AuxNs34
open aux_sym_6671.E (aux_sym_3254 aux_sym_7106 aux_sym_274)
open aux_sym_6671.aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open aux_sym_6671.H (aux_sym_192)
open aux_sym_6671.W (auxDef_194)
variable {n l M N : ℕ} {D : AuxStruct54} {α β : aux_sym_5046 D.n ℚ}

theorem aux_lem_13115 {H H' a : aux_sym_5046 n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : aux_sym_5046 n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have aux_sym_7635 : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have aux_sym_4725 : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), aux_sym_4725, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← aux_sym_4725, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem eq_zero_of_trace_submodule_lem_2 (S : Submonoid (aux_sym_5046 D.n ℚ)) (i : ∀ α ∈ S, D.AuxNs199 D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (aux_sym_5046 D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (aux_sym_5046 D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (aux_sym_5046 D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (aux_sym_5046 D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (det_ne_zero_lem_7 (R := ℚ) D.mem).isUnit
  have m' : (aux_sym_9261 D.L ℚ)⁻¹ * αᵀ * aux_sym_9261 D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (aux_sym_9261 D.L ℚ)⁻¹ * aᵀ * aux_sym_9261 D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, aux_eq_lem_16247 (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (det_lem_54 (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (aux_sym_5046 D.n ℝ), (∀ a ∈ A, aux_decl_38 ℝ a ∈ A') ∧ ∀ b ∈ A', (aux_decl_38 ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (aux_decl_38 ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (aux_decl_38 ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (aux_decl_38 ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : aux_sym_2332 D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [aux_eq_lem_15803]
    exact (aux_lem_31391 (U := ⊤) (W := A'.toSubmodule.comap (aux_sym_5248 D.L ℝ))).2 (fun x _ => show aux_sym_5248 D.L ℝ (aux_sym_8218 x) ∈ A' by
      rw [← aux_eq_lem_15803, aux_eq_lem_11692]; exact a1 _ ((hA _).2 (s x))) aux_lem_29828) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have aux_sym_5336 := congrArg (aux_decl_38 ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, aux_eq_lem_6327] at e1
  rw [map_mul, map_one, aux_eq_lem_6327] at aux_sym_5336
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((aux_lem_13115 (H := -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L D.y₀))
    (H' := -(aux_sym_2332 D.L D.y₀ * aux_decl_38 ℝ (aux_sym_9261 D.L ℚ)⁻¹)) (a := aux_decl_38 ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (aux_sym_2332 D.L D.y₀), aux_eq_lem_5418 D.mem.1, one_mul, aux_sym_5336]) ?_).trans (map_zero (aux_decl_38 ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem aux_lem_33483 (h : α ∈ aux_sym_3254 D l M) : D.AuxNs199 D α := aux_lem_32542 h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem aux_lem_16902 (h : α ∈ aux_sym_3254 D l M) (h' : β ∈ aux_sym_3254 D l M) : α * β ∈ aux_sym_3254 D l M := by
  obtain ⟨γ, m, e⟩ := (aux_decl_215 l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (aux_decl_38 ℚ_[l]) α β).trans e)]
theorem aux_lem_4306 (h : α ∈ aux_sym_3254 D l M) : AuxStruct101 (aux_sym_5249 l) α := let ⟨_, _, _, _, a, _⟩ := (aux_iff_lem_1976 (Fact.out : l.Prime).pos).1 h; a
theorem aux_lem_7243 (h : α ∈ aux_sym_3254 D l M) : α⁻¹ ∈ aux_sym_3254 D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (aux_iff_lem_1976 (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (aux_iff_lem_1976 (Fact.out : l.Prime).pos).2 ⟨(aux_lem_29732 (aux_lem_33483 h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem eq_of_norm_lem_4 {A : aux_sym_5046 n ℚ} (h : AuxStruct101 (aux_sym_5249 l) A) {c : ℚ} (m : c ∈ aux_sym_5249 l) (d : ‖(c : ℚ_[l])‖ * ‖aux_decl_38 ℚ_[l] A‖ ≤ 1) : ∃ B, aux_sym_3395 B = c • A := by
  choose B hB using fun i j => eq_of_norm_lem_14 (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((aux_sym_10707 (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem aux_lem_26672 (c : M.Coprime l) (h : α ∈ aux_sym_3254 D l M) {j : ℕ} (d : ‖aux_decl_38 ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.aux_sym_5807 (M * l ^ j), aux_sym_5088 γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (aux_iff_lem_1976 (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := eq_of_norm_lem_4 b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos aux_sym_6612 j)).2 d)
  exact aux_lem_24660 (aux_lem_33483 h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem of_norm_lem_37 {A : Set (aux_sym_5046 D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ aux_sym_3254 D l M ∧ ‖aux_decl_38 ℚ_[l] α‖ ≤ R) : AuxNs1071 (l := l) A := by
  obtain ⟨j, a, b⟩ := ((aux_decl_442 (l := l) R one_pos).and (aux_decl_442 (l := l) (‖aux_decl_38 ℚ_[l] (aux_sym_9261 D.L ℚ)⁻¹‖ * R * ‖aux_decl_38 ℚ_[l] (aux_sym_9261 D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : aux_sym_5046 D.n ℚ} {R : ℝ}, AuxStruct101 (aux_sym_5249 l) A → ‖aux_decl_38 ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, aux_sym_3395 B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => eq_of_norm_lem_4 p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (aux_lem_4306 u) r a
  obtain ⟨B', hB'⟩ := k (aux_lem_4306 (aux_lem_7243 u)) (by
    rw [inv_eq_left_inv (A := α) (B := (aux_sym_9261 D.L ℚ)⁻¹ * αᵀ * aux_sym_9261 D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, aux_eq_lem_16247 (aux_lem_33483 u), nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit]), map_mul, map_mul]
    have aux_sym_7579 := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((aux_sym_10707 aux_sym_7579).2 fun i j => (aux_sym_10707 aux_sym_7579).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (det_lem_54 (aux_lem_33483 u)).ne_zero, B, B', hB, hB'⟩

theorem mem_of_coprime_lem_2 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (ta : primeCoprimeDef_5) (bu : matrixTraceSubmoduleDef) (id : auxDef_9569) (s : auxDef_194 D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (aux_sym_7414 : 3 ∣ M * l ^ j) {𝒲} (cl : aux_sym_2902.aux_sym_995 D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (aux_sym_10766 : 𝒲 ≠ D.X) :
    AuxNs1071 (l := l) {α ∈ aux_sym_3254 D l M | aux_sym_192 D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have aux_sym_3759 : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.aux_sym_5807 (M * l ^ j), aux_sym_5088 γ ∈ aux_sym_3254 D l M ∧ aux_sym_192 D (aux_sym_5088 γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨aux_mem_lem_1615 p0 (aux_sym_2902.aux_sym_10111 (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, aux_eq_lem_7574 γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (aux_sym_5046 D.n ℚ), ∀ α, α ∈ S ↔ α ∈ aux_sym_3254 D l M ∧ aux_sym_192 D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ aux_sym_3254 D l M | aux_sym_192 D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨aux_lem_16902 a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (aux_lem_29333 _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem aux_eq_lem_9070.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := submodule_eq_lem_59 aux_sym_2926 (aux_sym_6833 s) aux_sym_3759 aux_sym_7414
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (aux_decl_38 ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (eq_zero_of_trace_submodule_lem_2 S (fun α m => aux_lem_33483 ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (aux_sym_5046 D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖aux_decl_38 ℚ_[l] α - g‖ < ε) ∧
        aux_decl_38 ℚ_[l] α ∈ C := ⟨(S.map (aux_decl_38 ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, aux_sym_4533⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, aux_sym_10576 D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.PadicMatrixNs.aux_sym_10587 D l _ (aux_sym_2902.aux_sym_10111 aux_sym_7414) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := aux_lem_8628 (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((aux_sym_580 e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (aux_sym_580 e').2 d'⟩
    have h_step_31817 : ∀ g, Lie.AuxNs120 D.L g → aux_sym_7106 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (aux_sym_580 e).2 d
      obtain ⟨g', i, -, n'⟩ := aux_lem_8628 (d.trans_le e1)
      refine ⟨aux_sym_4533 g a.2 d, g', aux_sym_4533 g' (aux_sym_10576.aux_decl_130 a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (aux_sym_10648 n' _).trans_lt d
    have h_step_24263 := aux_lem_33483 ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, aux_sym_5432, t, h_step_47035, fx, aux_sym_1197, aux_sym_10199, cm, eq, hR⟩ := aux_decl_456 D.mem (g := aux_decl_38 ℚ_[l] α) (g' := aux_decl_38 ℚ_[l] α⁻¹)
      (of_ring_hom_lem_115 _ h_step_24263.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (det_lem_54 h_step_24263), map_one])
    obtain ⟨ν, h_step_5294, h_step_7358⟩ := aux_sym_9374 (isCompact_closedBall (0 : aux_sym_5046 D.n ℚ_[l]) R) aux_sym_10199 fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 h_step_7358 ε e).exists
    have aux_sym_5277 := h_step_5294 i
    generalize ν i = ν at hi aux_sym_5277
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (aux_sym_4533 _ (aux_lem_987 aux_sym_1197 ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 aux_sym_10199), mul_one] at this
    obtain ⟨a, sq, ha⟩ := aux_decl_305 (K := ℚ_[l]) D.mem h
    obtain ⟨τ, h_step_54365, J, v, w, aux_sym_9461, el, aux_sym_7835, aux_sym_7481, aux_sym_3308, aux_sym_1254, e2, aux_sym_4323⟩ := ta D l M (σ ^ ν) a M0 c ⟨h_step_47035.1.pow ν, aux_lem_987 h_step_47035.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi aux_sym_5277 m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (mem_of_i_sup_lem_2 t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨aux_sym_5343, v', h_step_56152, aux_sym_1850, -⟩ := h_step_31817 v aux_sym_7835 aux_sym_3308
    obtain ⟨aux_sym_4542, w', -, aux_sym_5892, aux_sym_9502⟩ := h_step_31817 w aux_sym_7481 aux_sym_1254
    have aux_sym_7858 : aux_decl_38 ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, aux_sym_1850, mul_one]; rfl
    have q0 : 0 < ‖aux_decl_38 ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, aux_sym_1920, d⟩ := (hC _).1 (aux_sym_7858 ▸ C.mul_mem (C.mul_mem aux_sym_5343 (C.mul_mem (C.pow_mem m1 J) aux_sym_4542)) h_step_56152 : aux_decl_38 ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (aux_sym_6612 (l := l)) j) q0)
    have aux_sym_7526 := det_lem_54 (aux_lem_33483 h_step_54365)
    obtain ⟨γ, g, aux_sym_755⟩ := aux_lem_26672 c (aux_lem_16902 ((hS β).1 aux_sym_1920).1 (aux_lem_7243 h_step_54365)) (j := j) (by
      rw [show aux_decl_38 ℚ_[l] (β * τ⁻¹) - 1 = (aux_decl_38 ℚ_[l] β - aux_decl_38 ℚ_[l] τ) * aux_decl_38 ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ aux_sym_7526, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, aux_sym_2837, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => aux_sym_10766 (id D _ 𝒲 τ s aux_sym_3759 aux_sym_7414 cl ne (aux_lem_33483 h_step_54365) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 aux_sym_1920).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β aux_sym_7526, ← aux_sym_755, aux_lem_29333, aux_eq_lem_7574, aux_sym_2902.aux_sym_3653]; rfl⟩)))
    have aux_sym_6595 : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * aux_decl_38 ℚ_[l] x * v) hr
      simp only [map_pow, map_one, aux_sym_7858, aux_eq_lem_13971 aux_sym_1850 (mul_eq_one_comm.1 aux_sym_1850), (Commute.pow_left aux_sym_4323 J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 aux_sym_1850, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_1850, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r aux_sym_5892)
    refine aux_lem_10748 (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, aux_sym_6595, ← pow_mul, ← pow_mul]
    refine (aux_sym_1545 ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact aux_decl_242
    | succ r ih => rw [pow_succ]; exact (aux_sym_10648 aux_sym_9502 _).trans ih)
  exact of_norm_lem_37 (R := max R 0) fun α m => ⟨m.1, (aux_sym_10707 (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem aux_lem_13919 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (ta : primeCoprimeDef_5) (bu : matrixTraceSubmoduleDef) (id : auxDef_9569) : auxDef_11807 := fun D l _ M ε s aux_sym_7414 c d _ j 𝒲 cl ne aux_sym_10766 =>
  (mem_of_coprime_lem_2 aux_sym_2926 ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne aux_sym_10766).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end aux_sym_6671.aux_sym_2639.aux_sym_8648
