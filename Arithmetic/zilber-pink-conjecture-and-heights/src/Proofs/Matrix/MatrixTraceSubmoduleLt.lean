import Proofs.Matrix.MatrixTraceSubmodule8

set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem aux_lem_13115 {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem eq_of_matrix_linear_map_lem_3 (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * aux_sym_4062 x).map f = Y.map f * x ∧ (aux_sym_4062 x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, aux_sym_4062, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem matrix_linear_map_iff_of_submodule_lem (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ aux_decl_461 (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (aux_sym_4062 B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (eq_of_matrix_linear_map_lem_3 f Y B).2]
    simp [Matrix.trace]
  rw [matrix_lem_138]
  exact ⟨fun h f => (matrix_eq_of_submodule_lem_2 U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_62 {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem matrix_mem_of_subalgebra_lem (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ aux_decl_461 (C : Set (Matrix ι ι ℚ)))
    (aux_sym_5944 : Z ∈ aux_decl_461 (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ aux_decl_461 (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY aux_sym_5944
  rw [aux_decl_461, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, aux_eq_lem_15563 a b⟩

theorem aux_sym_7951.aux_sym_198 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : aux_sym_7951 E J) :
    Jᵀ * aux_sym_4062 (aux_sym_3395 E) = -(aux_sym_4062 (aux_sym_3395 E) * J) ∧ (Jᵀ * aux_sym_4062 (aux_sym_3395 E)).PosDef := by
  have e : ∀ x y, aux_sym_165 E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * aux_sym_4062 (aux_sym_3395 E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, aux_sym_165]
    congr 2
  have s : (Jᵀ * aux_sym_4062 (aux_sym_3395 E))ᵀ = Jᵀ * aux_sym_4062 (aux_sym_3395 E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (aux_sym_4062 (aux_sym_3395 E))ᵀ = aux_sym_4062 (aux_sym_3395 Eᵀ) from rfl, h.aux_sym_3752, eq_of_matrix_lem_278,
    show aux_sym_4062 (-aux_sym_3395 E) = -aux_sym_4062 (aux_sym_3395 E) from map_neg aux_sym_8297 (aux_sym_3395 E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem aux_lem_16614 (J : Matrix ι ι ℝ) : J ∈ aux_decl_461 (ev J : Set (Matrix ι ι ℚ)) :=
  (matrix_linear_map_iff_of_submodule_lem (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem_of_matrix_lem_39 {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : aux_sym_4062 x ∈ aux_decl_461 U := Submodule.subset_span ⟨x, h, rfl⟩

theorem eq_of_matrix_lem_434 (J : Matrix ι ι ℝ) : aux_decl_845 J = aux_sym_6519 (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => aux_eq_lem_62 fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (eq_of_matrix_linear_map_lem_3 f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (eq_of_matrix_linear_map_lem_3 f J x).1)
  · rw [(eq_of_matrix_linear_map_lem_3 f J x).1, (eq_of_matrix_linear_map_lem_3 f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem matrix_lem_144 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (aux_sym_5331 : aux_sym_7951 E J) : matrixTraceDef_3 (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := aux_sym_5331.aux_sym_198
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * aux_sym_3395 E = aux_sym_3395 E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(eq_of_matrix_linear_map_lem_3 f _ _).1, Matrix.map_neg _ (map_neg f), (eq_of_matrix_linear_map_lem_3 f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (matrix_lem_138 (Subalgebra.toSubmodule (ev J)) _).1 (matrix_mem_of_subalgebra_lem _ (aux_lem_16614 J) (matrix_mem_of_subalgebra_lem _ (mem_of_matrix_lem_39 hy) (aux_lem_16614 J))) x h
  have e' : (aux_sym_4062 x)ᵀ * aux_sym_4062 (aux_sym_3395 E) = aux_sym_4062 (aux_sym_3395 E) * aux_sym_4062 y := (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 e).trans (aux_eq_lem_15563 _ _))
  have e2 : (aux_sym_4062 x)ᵀ * (Jᵀ * aux_sym_4062 (aux_sym_3395 E)) = -(Jᵀ * aux_sym_4062 (aux_sym_3395 E) * (J * (aux_sym_4062 y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, aux_sym_5331.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := aux_lem_13115 p2 p2.inv fun h : aux_sym_4062 x = 0 => x0 (aux_lem_5426 (h.trans aux_sym_8297.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (aux_sym_4062 x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def aux_sym_5601 : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨aux_sym_5049, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem matrix_mem_lem_8 (J : Matrix ι ι ℝ) : (aux_decl_461 (ev J : Set (Matrix ι ι ℚ))).map aux_sym_5601 ∈
    aux_sym_5497 (aux_sym_2926 J) (aux_sym_529 (aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, mem_of_matrix_lem_39 ?_, (eq_of_matrix_lem_848 _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := aux_lem_18546 y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (mem_of_matrix_lem_39 hy)), aux_sym_5049 z, ?_⟩)
    rw [eq_of_matrix_lem_848, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, matrix_mem_of_subalgebra_lem _ (aux_lem_16614 J) hx, (aux_eq_lem_1134 J x).symm⟩
  · rw [two_smul, aux_eq_lem_3650, aux_sym_1308]
    exact add_mem (one_mem _) (one_mem _)

theorem matrix_le_lem_54 (J : Matrix ι ι ℝ) {W} (h : W ∈ aux_sym_5497 (aux_sym_2926 J) (aux_sym_529 (aux_sym_5049 (2 • (1 : Matrix ι ι ℤ))))) :
    (aux_decl_461 (ev J : Set (Matrix ι ι ℚ))).map aux_sym_5601 ≤ W := by
  obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ aux_sym_5049 (aux_sym_4062 y) ∈ W :=
    ⟨((W.comap aux_sym_5601).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (aux_decl_461 (U : Set (Matrix ι ι ℚ))).map aux_sym_5601 := aux_sym_3055.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : aux_sym_529 a = _ := eq_of_matrix_lem_848 (of fun i j => a (i, j))
    exact ⟨_, mem_of_matrix_lem_39 ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (aux_sym_2416 _ ((hU y).1 hy))
      rw [aux_eq_lem_1134] at h2
      obtain rfl : Y = J * aux_sym_4062 y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (eq_of_matrix_linear_map_lem_3 f J y).1 ▸ (matrix_linear_map_iff_of_submodule_lem U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [eq_of_matrix_lem_848] at aux_sym_9490
  have := k y hy _ ((hU _).2 aux_sym_9490)
  rw [two_smul, aux_eq_lem_3650, aux_sym_1308, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : AuxNs119 := fun _ _ _ _ J aux_sym_5331 => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (aux_lem_16614 J), eq_of_matrix_lem_434 J,
  matrix_lem_144 aux_sym_5331, _, ⟨matrix_mem_lem_8 J, fun _ => matrix_le_lem_54 J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end aux_sym_2859
