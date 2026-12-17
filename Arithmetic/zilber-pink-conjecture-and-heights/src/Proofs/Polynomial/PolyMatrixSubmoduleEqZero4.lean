import Proofs.Padic.PadicMatrixSubmoduleEq2
import Proofs.Matrix.MatrixSubmoduleLinearMap66
import Proofs.Matrix.MatrixSubmoduleLinearMap122
import Proofs.Matrix.MatrixTraceSubmoduleIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E.AuxNs4262
open Matrix Filter Topology IsUltrametricDist aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 Eqv)
open scoped Nat
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem aux_sym_8711 {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, aux_sym_6281⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, h_step_18726, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (aux_sym_6281 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem aux_decl_305 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (h : aux_sym_3583 n K) : ∃ a : aux_sym_3583 n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.aux_sym_8942 L K; letI := LT.la L K; haveI := LT.aux_lem_29580 L K aux_sym_5952
  obtain ⟨a, s, k⟩ := aux_sym_8711 (K := K) h
  have e : ∀ x, LieAlgebra.ad K (aux_sym_3583 n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : aux_sym_5046 n K}
abbrev aux_sym_7418 (A : aux_sym_5046 n K) (k : ℤ) : Submodule K (aux_sym_3583 n K) := Module.End.eigenspace (mulVecLin A) k
theorem aux_lem_14757 (A : aux_sym_5046 n K) (ψ : ℤ → K) : ∃ s : aux_sym_5046 n K, ∀ k, ∀ w ∈ aux_sym_7418 A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (aux_sym_3583 n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem eq_of_i_sup_lem_3 (h : ⨆ k, aux_sym_7418 A k = ⊤) {B C : aux_sym_5046 n K} (e : ∀ k, ∀ w ∈ aux_sym_7418 A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem aux_iff_lem_1556 {k : ℤ} {w : aux_sym_3583 n K} : w ∈ aux_sym_7418 A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem eq_of_i_sup_lem {h : aux_sym_3583 n K} (t : ⨆ k, aux_sym_7418 (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : aux_sym_5046 n K, aux_sym_10576 L s ∧
    ∀ k, ∀ w ∈ aux_sym_7418 (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := aux_lem_14757 (ad L K h) (u ^ ·)
  refine ⟨s, fun x => eq_of_i_sup_lem_3 t fun j z aux_sym_7331 => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 x, aux_eq_lem_10312 (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine eq_of_i_sup_lem_3 t fun i x aux_sym_4537 => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ aux_sym_7331, hs _ _ aux_sym_4537, hs (j + i), aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [aux_iff_lem_1556, aux_sym_211, aux_iff_lem_1556.1 aux_sym_7331, aux_iff_lem_1556.1 aux_sym_4537, aux_sym_8511, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem mem_of_i_sup_lem_2 (t : ⨆ k, aux_sym_7418 A k = ⊤) (k : ℕ) {b : aux_sym_3583 n K} (e : A ^ k *ᵥ b = 0) : b ∈ aux_sym_7418 A 0 := by
  obtain ⟨r, hr⟩ := aux_lem_14757 A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := eq_of_i_sup_lem_3 t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_iff_lem_1556.1 m, mulVec_smul, aux_iff_lem_1556.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [aux_iff_lem_1556, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem aux_lem_31101 (aux_sym_7933 : 0 < l) {j : ℕ} {α : aux_sym_5046 n ℚ} {A : aux_sym_5046 n ℤ} (e : aux_sym_3395 A = (l : ℚ) ^ j • α) : AuxStruct101 (aux_sym_5249 l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem aux_iff_lem_1976 (aux_sym_7933 : 0 < l) {D : AuxStruct54} {M : ℕ} {α : aux_sym_5046 D.n ℚ} : α ∈ aux_sym_3254 D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ AuxStruct101 (aux_sym_5249 l) α ∧ AuxStruct101 (aux_sym_5249 l) α' ∧ AuxStruct101 (aux_sym_5249 l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨aux_lem_29958 aux_sym_7933 i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • aux_sym_3395 C, mul_nonsing_inv α d.isUnit, aux_lem_31101 aux_sym_7933 a, aux_lem_31101 aux_sym_7933 b, aux_lem_31101 aux_sym_7933 (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (eventually_filter_eq_lem_19 b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem aux_mem_lem_1615 (aux_sym_7933 : 0 < l) {D : AuxStruct54} {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : aux_sym_3395 γ.1 ∈ aux_sym_3254 D l M := by
  obtain ⟨a, c⟩ := ((aux_lem_8125 D M).1 γ).1 h
  choose B hB using c
  refine (aux_iff_lem_1976 aux_sym_7933).2 ⟨((aux_lem_8125 D M).2 γ a).2.2, _, aux_sym_364 ℚ (of B), (aux_eq_lem_10532 γ).1, AuxStruct101.int _, AuxStruct101.int _, AuxStruct101.int _, ?_⟩
  have := congrArg (aux_sym_364 ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : aux_sym_5046 D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, aux_lem_22779, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem aux_sym_10111 {D : AuxStruct54} {M M' : ℕ} (h : M ∣ M') : D.aux_sym_5807 M' ≤ D.aux_sym_5807 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem submodule_eq_lem_59 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) {D : AuxStruct54} (h : AuxStruct65 D) {M : ℕ} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (x : aux_sym_3583 D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.aux_sym_5807 M, A = aux_sym_3395 γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := aux_sym_2926 D M M0 aux_sym_7414
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← aux_sym_6212 U, aux_sym_9003]
  intro a aux_sym_9440
  rw [h a (aux_sym_2962.MatrixSubmoduleNs20.aux_lem_21472 fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ aux_sym_4713 U := (s.ge hy).2
  rw [aux_eq_lem_3627]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [aux_sym_8218, aux_sym_9261, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((aux_sym_9003 U a).1 aux_sym_9440 z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def aux_decl_215 (D : AuxStruct54) (M : ℕ) : Submonoid (aux_sym_5046 D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ aux_sym_3254 D l M, g = aux_decl_38 ℚ_[l] α}
  one_mem' := ⟨_, aux_mem_lem_1615 (Fact.out : l.Prime).pos (one_mem _), ((PadicMatrixNs.aux_eq_lem_14678 1).trans aux_eq_lem_9070).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have aux_sym_7933 := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := (aux_iff_lem_1976 aux_sym_7933).1 m
    obtain ⟨aux_sym_3389, β', B, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := (aux_iff_lem_1976 aux_sym_7933).1 m'
    refine ⟨α * β, (aux_iff_lem_1976 aux_sym_7933).2 ⟨⟨aux_sym_10576.mul a0.1 aux_sym_3389.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul aux_sym_6691, aux_sym_5404.mul a3,
      fun i j => add_mem (aux_sym_6438 i j) (a2.mul aux_sym_9087 i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show aux_decl_38 ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (aux_sym_3389.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, aux_sym_8407, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← aux_sym_6135, aux_sym_7089, mul_add, mul_one, mul_smul_comm]

theorem aux_eq_lem_13971 {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem norm_exp_eq_lem_8 {A v v' : aux_sym_5046 n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [aux_eq_lem_13971 i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aux_eq_lem_13971 i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem aux_sym_1539 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) : auxDef_6171 := by
  have tau := aux_decl_585 aux_sym_3555 aux_sym_1247
  intro D l _ M Z aux_sym_6833 M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (aux_sym_5046 D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ aux_sym_3254 D l M, aux_sym_7106 ε (aux_sym_274 α) g) ∧
      ∀ α ∈ aux_sym_3254 D l M, aux_sym_274 α ∈ C :=
    ⟨(aux_decl_215 l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (aux_sym_580 e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (aux_sym_580 e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, aux_eq_zero_lem_1359, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, aux_sym_4533⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, aux_sym_10576 D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := PadicMatrixNs.aux_sym_10587 D l (D.aux_sym_5807 (3 * M)) (aux_sym_10111 (dvd_mul_right 3 M))
      (submodule_eq_lem_59 aux_sym_2926 aux_sym_6833 (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := aux_lem_8628 (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((aux_sym_580 e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, aux_mem_lem_1615 p0 (aux_sym_10111 (dvd_mul_left M 3) m), d'⟩
  have h_step_31817 : ∀ g, Lie.AuxNs120 D.L g → aux_sym_7106 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (aux_sym_580 e).2 d
    obtain ⟨g', i, -, n'⟩ := aux_lem_8628 (d.trans_le e1)
    refine ⟨aux_sym_4533 g a.2 d, g', aux_sym_4533 g' (aux_sym_10576.aux_decl_130 a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (aux_sym_10648 n' _).trans_lt d
  obtain ⟨h, t, aux_sym_5944, -⟩ := aux_lem_19232 D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.aux_sym_1028, aux_sym_8511, smul_mulVec, mulVec_smul, aux_sym_6513, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [aux_sym_8511]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := aux_decl_305 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := eq_of_i_sup_lem t (aux_sym_7933 (l := l))
  obtain ⟨s', aux_sym_859, hs'⟩ := eq_of_i_sup_lem t (inv_ne_zero (aux_sym_7933 (l := l)))
  have i : s * s' = 1 := eq_of_i_sup_lem_3 t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ aux_sym_7933, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have aux_sym_9569 : ∀ (s s' : aux_sym_5046 D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → aux_sym_10576 D.L s → (∀ k, ∀ w ∈ aux_sym_7418 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, aux_sym_3336, -, aux_sym_7835, aux_sym_7481, aux_sym_3308, aux_sym_1254, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (mem_of_i_sup_lem_2 t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', h_step_56152, aux_sym_1850⟩ := h_step_31817 v aux_sym_7835 aux_sym_3308
    obtain ⟨-, w', h_step_24176, aux_sym_5892⟩ := h_step_31817 w aux_sym_7481 aux_sym_1254
    refine ⟨j, aux_sym_3336, ?_⟩
    have := C.mul_mem h_step_56152 (C.mul_mem (C.mul_mem (C0 τ m) mv) h_step_24176)
    rwa [e1, mul_assoc _ w, aux_sym_5892, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_1850, one_mul] at this
  obtain ⟨j, aux_sym_3336, aux_sym_4182⟩ := aux_sym_9569 s s' _ i as hs
  obtain ⟨j', h_step_105, h_step_17551⟩ := aux_sym_9569 s' s _ i' aux_sym_859 hs'
  let V : Submodule ℚ_[l] (aux_sym_3583 D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have aux_sym_3795 : Z ∈ V := (aux_sym_5944.trans (iSup₂_le fun k aux_sym_5270 w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ aux_sym_6612 aux_decl_167 aux_sym_5270)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have aux_sym_5336 := Metric.tendsto_nhds.1 (aux_lem_2960 (aux_sym_5248 D.L ℚ_[l]) 0 0).1 ε e
  have aux_sym_5555 := Metric.tendsto_nhds.1 ((aux_sym_5248 D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (aux_sym_6612 (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually aux_sym_3795 (aux_sym_5336.and aux_sym_5555))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos aux_sym_3336 h_step_105))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := aux_sym_4533 _ (exp_lem_17 (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have aux_sym_10199 := pow_mul_pow_eq_one (j * j' * N) i
  rw [(aux_lem_987 as _).aux_eq_lem_13733 aux_sym_10199, norm_exp_eq_lem_8 nil aux_sym_10199] at m1
  have aux_sym_1112 := C.pow_mem aux_sym_4182 (j' * N)
  have aux_sym_9946 := C.pow_mem h_step_17551 (j * N)
  rw [← pow_mul, ← mul_assoc] at aux_sym_1112 aux_sym_9946
  rw [mul_comm j'] at aux_sym_9946
  have := C.mul_mem aux_sym_9946 (C.mul_mem m1 aux_sym_1112)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 aux_sym_10199, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_10199, one_mul] at this

end aux_sym_6671.E.AuxNs4262
