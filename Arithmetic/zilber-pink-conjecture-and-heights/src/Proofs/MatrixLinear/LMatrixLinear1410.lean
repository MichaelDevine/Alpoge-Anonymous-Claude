import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
open Complex Filter Topology
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y b : IsPolynomialRingsEqPred490 D.n ℝ}

variable (D y) in
def matrixLinearDef_1410 : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℂ where
  toFun := Lie.IsMvpolyPolyMvpolyLePred2 D.L y
  map_add' a b := funext fun i => by simp [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mvpoly_poly_eq_lem_10, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mvpoly_poly_eq_lem_10, mulVec_smul]; ring
theorem inj_eq_lem_396 (b : IsPolynomialRingsEqPred490 D.n ℝ) (i) : (Lie.IsMvpolyPolyMvpolyLePred2 D.L y b i).re = b i := by
  simp [Lie.IsMvpolyPolyMvpolyLePred2, mvpoly_poly_eq_lem_10]
theorem inj_eq_lem_448 : Function.Injective (Lie.IsMvpolyPolyMvpolyLePred2 D.L y) :=
  fun a b e => funext fun i => by rw [← inj_eq_lem_396 (y := y) a, e, inj_eq_lem_396]
theorem matrix_linear_mem_lem_1558 (u v : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 y *ᵥ (mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v) = mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ u) + I • mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158]
theorem matrix_linear_exists_lem_264 (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y b = Lie.IsMvpolyPolyMvpolyLePred2 D.L y b := by
  rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_mem_lem_1558, matrix_linear_mem_lem_1558, matrix_linear_eq_lem_10982 h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [mvpoly_poly_eq_lem_10]; ring) (by simp [mvpoly_poly_eq_lem_10]; ring)
theorem matrix_linear_iff_lem_650 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (ch : N.PolynomialRingsMapsNs) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨linear_recurrence_eq_lem_486, -, -, -, -, -, linear_recurrence_eq_lem_500⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • matrixLinearDef_1410 D y b := by
    rw [PolynomialRingsNs280.co, show D.pm y *ᵥ mvpoly_poly_eq_lem_10 y = 0 by rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_zero_lem_986, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • matrixLinearDef_1410 D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (matrixLinearDef_1410 D y) t b ▸ matrix_linear_exists_lem_264 h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := linear_recurrence_eq_lem_486.surjOn ((co D y h).1.ge core_arithmetic_le_lem_5742)
  obtain rfl := inj_eq_lem_448 ((((co D y h).2.2 c c1).1.symm.trans core_arithmetic_le_lem_5916).trans (map_smul (matrixLinearDef_1410 D y) t b).symm)
  exact ⟨_, x1, core_arithmetic_le_lem_5742, fun W w w' => ((linear_recurrence_eq_lem_500 _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem matrix_linear_lt_lem_212 (h : y ∈ D.X) {w : IsPolynomialRingsEqPred490 D.n ℝ} (polynomial_rings_lt_lem_158 : w ≠ 0) :
    w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos polynomial_rings_lt_lem_158
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem finrank_le_lem_46 (h : D.ArtinGaloisNs1668 U y) (a : x ∈ D.X) : D.finrankDef_12 U x ≤ D.finrankDef_12 U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨matrix_linear_mem_of_submodule_lem_232 h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := matrix_linear_lt_lem_212 h.1 z0
  have h2 := matrix_linear_lt_lem_212 a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [matrix_linear_eq_lem_10982 a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem matrix_linear_le_lem_94 (h : D.ArtinGaloisNs1668 U y) (a : x ∈ D.submoduleAbsDef U y) : D.ArtinGaloisNs1668 U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, matrix_linear_eq_lem_7480, add_mulVec]
  exact add_mem (matrix_linear_iff_lem_510 h.2.1 _ a.2 _ (submodule_iff_lem_144 c)) (h.2.2 z c)⟩
theorem matrix_linear_subset_lem_56 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) {V : MatrixLinearNs1520 D.n} (h : D.ArtinGaloisNs1668 U y) (h' : D.ArtinGaloisNs1668 V y) (l : matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 V) :
    D.submoduleAbsDef U y ⊆ D.submoduleAbsDef V y := by
  intro x a
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artinGaloisDef_50 hc co h.1 a.1
  exact ⟨a.1, (polynomial_rings_eq_lem_4406 _ (matrix_linear_iff_lem_510 h'.2.1) (matrix_linear_mem_of_submodule_lem_232 h'.2.2)).2 (l ⟨(polynomial_rings_eq_lem_4406 _ (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2)).1 a.2, mvpoly_poly_eq_lem_1986⟩)⟩

theorem matrix_linear_le_lem_2076 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (ch : N.PolynomialRingsMapsNs) : F.MatrixLinearNs2856 := by
  refine fun D U y h => ⟨fun x a => ⟨matrix_linear_le_lem_94 h a, (finrank_le_lem_46 h a.1).antisymm (finrank_le_lem_46 (matrix_linear_le_lem_94 h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 f k s => ?_⟩
  · have l : matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, core_arithmetic_le_lem_5742⟩ := matrix_linear_iff_lem_650 hc co ch h.1 univ_mem a.2
      exact ⟨(core_arithmetic_le_lem_5742 _ (matrix_linear_iff_lem_510 h'.2.1) (matrix_linear_mem_of_submodule_lem_232 h'.2.2)).1 (s ⟨x1, (core_arithmetic_le_lem_5742 _ (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (matrix_linear_subset_lem_56 hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrank_eq_lem_152 h, finrank_eq_lem_152 h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.ArtinGaloisNs1668 (V S) y ∧ S = D.submoduleAbsDef (V S) y := fun S a c =>
    have m := (linear_recurrence_eq_lem_500 S a).le c
    ⟨matrix_linear_le_lem_94 (linear_recurrence_eq_lem_486 S a) m, (linear_recurrence_eq_lem_500 S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((matrixLinearDef_666 (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((linear_recurrence_eq_lem_500 S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((linear_recurrence_eq_lem_500 S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (matrixLinearDef_666 (V S)).comap (matrixLinearDef_666 U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, core_arithmetic_le_lem_5916⟩, x1, core_arithmetic_le_lem_5742⟩ := matrix_linear_iff_lem_650 hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (matrix_linear_le_lem_2040.mem_nhds polynomial_rings_le_lem_1078) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (core_arithmetic_le_lem_5742 _ (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2)).2 b.2.1⟩
      obtain ⟨n1, polynomial_rings_not_lem_24⟩ := n S a (core_arithmetic_le_lem_5916 S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, core_arithmetic_le_lem_5916 S a c⟩),
        (core_arithmetic_le_lem_5742 _ (matrix_linear_iff_lem_510 n1.2.1) (matrix_linear_mem_of_submodule_lem_232 n1.2.2)).1 (polynomial_rings_not_lem_24.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (matrix_linear_subset_lem_56 hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end PureShimura.L
