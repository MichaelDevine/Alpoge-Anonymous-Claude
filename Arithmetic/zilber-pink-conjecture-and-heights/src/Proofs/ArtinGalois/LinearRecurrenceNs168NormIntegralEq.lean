import Proofs.LinearRecurrence.LinearRecurrenceNs168ComplexAnalytic6
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs408CombinatoricsGraphMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.LinearRecurrenceNs168
open Matrix Polynomial PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.B PureShimura.L
theorem norm_integral_eq_of_measurable_lem {q n : ℕ} [Fact q.Prime] {f : ℚ_[q][X]} (linear_recurrence_eq_lem_96 : f ≠ 0) (d : f.natDegree ≤ n) {μ : PadicAlgCl q} (m0 : μ ≠ 0)
    (h : aeval μ f = 0) : ∃ a : ℤ, ‖μ‖ ^ n.factorial = (q : ℝ) ^ a := by
  have i : IsIntegral ℚ_[q] μ := Algebra.IsIntegral.isIntegral μ
  have p0 := minpoly.natDegree_pos i
  obtain ⟨k, hk⟩ := Nat.dvd_factorial p0 ((natDegree_le_of_dvd (minpoly.dvd _ _ h) linear_recurrence_eq_lem_96).trans d)
  have e : ‖μ‖ = ‖(minpoly ℚ_[q] μ).coeff 0‖ ^ (1 / (minpoly ℚ_[q] μ).natDegree : ℝ) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow _ _ μ
  refine ⟨-((minpoly ℚ_[q] μ).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, e, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) p0.ne',
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero i m0), _root_.zpow_mul, _root_.zpow_natCast]

theorem artin_galois_eq_lem_2698 : IsPolyDetPrimeExistsPred := fun n L q _ x hk a ⟨f, fs, linear_recurrence_eq_lem_96⟩ => by
  classical
  let ι := algebraMap ℚ_[q] (PadicAlgCl q)
  let Φ : CoreArithmeticNs1920 n ℚ_[q] →+* CoreArithmeticNs1920 n (PadicAlgCl q) := ι.mapMatrix
  have mvpolyPolyAbsDef_78 : Function.Injective Φ := Matrix.map_injective ι.injective
  have IsIntegralExistsPred : ∀ (A : CoreArithmeticNs1920 n ℚ_[q]) (P : ℚ_[q][X]), Φ (aeval A P) = aeval (Φ A) (P.map ι) := fun A P => by
    rw [aeval_map_algebraMap]; exact (aeval_algHom_apply (Algebra.ofId ℚ_[q] (PadicAlgCl q)).mapMatrix A P).symm
  obtain ⟨s, hs⟩ : ∃ s, s = Φ x.1 := ⟨_, rfl⟩
  have a' : MatrixLinearNs2814 L s := hs ▸ B.artin_galois_eq_lem_9362 ι a
  have t : PolynomialRingsNs64 s := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (fs.map (f := ι)).squarefree (by
    rw [show s.mulVecLin = Matrix.toLinAlgEquiv' s from rfl, aeval_algHom_apply, hs, ← IsIntegralExistsPred, linear_recurrence_eq_lem_96, map_zero, map_zero])).iSup_eigenspace_eq_top
  obtain ⟨φ, h_step_hyp_38766⟩ : ∃ φ : PadicAlgCl q → ℤ, ∀ μ, φ μ = Int.log q (‖μ‖ ^ n.factorial) := ⟨_, fun _ => rfl⟩
  have witt_subspace_eq_lem_336 : 1 < q := (Fact.out : q.Prime).one_lt
  have q0 : (0 : ℝ) < q := by positivity
  have hφ : ∀ μ ∈ PolynomialRingsNs1928 s, ‖μ‖ ^ n.factorial = (q : ℝ) ^ φ μ := fun μ ⟨v, o, c⟩ => by
    obtain ⟨k, e⟩ := norm_integral_eq_of_measurable_lem (n := n) (μ := μ) x.1.charpoly_monic.ne_zero (by simp) (fun z => o (by
      rw [← one_mulVec v, ← map_one Φ, ← x.inv_mul, map_mul, ← mulVec_mulVec, ← hs, c, z, zero_smul, mulVec_zero])) ((smul_eq_zero.1 (by
      rw [← eval_map_algebraMap, ← poly_abs_eq_lem_6 c, hs, ← IsIntegralExistsPred, aeval_self_charpoly, map_zero, zero_mulVec])).resolve_right o)
    rw [h_step_hyp_38766, e, Int.log_zpow witt_subspace_eq_lem_336]
  have add : ∀ μ ∈ PolynomialRingsNs1928 s, ∀ ν ∈ PolynomialRingsNs1928 s, φ (μ * ν) = φ μ + φ ν := fun μ m ν m' => by
    rw [h_step_hyp_38766, norm_mul, mul_pow, hφ μ m, hφ ν m', ← zpow_add₀ q0.ne', Int.log_zpow witt_subspace_eq_lem_336]
  have fn : ∀ ψ : PadicAlgCl q → PadicAlgCl q, ∃ δ : CoreArithmeticNs1920 n _, ∀ μ v, s *ᵥ v = μ • v → δ *ᵥ v = ψ μ • v := fun ψ => ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (poly_abs_eq_lem_6 h (Lagrange.interpolate (polynomial_rings_eq_lem_3774 (s := s)).toFinset id ψ)).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (polynomial_rings_eq_lem_3774.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨δ, hδ⟩ := fn fun μ => φ μ
  obtain ⟨y, rfl⟩ := B.tot_deg_ne_zero_lem_2 hk (δ := δ) (matrix_linear_eq_lem_1640 t (f := matrixDef_478 L _ ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft (PadicAlgCl q) δ - LinearMap.mulRight (PadicAlgCl q) δ) ∘ₗ matrixDef_478 L (PadicAlgCl q)) fun μ v o h => matrix_linear_eq_lem_6996 t fun ν w o' h' => by
      show ad L _ (δ *ᵥ v) *ᵥ w = (δ * ad L _ v - ad L _ v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a'.matrix_linear_le_of_matrix_lem_2, h, h', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, mul_smul]), add μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, matrix_linear_eq_zero_lem_1314, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  have fx : ∀ g : Gal(PadicAlgCl q/ℚ_[q]), g ∘ y = y := fun g => by
    refine sub_eq_zero.1 (MatrixLinearNs1452.MatrixLinearNs1444.matrix_sum_eq_zero_lem_8 (det_ne_zero_lem_172 hk) ?_)
    rw [matrix_linear_eq_lem_7996, sub_eq_zero]
    refine matrix_linear_eq_lem_6996 t fun μ v _ c => ?_
    obtain ⟨v, rfl⟩ : ∃ w, v = g ∘ w := ⟨g.symm ∘ v, by ext; simp⟩
    obtain ⟨μ, rfl⟩ := g.surjective μ
    have m : ∀ (A : CoreArithmeticNs1920 n (PadicAlgCl q)) w, A.map g *ᵥ (g ∘ w) = g ∘ (A *ᵥ w) := fun A w => funext fun i =>
      (g.toRingEquiv.toRingHom.map_mulVec A w i).symm
    have sg : s.map g = s := hs ▸ Matrix.ext fun i j => g.commutes _
    have c' : s *ᵥ v = μ • v := funext fun i => g.injective (((congrFun (m s v) i).symm.trans (congrFun (sg.symm ▸ c) i)).trans (map_mul g _ _).symm)
    rw [hδ _ _ c, show ad L _ (g ∘ y) = (ad L _ y).map g from (B.matrix_sum_eq_lem_132 g.toRingEquiv.toRingHom y).symm, m, hδ _ _ c', h_step_hyp_38766, h_step_hyp_38766, E.ArtinGaloisNs2094.norm_exists_lem_102]
    ext i
    simp
  choose h hh using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[q]) (y i)).2 fun g => congrFun (fx g) i
  have e2 : ∀ (P : ℚ_[q][X]) μ v, s *ᵥ v = μ • v → Φ (aeval (ad L _ h) P) *ᵥ v = ι (P.eval (φ μ : ℚ_[q])) • v := fun P μ v c => by
    rw [IsIntegralExistsPred, show Φ (ad L _ h) = ad L _ y from (B.matrix_sum_eq_lem_132 ι h).trans (congrArg _ (funext hh)), poly_abs_eq_lem_6 (hδ μ v c), ← map_intCast ι,
      eval_map, eval₂_at_apply]
  have idealDef_180 : ∀ μ ∈ PolynomialRingsNs1928 s, φ μ ∈ (polynomial_rings_eq_lem_3774 (s := s)).toFinset.image φ := fun μ m => Finset.mem_image_of_mem φ (polynomial_rings_eq_lem_3774.mem_toFinset.2 m)
  generalize (polynomial_rings_eq_lem_3774 (s := s)).toFinset.image φ = S at idealDef_180
  have u := CombinatoricsGraphNs408.combinatorics_graph_mem_of_det_lem (det_ne_zero_lem_172 hk) (z := (q : ℚ_[q])) (Nat.cast_ne_zero.2 (by omega)) (s := S) (h := h) (mvpolyPolyAbsDef_78 (matrix_linear_eq_lem_6996 t fun μ v o c => by
    rw [e2 _ μ v c, Lagrange.eval_nodal_at_node (idealDef_180 μ ⟨v, o, c⟩), map_zero, map_zero, zero_smul, zero_mulVec]))
  have hτ : ∀ μ v, s *ᵥ v = μ • v → Φ (CombinatoricsGraphNs408.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L S (fun i => (q : ℚ_[q]) ^ ((((n + 1) ^ n).factorial : ℕ) * i)) h) *ᵥ v =
      ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) • v := fun μ v c => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · rw [CombinatoricsGraphNs408.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, e2 _ μ v c, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (idealDef_180 μ ⟨v, o, c⟩)]
  generalize CombinatoricsGraphNs408.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L S _ h = τ at u hτ
  obtain ⟨τ, rfl⟩ : IsUnit τ := let ⟨_, _, i⟩ := matrix_linear_exists_lem_590 u; .of_mul_eq_one _ i
  refine ⟨τ, u, fun η c => Units.ext (mvpolyPolyAbsDef_78 (matrix_linear_eq_lem_6996 t fun μ v _ k => ?_)), ?_⟩
  · rw [Units.val_mul, Units.val_mul, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hτ μ v k, mulVec_smul, hτ μ]
    rw [mulVec_mulVec, hs, ← map_mul, ← Units.val_mul, ← c.eq, Units.val_mul, map_mul, ← mulVec_mulVec, ← hs, k, mulVec_smul]
  choose π hπ using fun ν => fn fun μ => if μ = ν then 1 else 0
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ μ ∈ (polynomial_rings_eq_lem_3774 (s := s)).toFinset, ∑ a, ∑ b, ‖π μ a b‖) (Nat.one_lt_cast (α := ℝ).2 witt_subspace_eq_lem_336)
  have tensorPower : ∀ (A : CoreArithmeticNs1920 n (PadicAlgCl q)) μ v (k : ℕ), A *ᵥ v = μ • v → (A ^ k) *ᵥ v = μ ^ k • v := fun A μ v k c => by
    simpa using poly_abs_eq_lem_6 c (X ^ k)
  have IsMvpolyPolyCardExistsPred10 : ∀ (z : CoreArithmeticNs1920 n ℚ_[q]) (ψ : PadicAlgCl q → PadicAlgCl q), (∀ μ v, v ≠ 0 → s *ᵥ v = μ • v → Φ z *ᵥ v = ψ μ • v ∧ ‖ψ μ‖ = 1) →
      ∀ (k : ℕ) a b, ‖(z ^ k) a b‖ ≤ q ^ j := fun z ψ c k a b => by
    have : Φ (z ^ k) = ∑ μ ∈ (polynomial_rings_eq_lem_3774 (s := s)).toFinset, ψ μ ^ k • π μ := matrix_linear_eq_lem_6996 t fun μ v o e => by
      rw [map_pow, tensorPower _ _ _ k (c μ v o e).1, sum_mulVec, Finset.sum_eq_single_of_mem μ (polynomial_rings_eq_lem_3774.mem_toFinset.2 ⟨v, o, e⟩) fun ν _ d => by
        rw [smul_mulVec, hπ ν μ v e, if_neg d.symm, zero_smul, smul_zero], smul_mulVec, hπ μ μ v e, if_pos rfl, one_smul]
    rw [← norm_algebraMap' (PadicAlgCl q), show algebraMap _ _ ((z ^ k) a b) = _ from congrFun₂ this a b, Matrix.sum_apply]
    refine (norm_sum_le_of_le _ fun μ m => ?_).trans hj.le
    obtain ⟨v, o, e⟩ := polynomial_rings_eq_lem_3774.mem_toFinset.1 m
    rw [Matrix.smul_apply, norm_smul, norm_pow, (c μ v o e).2, one_pow, one_mul]
    exact (Finset.single_le_sum (f := fun b => ‖π μ a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖π μ a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  have linear_recurrence_eq_lem_486 : ∀ μ v, v ≠ 0 → s *ᵥ v = μ • v → Φ (x ^ complexAnalyticDef_6 n * τ).1 *ᵥ v = (ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ complexAnalyticDef_6 n) • v ∧
      ‖ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ complexAnalyticDef_6 n‖ = 1 := fun μ v o c => ⟨by
    rw [Units.val_mul, map_mul, ← mulVec_mulVec, hτ μ v c, mulVec_smul, Units.val_pow_eq_pow_val, map_pow, ← hs, tensorPower _ _ _ _ c, mul_smul], by
    rw [norm_mul, norm_algebraMap', norm_pow, complexAnalyticDef_6, mul_comm _ n.factorial, pow_mul, hφ μ ⟨v, o, c⟩, norm_zpow, Padic.norm_p, _root_.inv_zpow,
      ← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm (φ μ), inv_mul_cancel₀ (zpow_ne_zero _ q0.ne')]⟩
  generalize x ^ complexAnalyticDef_6 n * τ = z at linear_recurrence_eq_lem_486
  refine ⟨j, fun k a b => ⟨Units.val_pow_eq_pow_val z k ▸ IsMvpolyPolyCardExistsPred10 _ _ linear_recurrence_eq_lem_486 k a b, ?_⟩⟩
  rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine IsMvpolyPolyCardExistsPred10 _ (fun μ => (ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ complexAnalyticDef_6 n)⁻¹) (fun μ v o c => ?_) k a b
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := linear_recurrence_eq_lem_486 μ v o c
  refine ⟨(eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (linear_recurrence_eq_lem_320.trans_ne one_ne_zero))).2 ?_, by rw [norm_inv, linear_recurrence_eq_lem_320, inv_one]⟩
  rw [← mulVec_smul, ← linear_recurrence_eq_lem_500, mulVec_mulVec, ← map_mul, z.inv_mul, map_one, one_mulVec]

end PureShimuraBounds.LinearRecurrenceNs168
