import Proofs.MatrixLinear.MatrixLinearNs636MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs2868TensorLiouvilleExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs2740
open Matrix Complex Filter Topology PureShimura.L MatrixLinearNs636
variable {D : PolynomialRingsNs280} {e : CoreArithmeticNs1920 D.n ℝ}

theorem combinatoricsGraphDef_12 (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (h : IsSubmoduleEqZeroPred6 D e) : LinearRecurrenceNs142 e := ⟨(tensor_liouville_eq_lem D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((tensor_liouville_eq_lem D e h).2.1 (mvpoly_poly_eq_lem_10 v)).1
    rw [← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), MatrixLinearNs2868.matrix_eq_lem_2838 tensor_liouville_eq_lem h⟩
theorem IsAbsExistsPred14 (val_fld_3346 : F.PolynomialRingsNs1912) (D : PolynomialRingsNs280) : ∃ V, D.CoreArithmeticNs236 V D.y₀ ∧ D.submoduleAbsDef V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (val_fld_3346 D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, matrix_linear_mem_lem_2534⟩⟩)⟩
theorem polynomial_rings_eq_lem_3886 (el : IsAbsExistsPred82) (h : IsSubmoduleEqZeroPred6 D e) {V} (t : D.CoreArithmeticNs236 V D.y₀) (s : D.submoduleAbsDef V D.y₀ = D.X) (x) : e *ᵥ x ∈ matrixLinearDef_666 V :=
  Submodule.span_le.2 (fun y hy => matrix_linear_iff_lem_238.2 ((el D).2.2.2.2 V t s y hy).1 (matrix_linear_eq_lem_13516 hy).2.2) (h.2 x).1
theorem matrix_linear_eventually_lem_2 (h : IsSubmoduleEqZeroPred6 D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (matrixDef_478 D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem mvpolyPolySumDef (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (h : IsSubmoduleEqZeroPred6 D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : PolynomialRingsNs2040 D g) :
    mvpolyPolyMvpolyDef_106 K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * mvpolyPolyMvpolyDef_106 K g := by
  obtain ⟨e', i, -, b, -⟩ := tensor_liouville_eq_lem D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← MatrixLinearNs2868.matrix_linear_eq_lem_13270 matrix_linear_eq_lem_10350 h i, show submoduleMatrixMatrixDef_2 g = mvpolyPolyMvpolyDef_106 ℝ g from rfl, submodule_matrix_mem_lem_20] at this

theorem matrix_linear_exists_lem_600 (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (fx : ArtinGaloisStruct484) (absDef_436 : IsFinrankInjEqZeroPred) (val_fld_3346 : F.PolynomialRingsNs1912) (he : IsSubmoduleEqZeroPred6 D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.CombinatoricsGraphNs366 c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n K)
    (h1 : ∀ q ∈ U, N.MatrixLinearNs34 D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, PolynomialRingsNs2040 D g → ∀ q ∈ U, submoduleMatrixMatrixDef_2 g *ᵥ q ∈ U → submoduleMatrixMatrixDef_2 g *ᵥ c ∈ U →
      η (submoduleMatrixMatrixDef_2 g *ᵥ q) * mvpolyPolyMvpolyDef_106 K g * (η q)⁻¹ * p = η (submoduleMatrixMatrixDef_2 g *ᵥ c) * mvpolyPolyMvpolyDef_106 K g * (η c)⁻¹ * p) :
    ∃ u, N.MatrixLinearNs34 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, PolynomialRingsNs2040 D g → U ∈ 𝓝[D.X] (submoduleMatrixMatrixDef_2 g *ᵥ c) → η (submoduleMatrixMatrixDef_2 g *ᵥ c) * mvpolyPolyMvpolyDef_106 K g * (η c)⁻¹ * u * p = u * mvpolyPolyMvpolyDef_106 K g * p := by
  obtain ⟨V, t, s⟩ := IsAbsExistsPred14 val_fld_3346 D
  have h_le_hyp_6934 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have matrixDef_284 := combinatoricsGraphDef_12 matrix_linear_eq_lem_10350 he
  have IsTensorLiouvilleLePred : LinearRecurrenceNs142 p := hp ▸ matrixDef_284.map (algebraMap ℝ K)
  have G : ∀ g, PolynomialRingsNs2040 D g → mvpolyPolyMvpolyDef_106 K g * p = p * mvpolyPolyMvpolyDef_106 K g := fun g a => hp ▸ mvpolyPolySumDef tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el he K a
  have C : ∀ g, PolynomialRingsNs2040 D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * mvpolyPolyMvpolyDef_106 K g * (η q)⁻¹ * p = p * (η q' * mvpolyPolyMvpolyDef_106 K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, matrix_eq_lem_1208 (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine artin_galois_exists_of_det_lem_2 el absDef_436 fx t s matrixDef_284 (polynomial_rings_eq_lem_3886 el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (submoduleMatrixMatrixDef_2 g *ᵥ c) * mvpolyPolyMvpolyDef_106 K g * (η c)⁻¹) fun g a m =>
    ⟨core_arithmetic_eq_lem_12912 (core_arithmetic_eq_lem_12912 (h1 _ m).1 (matrix_det_eq_lem_208 (algebraMap ℚ K) (det_eq_lem_84 el a))) (det_eq_lem_222 (h1 c h_le_hyp_6934).1), C g a c h_le_hyp_6934 _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := tensor_liouville_eq_lem D
    rw [← MatrixLinearNs2868.matrix_linear_eq_lem_13270 matrix_linear_eq_lem_10350 he i, ← matrix_linear_eventually_lem_2 he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, matrixDef_284.polynomialRingsDef_124 (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [matrix_eq_lem_2850, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c h_le_hyp_6934 _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c h_le_hyp_6934 _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, ConvexMeasureGenNs.conj IsTensorLiouvilleLePred (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c h_le_hyp_6934 _ m]) ?_ (ConvexMeasureGenNs.self IsTensorLiouvilleLePred (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← submodule_matrix_mem_lem_20 (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c h_le_hyp_6934 _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def ConvexMeasureNs1758 : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def ArtinGaloisNs2240 : Ideal (ConvexMeasureNs1758 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def matrixLinearDef_970 (i : ι) : ConvexMeasureNs1758 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (ConvexMeasureNs1758 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (ArtinGaloisNs2240 𝓕)
variable {𝓕} {n : ℕ}
theorem sum_eq_lem_4 (A B : CoreArithmeticNs1920 n (ConvexMeasureNs1758 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (matrixLinearDef_970 𝓕 i).mapMatrix A = (matrixLinearDef_970 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → CoreArithmeticNs1920 n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : CoreArithmeticNs1920 n (ConvexMeasureNs1758 𝓕), ∀ i, (matrixLinearDef_970 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem convexMeasureDef_2 (A : CoreArithmeticNs1920 n (ConvexMeasureNs1758 𝓕)) : ∃ a, Tendsto (fun i => (matrixLinearDef_970 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem artin_galois_eq_of_matrix_lem (a : CoreArithmeticNs1920 n (ConvexMeasureNs1758 𝓕 ⧸ ArtinGaloisNs2240 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem matrix_iff_lem_24 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : CoreArithmeticNs1920 D.n R) : MatrixLinearNs2814 D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, matrix_sum_eq_lem_132, ← sum_eq_lem_322, abs_eq_lem_1280]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem artin_galois_iff_of_mvpoly_poly_lem_14 (A : CoreArithmeticNs1920 D.n (ConvexMeasureNs1758 𝓕)) : MatrixLinearNs2814 D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, MatrixLinearNs2814 D.L ((matrixLinearDef_970 𝓕 i).mapMatrix A) := by
  simp only [matrix_iff_lem_24, sum_eq_lem_4, eventually_all]
theorem matrix_eq_lem_1014 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : CoreArithmeticNs1920 n ℚ) :
    f.mapMatrix (mvpolyPolyMvpolyDef_106 R g) = mvpolyPolyMvpolyDef_106 S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem tendsto_eq_lem_514 {M : ι → CoreArithmeticNs1920 n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : CoreArithmeticNs1920 n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (fx : ArtinGaloisStruct484) (absDef_436 : IsFinrankInjEqZeroPred) (val_fld_3346 : F.PolynomialRingsNs1912) : IsTendstoEventuallyPred6 := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have h_le_hyp_6934 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' h_lt_hyp_1960 using fun q m => lift (tendsto_eq_lem_514 (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : CoreArithmeticNs1920 D.n (ConvexMeasureNs1758 𝓕), (∀ i, (matrixLinearDef_970 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have witt_subspace_eq_lem_336 : ∀ g, mvpolyPolyMvpolyDef_106 ℂ g = coeff_deg_sum_mem_lem D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have core_arithmetic_le_lem_4728 : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, sum_eq_lem_4]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, h_lt_hyp_1960 q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := matrix_linear_exists_lem_600 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el fx absDef_436 val_fld_3346 he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (core_arithmetic_le_lem_4728 q m), (artin_galois_iff_of_mvpoly_poly_lem_14 _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, sum_eq_lem_4]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (core_arithmetic_le_lem_4728 q m), inv_eq_right_inv (core_arithmetic_le_lem_4728 c h_le_hyp_6934), ← matrix_eq_lem_1014 (mk 𝓕)]
      simp only [← map_mul, sum_eq_lem_4]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', h_lt_hyp_1960 q m, h_lt_hyp_1960 c h_le_hyp_6934, e1, matrix_eq_lem_1014, witt_subspace_eq_lem_336, k]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := artin_galois_eq_of_matrix_lem u⁻¹
  obtain ⟨u, rfl⟩ := artin_galois_eq_of_matrix_lem u
  obtain ⟨a, ha⟩ := convexMeasureDef_2 u
  obtain ⟨b, hb⟩ := convexMeasureDef_2 v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← core_arithmetic_eq_lem_15176, ← map_mul, ← map_one (mk 𝓕).mapMatrix, sum_eq_lem_4] at v0
  rw [← map_mul, ← map_mul, sum_eq_lem_4] at core_arithmetic_eq_lem_20322
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, sum_eq_lem_4] at wittMvpolyPolyDef_84
  have v1 := (artin_galois_iff_of_mvpoly_poly_lem_14 _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  have matrix_linear_le_lem_1238 : ∀ g, PolynomialRingsNs2040 D g → U ∈ 𝓝[D.X] (submoduleMatrixMatrixDef_2 g *ᵥ c) → ∀ᶠ i in 𝓕, h (submoduleMatrixMatrixDef_2 g *ᵥ c) i * coeff_deg_sum_mem_lem D g * (h c i)⁻¹ * (matrixLinearDef_970 𝓕 i).mapMatrix u *
      e.map ofReal = (matrixLinearDef_970 𝓕 i).mapMatrix u * coeff_deg_sum_mem_lem D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (core_arithmetic_le_lem_4728 c h_le_hyp_6934), ← matrix_eq_lem_1014 (mk 𝓕)] at this
    simp only [← map_mul, sum_eq_lem_4] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), h_lt_hyp_1960 c h_le_hyp_6934, e1, matrix_eq_lem_1014, witt_subspace_eq_lem_336] using this
  refine ⟨_, ?_, (v0.and (v1.and core_arithmetic_eq_lem_20322)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, matrix_linear_le_lem_1238⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) core_arithmetic_eq_lem_20322
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds wittMvpolyPolyDef_84
  obtain ⟨V, t, s⟩ := IsAbsExistsPred14 val_fld_3346 D
  have matrixDef_284 := combinatoricsGraphDef_12 matrix_linear_eq_lem_10350 he
  have polynomial_rings_le_lem_1128 : a * e.map ofReal = e.map ofReal := (absDef_436 D V ℝ ℂ e t s matrixDef_284.id (fun x => ⟨matrixDef_284.l x, matrixDef_284.r x, polynomial_rings_eq_lem_3886 el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((matrixDef_478 D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (tendsto_eq_lem_514 (h1 c h_le_hyp_6934).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (matrix_linear_le_lem_1238 α k.1 (o x1))
      have g : mvpolyPolyMvpolyDef_106 ℂ α * e.map ofReal = e.map ofReal * mvpolyPolyMvpolyDef_106 ℂ α := mvpolyPolySumDef tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el he ℂ k.1
      show a * (e.map ofReal * mvpolyPolyMvpolyDef_106 ℂ α) = e.map ofReal * mvpolyPolyMvpolyDef_106 ℂ α * a
      rw [← g, mul_assoc, ← a2, witt_subspace_eq_lem_336, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, polynomial_rings_le_lem_1128] at a3; exact sub_left_injective a3] at ha

end PureShimura.MatrixLinearNs826.MatrixLinearNs2740
