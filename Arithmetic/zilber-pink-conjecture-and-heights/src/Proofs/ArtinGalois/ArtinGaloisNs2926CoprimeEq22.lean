import Proofs.CombinatoricsGraph.ArtinGaloisNs2926CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608
import Proofs.ArtinGalois.MatrixLinearNs1644ArtinGaloisMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)
open MatrixLinearNs806 (CoreArithmeticNs3900 artinGaloisDef_8 injDef_100 matrix_eq_lem_62 core_arithmetic_eq_of_matrix_lem_304 matrix_inj_eq_lem_12 core_arithmetic_eq_lem_19852 matrix_linear_exists_of_coprime_lem_2 matrix_zmod_iff_lem_18 matrix_iff_lem_62 matrix_linear_eq_of_matrix_lem_1010 matrix_eq_lem_186 inj_tot_deg_eq_lem)

section
variable {n p M N d d' : ℕ} {α β X Y : CoreArithmeticNs1920 n ℚ} {A B : CoreArithmeticNs1920 n ℤ} {u u' w : ℕ → CoreArithmeticNs1920 n ℤ}
theorem coprime_eq_lem_22 (h : MatrixLinearNs774 N A B) : Eqv p N (matrixMatrixDef_106 A) (matrixMatrixDef_106 B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem artin_galois_eq_lem_3206 (h : Eqv p (N * d * d') X Y) (b : matrixMatrixDef_106 B = (d : ℚ) • β) (a : matrixMatrixDef_106 A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, matrix_eq_lem_1324, matrix_eq_lem_1324, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem artin_galois_exists_lem_706 (h : Eqv p N X (matrixMatrixDef_106 A)) : ∃ k B, matrixMatrixDef_106 B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show matrixMatrixDef_106 (_ + _) = matrixMatrixDef_106 _ + matrixMatrixDef_106 _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, matrix_eq_lem_2158, matrix_eq_lem_2158]
    push_cast
    linear_combination (norm := module) -e⟩
theorem artin_galois_exists_lem_18 (c : CoreArithmeticNs3900 u') (c' : CoreArithmeticNs3900 w) (i : artinGaloisDef_8 u * artinGaloisDef_8 u' = 1) (e : artinGaloisDef_8 w * injDef_100 α = injDef_100 β * artinGaloisDef_8 u) (a : matrixMatrixDef_106 A = (d : ℚ) • α) :
    ∃ B, matrixMatrixDef_106 B = (d : ℚ) • β := (matrix_linear_exists_of_coprime_lem_2 ((c'.mul (.const A)).mul c) (by
  rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, show MatrixLinearNs806.matrixMatrixDef_106 A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem artin_galois_prop_lem_394 (c : CoreArithmeticNs3900 u) (c' : CoreArithmeticNs3900 w) (e : artinGaloisDef_8 w * injDef_100 α = injDef_100 β * artinGaloisDef_8 u) (a : matrixMatrixDef_106 A = (d : ℚ) • α) (b : matrixMatrixDef_106 B = (d : ℚ) • β) (o : 0 < N) :
    MatrixLinearNs774 N (w N * A) (B * u N) := (matrix_zmod_iff_lem_18 (c'.mul (.const A)) ((CoreArithmeticNs3900.const B).mul c)).2 (by
  rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, core_arithmetic_eq_of_matrix_lem_304, show MatrixLinearNs806.matrixMatrixDef_106 A = _ from a, show MatrixLinearNs806.matrixMatrixDef_106 B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p M N d : ℕ} {α β δ : CoreArithmeticNs1920 D.n ℚ} {u w : ℕ → CoreArithmeticNs1920 D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : IsPolynomialRingsEqPred490 D.n ℝ} {v : CoreArithmeticNs226 p}
theorem core_arithmetic_ne_zero_lem_468 (m : C.SchemesCurvesNs244 σ y y' u) : CoreArithmeticNs3900 u := (C.wf _ _ _ _ m).2.2.2.1
theorem artin_galois_ne_zero_lem_100 (m : C.SchemesCurvesNs244 σ y y' u) : ∃ u', C.SchemesCurvesNs244 σ.symm y' y u' ∧ artinGaloisDef_8 u * artinGaloisDef_8 u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((matrix_eq_lem_62 u' u).symm.trans ((matrix_inj_eq_lem_12 b).trans core_arithmetic_eq_lem_19852))⟩
theorem artin_galois_eq_lem_8370 (fn : IsZetaLseriesExistsPred2) (h : ArtinGaloisNs3002 D D d α) (m : C.SchemesCurvesNs244 σ y y' u) (m' : C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) z w) :
    ∃ β, ArtinGaloisNs3002 D D d β ∧ artinGaloisDef_8 w * injDef_100 α = injDef_100 β * artinGaloisDef_8 u ∧ z = mvpoly_poly_eq_lem_4 β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (core_arithmetic_eq_lem_25606 h).2.1 m' (show C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α⁻¹ (mvpoly_poly_eq_lem_4 α y)) y' u by
    rwa [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 h, matrix_linear_ne_zero_lem_240])
  rw [matrix_iff_lem_62 (core_arithmetic_ne_zero_lem_468 m) (core_arithmetic_ne_zero_lem_468 m')] at l
  rw [matrix_iff_lem_62 (core_arithmetic_ne_zero_lem_468 m') (core_arithmetic_ne_zero_lem_468 m)] at l'
  obtain ⟨u', a, i⟩ := artin_galois_ne_zero_lem_100 m
  obtain ⟨w', a', i'⟩ := artin_galois_ne_zero_lem_100 m'
  have r : β * β' = 1 := inj_tot_deg_eq_lem (by
    rw [matrix_linear_eq_of_matrix_lem_1010, matrix_eq_lem_186, ← mul_one (injDef_100 β'), ← i', ← mul_assoc (injDef_100 β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (artinGaloisDef_8 w), ← matrix_linear_eq_of_matrix_lem_1010,
      core_arithmetic_eq_lem_13728 h, matrix_eq_lem_186, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := complex_analytic_iff_lem_66.1 h
  exact ⟨β, complex_analytic_iff_lem_66.2 ⟨o, r, b, b', artin_galois_exists_lem_18 (core_arithmetic_ne_zero_lem_468 a) (core_arithmetic_ne_zero_lem_468 m') i l s, artin_galois_exists_lem_18 (core_arithmetic_ne_zero_lem_468 a') (core_arithmetic_ne_zero_lem_468 m) i' l' t⟩, l, e⟩
theorem artin_galois_prop_lem_334 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d β) (c : CoreArithmeticNs3900 u) (c' : CoreArithmeticNs3900 w) (e : artinGaloisDef_8 w * injDef_100 α = injDef_100 β * artinGaloisDef_8 u) (o : 0 < N) :
    Eqv p N (β * matrixMatrixDef_106 (u (N * d * d)) * α⁻¹) (matrixMatrixDef_106 (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := complex_analytic_iff_lem_66.1 h
  obtain ⟨B, b⟩ := (complex_analytic_iff_lem_66.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := artin_galois_eq_lem_3206 (coprime_eq_lem_22 (p := p) (artin_galois_prop_lem_394 c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (matrix_eq_lem_350.trans (smul_inv_smul₀ n _).symm) a'
  rw [matrix_eq_lem_1324, matrix_eq_lem_1324, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, core_arithmetic_eq_lem_13728 h, mul_one] at this
  exact tensor_liouville_eq_lem_148 (tensor_liouville_eq_lem_122 (coprime_eq_lem_22 (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem abs_eq_lem_482 (hp : p.Prime) (h : ArtinGaloisNs3002 D D d α) {k : ℕ} {A} (a : matrixMatrixDef_106 A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, ArtinGaloisNs3002 D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 h
  have e := congrArg det (L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), complex_analytic_iff_lem_66.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [matrix_eq_lem_2158, a, smul_smul]; congr 1; push_cast; ring
  · rw [matrix_eq_lem_2158, show matrixMatrixDef_106 A.adjugate = (matrixMatrixDef_106 A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem artin_galois_eq_lem_6298 {S : Subring ℂ} (h : ArtinGaloisNs3002 D D d α) : MatrixLinearNs36 S ((d : ℂ) • coeff_deg_sum_mem_lem α) := fun i j => by
  obtain ⟨A, e⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem artin_galois_prop_of_prime_coprime_lem_2 (hp : p.Prime) (v : CoreArithmeticNs226 p) (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d β) (k : ArtinGaloisNs3002 D D p δ) {A}
    (e : Eqv p M (α * δ * β) (matrixMatrixDef_106 A)) : ArtinGaloisNs3002 D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := artin_galois_exists_lem_706 e
  obtain ⟨j, b⟩ := abs_eq_lem_482 hp (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 h k) h') a
  have r : ∀ {α β δ}, ArtinGaloisNs3002 D D d α → ArtinGaloisNs3002 D D d β → ArtinGaloisNs3002 D D p δ → MatrixLinearNs36 v.V.toSubring ((p : ℂ) • coeff_deg_sum_mem_lem (α * δ * β)) := fun h h' k => by
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((combinatorics_graph_eq_of_prime_coprime_lem hp c h).mul (artin_galois_eq_lem_6298 k)).mul (combinatorics_graph_eq_of_prime_coprime_lem hp c h')).le prime_val_exists_lem_2
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 b
  exact complex_analytic_iff_lem_66.2 ⟨hp.pos, h1, h2, h3, core_arithmetic_eq_of_coprime_lem hp b (r h h' k), core_arithmetic_eq_of_coprime_lem hp (core_arithmetic_eq_lem_25606 b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (core_arithmetic_eq_lem_25606 h') (core_arithmetic_eq_lem_25606 h) (core_arithmetic_eq_lem_25606 k))⟩
open IntermediateField in
theorem polynomial_rings_exists_lem (matrix_linear_le_lem_842 : CombinatoricsGraphNs520) (K : CoreArithmeticNs2402) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    ComplexAnalyticNs6 fun p v => ∀ σ, IsCoeffExistsPred14 v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_5428 (ℚ⟮ζ⟯ ⊔ K) inferInstance) (prime_eq_lem_224 (matrix_linear_le_lem_842.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644}
theorem prod_ne_zero_lem_6 (m : T.MatrixLinearNs1644) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.core_arithmetic_eq_lem_19028 x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem prodDef_104 (is : Is o 1 C M m) {x x'} (h : MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.prodDef_104
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := prod_ne_zero_lem_6 m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', matrix_linear_ne_zero_lem_240, matrix_linear_ne_zero_lem_240, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem combinatorics_graph_exists_lem_32 (o : ArtinGaloisNs300 T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem abelian_heights_le_lem_94 : IsConvexMeasureEqPred46 := fun _ fn cn ex matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 D C M T o m M0 LinearRecurrenceNs110 is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 D C c M (matrix_linear_iff_lem_120 D c 𝔱 b).1 M0 LinearRecurrenceNs110
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (polynomial_rings_exists_lem matrix_linear_le_lem_842 K f (C.base M M0 LinearRecurrenceNs110).2) (combinatorics_graph_lt_lem_456 M)) (core_arithmetic_eq_lem_14050 r.1.2 (cn D c 𝔱 M b M0 LinearRecurrenceNs110)))
    fun p v hp ⟨⟨fx, matrix_linear_mem_of_mvpoly_poly_lem_134⟩, rc, hh⟩ δ η x d ty e mvpoly_poly_tot_deg_exists_lem_18 co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 LinearRecurrenceNs110 (fx σ s).1
  obtain ⟨z, w, submodule_eq_lem_196, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := artin_galois_eq_lem_8370 fn h mu submodule_eq_lem_196
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' matrix_linear_mem_of_mvpoly_poly_lem_134 hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_122 (artin_galois_eq_lem_3206 q (complex_analytic_iff_lem_66.1 h').2.2.2.2.1.choose_spec (complex_analytic_iff_lem_66.1 h).2.2.2.2.2.choose_spec)
    (artin_galois_prop_lem_334 h h' (core_arithmetic_ne_zero_lem_468 mu) (core_arithmetic_ne_zero_lem_468 submodule_eq_lem_196) l M0)) (coprime_eq_lem_22 g)
  obtain ⟨t, ht⟩ := prodDef_104 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ submodule_eq_lem_196 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, combinatorics_graph_exists_lem_32]
    exact ⟨artin_galois_prop_of_prime_coprime_lem_2 hp v co h' (core_arithmetic_eq_lem_25606 h) (hh _ ty).1.1 q, matrix_eq_lem_350 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one]⟩
  · have := m.artin_galois_eq_lem_9266 mvpoly_poly_tot_deg_exists_lem_18 (T.ρ η⁻¹ (m.z i))
    rwa [← T.matrix_linear_eq_lem_3452 η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
