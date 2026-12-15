import Proofs.ArtinGalois.MatrixLinearNs1876CoeffDegSum
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.ZMatrixCardAbs
import Proofs.CombinatoricsGraph.TMatrixAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
open MatrixLinearNs790 (matrixMatrixDef_106)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {n : ℕ} {U V W : MatrixLinearNs1520 n} {X Y : ℕ}
theorem submodule_abs_mem_of_card_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (l : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 3 submoduleAbsDef_18, ∀ (W : MatrixLinearNs1520 n) X, CutOutInWeight W X → MatrixLinearNs1724 W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (Fin n) submoduleAbsDef_18 abs_lt_lem_418 (by simpa)
  refine ⟨c, PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : CoreArithmeticNs1920 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (submoduleDef_248 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixLinearNs790.core_arithmetic_eq_of_tendsto_lem _ from fun _ => MatrixLinearNs790.Z.matrix_linear_eq_zero_of_submodule_matrix_lem_6 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (matrixMatrixDef_106 z) (submoduleDef_248 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem artin_galois_eq_lem_4256 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (l : n ≤ submoduleAbsDef_18) : ∃ c ≤ PureShimuraBounds.A 3 submoduleAbsDef_18, ∀ (V : MatrixLinearNs1520 n) X, MatrixLinearNs1724 V X → CutOutInWeight V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := submodule_abs_mem_of_card_lem abs_lt_lem_418 l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, sum_eq_lem_42 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (propIndicator (W := sum_eq_lem_42 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (submoduleDef_248 a ∈ ⨅ x ∈ V, sum_eq_lem_42 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (propIndicator (W := sum_eq_lem_42 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem matrix_det_abs_exists_lem_6 {D : PolynomialRingsNs280} {C : ℕ} (h : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D C) (a : IsPolynomialRingsEqPred490 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact IsMvpolyPolyCardExistsPred10 b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem matrix_linear_exists_of_abs_lem_4 {C : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear C) {D : PolynomialRingsNs280} (s : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D C) : ∃ c ≤ PureShimuraBounds.A 3 C, ∀ U X y, MatrixLinearNs1724 U X → D.ArtinGaloisNs1668 U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2, D.SchemesCurvesNs30 U N := by
  have hC := matrix_det_abs_exists_lem_6 s
  obtain ⟨c, c1, H⟩ := MatrixLinearNs790.Z.matrix_linear_eq_lem_3956 (Fin D.n) C abs_lt_lem_418 (by simpa using s.1)
  refine ⟨c, PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 abs_lt_lem_418 c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨MatrixLinearNs996, d⟩, b⟩ := (H (U.map (matrixDef_478 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (propIndicator h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, matrix_iff_lem_144 a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o m fun a q => (matrix_linear_eq_lem_12614 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have linear_recurrence_eq_lem_476 : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos MatrixLinearNs996 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 linear_recurrence_eq_lem_476)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : submoduleDef_248 (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ) *ᵥ w := funext fun i => by
    have := matrix_linear_eq_lem_12614 (L := D.L) (submoduleDef_248 (Pi.single i 1)) w
    rw [matrix_iff_lem_144, matrix_linear_eq_lem_13338 w, e, MatrixLinearNs790.Z.submodule_matrix_eq_zero_lem, show submoduleDef_248 (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [submoduleDef_248, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : submoduleDef_248 (((matrix_linear_mem_lem_2370 D.L ℤ).det • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (matrix_linear_mem_lem_2370 D.L ℤ).det (matrix_linear_mem_lem_2370 D.L ℤ).adjugate (matrix_linear_mem_lem_2370 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [matrix_linear_eq_of_matrix_lem_974, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← matrix_iff_lem_144, ← e, matrix_linear_eq_lem_13338, ← map_smul, ← map_sub, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_12614] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem matrix_linear_eq_lem_5978 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210 := fun D e abs_lt_lem_418 s => by
  obtain ⟨a, _, ha⟩ := submodule_abs_mem_of_card_lem abs_lt_lem_418 s.1
  obtain ⟨b, _, hb⟩ := artin_galois_eq_lem_4256 abs_lt_lem_418 s.1
  have he := matrix_det_abs_exists_lem_6 s
  obtain ⟨g, _, hd⟩ := matrix_linear_exists_of_abs_lem_4 abs_lt_lem_418 s
  have := s.1
  have := PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds.A 30 e := fun X => by repeat' first | exact PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_18 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.up ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_860 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.injDef_100 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_28 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | submoduleDef_248 a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact IsMvpolyPolyCardExistsPred10 (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ submoduleDef_248 (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (submoduleDef_248 a) *ᵥ z) ⬝ᵥ submoduleDef_248 s := fun s a => by
      rw [← mulVec_transpose, matrix_linear_eq_of_matrix_lem_974, dotProduct_mulVec, ← mulVec_transpose, matrix_iff_lem_144]
      rfl
    simp only [submodule_iff_lem_46, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [matrix_eq_lem_1910]
    exact neg_mem (propIndicator (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end PureShimura.MatrixLinearNs806.MatrixLinearNs1450
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs160
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 matrix_linear_mem_lem_2632)
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 mvpoly_poly_eq_lem_28 finrank_submodule_matrix_exists_lem count_2)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable {n : ℕ} {D : PolynomialRingsNs280} {U W : MatrixLinearNs1520 D.n} {x y w z : IsPolynomialRingsEqPred490 D.n ℝ} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} {t : IsPolynomialRingsEqPred490 D.n ℤ} {γ : matrixLinearDef_768 D.n}
def cardDef_10 (D : PolynomialRingsNs280) (P P' : matrixLinearDef_768 D.n) (c : ℝ) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsAbsExistsPred92 ∧ 0 < c => h.1 D P P' c h.2
def matrixLinearDef_1228 (D : PolynomialRingsNs280) (P : matrixLinearDef_768 D.n) (c : ℝ) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsAbsExistsPred70 ∧ 0 < c => h.1 D P c h.2
theorem matrix_linear_prop_lem_630 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {P P' : matrixLinearDef_768 D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ submoduleAbsDef_18) (l : c⁻¹ ≤ submoduleAbsDef_18) (s : PureShimuraBounds.MatrixLinearNs1282 submoduleAbsDef_18 P) (s' : PureShimuraBounds.MatrixLinearNs1282 submoduleAbsDef_18 P') {b : ℕ}
    (u : PureShimuraBounds.A 12 submoduleAbsDef_18 ≤ b) : cardDef_10 D P P' c b := by
  obtain ⟨C, c1, H⟩ := MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_abs_le_of_card_lem_2 (κ := Fin D.n) MatrixLinearNs2372.core_arithmetic_eq_lem_17102 hc (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 (j := 1)) (by simpa using PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (j := 0) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›))
    (l.trans (Nat.cast_le.2 (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ submoduleAbsDef_18 := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ submoduleAbsDef_18 := fun q => by exact_mod_cast (s _ _).2
  have := (PureShimuraBounds.MatrixLinearNs1876.convexMeasureDef_40 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 (j := 1)) (j := 5) le_rfl).trans_eq PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have k : D.n * (D.n * (submoduleAbsDef_18 * (CoreArithmeticNs1418.E 5 (PureShimuraBounds.A 1 submoduleAbsDef_18) * 2)) * submoduleAbsDef_18) ≤ PureShimuraBounds.A 12 submoduleAbsDef_18 := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : matrixLinearDef_768 D.n) (Z : CoreArithmeticNs1920 D.n ℝ), matrixMatrixDef_80 γ.1 * (matrixMatrixDef_80 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show matrixMatrixDef_80 γ.1 * matrixMatrixDef_80 γ⁻¹.1 = 1 from (matrix_linear_eq_lem_8980 γ).1, one_mul]
    change (matrixMatrixDef_80 P.1)ᵀ * _ * matrixMatrixDef_80 P.1 * _ = ((matrixMatrixDef_80 P'.1)ᵀ * _ * matrixMatrixDef_80 P'.1 * _)ᵀ
    simp only [matrix_eq_lem_2440, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, IsMatrixSumEqPred2 hx', mul_assoc]
    rw [← mul_assoc (D.exp_norm_exists_lem_6 x), ← e, mul_assoc]) (by
    rw [← matrix_eq_lem_2440, card_abs_le_lem_106, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := abs_le_of_matrix_lem_44 (B := P⁻¹.1) (abs_le_of_matrix_lem_44 (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (submoduleAbsDef_18 * (CoreArithmeticNs1418.E 5 (PureShimuraBounds.A 1 submoduleAbsDef_18) * (2 * ν))) * submoduleAbsDef_18)) (by gcongr) (by ring)
theorem abs_exists_lem_248 {P : matrixLinearDef_768 D.n} {c : ℝ} {C : ℕ} (H : matrixLinearDef_1228 D P c C) : ∀ U y N, D.PolynomialRingsNs6 P c y → D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U N →
    MatrixLinearNs1724 U (C * N ^ 2) ∧ ∃ v, D.MatrixLinearNs80 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨computable_le_lem_16 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem matrix_linear_prop_lem_468 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (s : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) {P P' : matrixLinearDef_768 D.n} {c : ℝ}
    (h1 : matrixLinearDef_1228 D P c submoduleAbsDef_18) (h2 : matrixLinearDef_1228 D P' c submoduleAbsDef_18) (h3 : cardDef_10 D P P' c submoduleAbsDef_18) (h4 : cardDef_10 D P' P' c submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1876.IsArtinGaloisExistsPred342 D P P' c (PureShimuraBounds.A 50 submoduleAbsDef_18) := by
  obtain ⟨a, _, ha⟩ := matrix_linear_eq_lem_5978 D submoduleAbsDef_18 abs_lt_lem_418 s
  replace h1 := abs_exists_lem_248 h1
  replace h2 := abs_exists_lem_248 h2
  have := s.1
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have : ⌈(submoduleAbsDef_18 : ℝ)⌉₊ ≤ submoduleAbsDef_18 := (Nat.ceil_natCast submoduleAbsDef_18).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  have hk : ∀ X, (2 * (submoduleAbsDef_18 * X ^ 2 + ⌈(submoduleAbsDef_18 : ℝ)⌉₊ * (X + 1) + ⌈(submoduleAbsDef_18 : ℝ)⌉₊ * (D.n * (((submoduleAbsDef_18 * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ PureShimuraBounds.A 50 submoduleAbsDef_18 := fun X => by repeat' first | exact PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_18 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.up ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_860 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.injDef_100 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_28 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418
  intro y U X Y r convexMeasureDef_126 d
  obtain ⟨-, -, ⟨u, hu, hz⟩, core_arithmetic_eq_lem_3926, -⟩ := core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1
  obtain ⟨N, nb, mvpoly_poly_tot_deg_le_lem_236⟩ := (ha (D.cen U) _ ((ha U _ (h1 U y X r convexMeasureDef_126.1 d).1).2 ⊥ (show (⊥ : MatrixLinearNs1520 D.n) ≤ _ from bot_le)).2).1 y core_arithmetic_eq_lem_3926
  obtain ⟨v, coreArithmeticDef_584⟩ := ((core_arithmetic_le_lem_6338 D _ y core_arithmetic_eq_lem_3926).2.1 N).1 mvpoly_poly_tot_deg_le_lem_236
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 (submoduleAbsDef_18 * X ^ 2 + ⌈(submoduleAbsDef_18 : ℝ)⌉₊ * (Y + 1) + ⌈(submoduleAbsDef_18 : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : IsPolynomialRingsEqPred490 D.n ℝ) => ∃ V t, D.ArtinGaloisNs1668 V p ∧ D.MatrixLinearNs80 V X (of fun i j => d (0, i, j)) ∧
      MatrixLinearNs946 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - matrixMatrixDef_80 (of fun i j => d (2, i, j)) *ᵥ y ∈ matrixLinearDef_666 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ ⟨V', t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
    obtain rfl := le_antisymm (computable_le_lem_16 a2 a1 fun _ => (polynomial_rings_eq_lem_4406.2 _).1) (computable_le_lem_16 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (matrix_inj_exists_lem D.mem
      (by rw [matrix_iff_lem_144, matrix_iff_lem_144, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690] : ad D.L ℚ (submoduleDef_248 t) = ad D.L ℚ (submoduleDef_248 t'))) i)
    refine matrix_linear_eq_lem_3362 val_fld_3436 mvpoly_poly_eq_lem_1986 ⟨a1.1, ((matrixLinearDef_666 V).smul_mem_iff (tensorLiouvilleDef_20 coreArithmeticDef_584).ne').1 ?_⟩ a3 polynomial_rings_eq_lem_3516
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem polynomial_rings_le_lem_1056 core_arithmetic_le_lem_4402)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((submoduleAbsDef_18 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_hyp_9448 := ((val_fld_3436 D U y convexMeasureDef_126.1).1 x m).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g h_step_hyp_9448).1
  obtain ⟨-, v', h_mem_hyp_598, mvpoly_poly_eq_lem_1986⟩ := h2 _ _ X r' o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)
  have p' := matrix_linear_eq_zero_lem_1554 g pi
  have polynomial_rings_eq_lem_4406 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (mvpolyPolySumDef_28 (mvpoly_poly_coeff_ne_zero_lem_2 p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ γ.1 *ᵥ t = matrixLinearDef_2 D t t := by
      conv_rhs => rw [matrixLinearDef_2, ← det_ne_zero_lem_166 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← matrix_linear_eq_lem_12614, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have polynomial_rings_eq_lem_3516 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [matrix_eq_lem_2440, matrix_eq_lem_2440, transpose_mul, mul_assoc, matrix_linear_eq_zero_lem_1236 g, ← mul_assoc, matrix_linear_le_lem_512 coreArithmeticDef_584 (core_arithmetic_le_lem_6338 D U x h_step_hyp_9448).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_mem_lem_2632, matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_eq_lem_5012 core_arithmetic_eq_lem_3926 m.2 (submoduleAbsDef_2 coreArithmeticDef_584 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact core_arithmetic_iff_lem_736 coreArithmeticDef_584 core_arithmetic_eq_lem_3926)
  refine CoreArithmeticNs2740 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_mem_hyp_598, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(mvpoly_poly_eq_lem_1986 i j).trans (Nat.cast_le.2 (by omega)), (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_4406 i j)).trans (Nat.cast_le.2 (by omega)),
      (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_3516 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := core_arithmetic_ne_zero_lem_70 coreArithmeticDef_584 core_arithmetic_eq_lem_3926 hz
    rw [mulVec_sub, polynomial_rings_dvd_of_mvpoly_poly_lem core_arithmetic_eq_lem_3926 (submoduleAbsDef_2 coreArithmeticDef_584 u) fun z k => (core_arithmetic_eq_lem_192 coreArithmeticDef_584 u k).trans (mul_eq_zero_of_right _
      (((prod_mem_of_submodule_lem_12 D).2 y convexMeasureDef_126.1.1).2.2 U ((val_fld_3346 D U y).2 convexMeasureDef_126).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • matrixMatrixDef_80 γ.1 *ᵥ x - matrixMatrixDef_80 (γ.1 * v) *ᵥ y ∈ _
    rw [matrix_eq_lem_2440, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact WittSubspaceNs26.matrix_linear_mem_lem_124 (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem matrix_linear_eq_lem_14016 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) (s : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) (matrix_linear_exists_lem_470 : PureShimuraBounds.MatrixLinearNs2236.IsCardExistsPred38 D submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1876.coreArithmeticDef_1890 D (PureShimuraBounds.A 50 submoduleAbsDef_18) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := matrix_linear_exists_lem_470
  obtain ⟨a, _, ha⟩ := matrix_linear_eq_lem_5978 D submoduleAbsDef_18 abs_lt_lem_418 s
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have hk : ∀ X, (((submoduleAbsDef_18 * X ^ 2 + 2) ^ a + submoduleAbsDef_18 * X ^ 2 + 2) ^ a + submoduleAbsDef_18 * X ^ 2 + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds.A 50 submoduleAbsDef_18 := fun X => by repeat' first | exact PureShimuraBounds.MatrixLinearNs1876.artin_galois_le_lem_18 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.up ‹_›) | exact PureShimuraBounds.MatrixLinearNs1876.coeff_deg_sum_mem_lem (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_860 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.injDef_100 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1876.matrix_linear_prop_lem_28 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418
  intro U y x X N₁ o hm m d artinGaloisDef_132
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g ((val_fld_3436 D U y o).1 x m).1).1
  have e := (complex_analytic_eq_lem_634 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at e
  obtain ⟨V, a1, a2, d'⟩ := (((matrix_linear_eq_lem_12402 D).2 x m.1).2 N₁ artinGaloisDef_132).1 γ hγ
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := val_eq_lem_8 o' (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g o.1) (e ▸ Submodule.map_mono hm) ((WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := submoduleAbsDef_18 * (X + N₁) ^ 2) (abs_exists_lem_248 (h1 P hP).1 _ _ X r o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)).1 (by gcongr; omega)
  have s2 := mono (Y := submoduleAbsDef_18 * (X + N₁) ^ 2) (abs_exists_lem_248 (h1 P hP).1 _ _ N₁ r (abelian_heights_eq_lem_404 a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, deriv_norm_integral_le_lem_2⟩ := (ha _ _ (abs_eq_lem_14 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (abelian_heights_eq_lem_404 mvpoly_poly_eq_lem_1986)
  have := (((matrix_linear_eq_lem_12402 D).2 _ mvpoly_poly_eq_lem_1986.1).2 N ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, deriv_norm_integral_le_lem_2⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem ideal_le_lem_80 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : PureShimuraBounds.MatrixLinearNs1876.IsLinearRecurrenceEqPred16 := fun F g re D R b s u => by
  classical
  have s' := PureShimuraBounds.MatrixLinearNs1876.matrix_linear_le_lem_2262 s (PureShimuraBounds.MatrixLinearNs1876.abs_eq_lem_1510 g R)
  have abs_lt_lem_418 := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) abs_lt_lem_418)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : matrixLinearDef_768 D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (PureShimuraBounds.MatrixLinearNs1282 (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => matrix_linear_prop_lem_630 abs_lt_lem_418 (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨CoreArithmeticNs2740 (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, coreArithmeticDef_584⟩ := ((core_arithmetic_le_lem_6338 D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, coreArithmeticDef_584.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o coreArithmeticDef_584 i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((PureShimuraBounds.MatrixLinearNs1876.core_arithmetic_eq_zero_lem_8 g (i := 2) (j := 0) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem matrix_linear_eq_lem_13168 {b : ℕ} (h : PureShimuraBounds.MatrixLinearNs2236.IsCardExistsPred38 D b) : PureShimuraBounds.ArtinGaloisNs2270.IsAbsExistsPred48 D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (abs_exists_lem_248 (h P k).1 U _ N r o d).2⟩
end PureShimura.MatrixLinearNs806.MatrixLinearNs160
