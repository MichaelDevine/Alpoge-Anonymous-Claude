import Proofs.LinearRecurrence.ArtinGaloisNs3102CoreArithmeticNs3204
import Proofs.MatrixLinear.MPolyExists24
import Proofs.ArtinGalois.MArtinGaloisEq
import Proofs.MatrixLinear.UMatrixLinearExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix Complex PureShimura.Lie PureShimura.L PureShimura.Top PureShimura.Top.U PureShimura.LT.M.CoreArithmeticNs42
open scoped ComplexOrder
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem LinIndepSumStruct2 (P : MatrixLinearNs946 L J E A ⊤) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E) (matrixLinearDef_184 : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : CoreArithmeticNs42 L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, matrix_linear_le_of_matrix_lem_2 L ℂ x (P.e i) = 0 ∧ matrix_linear_le_of_matrix_lem_2 L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  obtain ⟨ϖ, ⟨polynomial_rings_lt_lem_158, w⟩, absDef_436⟩ := matrixLinearDef_184
  have d := det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1
  have t := P.matrix_linear_le_lem_378.1.two
  obtain ⟨s, a, norm_le_lem_972, IsMvpolyPolyCardExistsPred10⟩ := ncard_le_lem_68 d w
  have r' := matrix_linear_eq_lem_4156 t P.matrix_linear_le_lem_378.1.neg norm_le_lem_972 IsMvpolyPolyCardExistsPred10
  have top := MatrixLinearNs1132.top P matrix_eq_zero_lem_168 cm
  obtain ⟨sf, matrix_linear_iff_lem_120⟩ : _ ∧ MatrixLinearNs100 (L := G L) A P.e P.f := MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := matrix_linear_iff_lem_120.matrix_eq_zero_of_det_lem d t ne r' matrix_sum_mem_lem_4 top
  have o := (a 0).2 .z
  have ne' : ∀ i, MatrixLinearNs2500 s i ≠ 0 := fun i => (P.matrix_linear_le_lem_378.1.con {i | MatrixLinearNs2500 s i ≠ 0} ((Function.ne_iff.1 polynomial_rings_lt_lem_158).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (matrix_eq_lem_2804 t norm_le_lem_972 IsMvpolyPolyCardExistsPred10 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have core_arithmetic_eq_lem_15772 : ∀ i p q, MatrixLinearNs2500 s i p q ∈ E := fun i p q => by rw [MatrixLinearNs2500, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have matrix_linear_eq_lem_7046 : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := artin_galois_eq_of_matrix_det_lem_14 d t norm_le_lem_972 IsMvpolyPolyCardExistsPred10 (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : AbsVariant A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, polynomial_rings_mem_of_separable_val_lem (L := G L) top lie val z, matrix_linear_prop_of_matrix_lem_98 ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (core_arithmetic_eq_lem_15772 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (core_arithmetic_eq_lem_15772 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (MatrixLinearNs1132.IsSumEqPred54 P cm i))) _, ?_⟩, mvpolyPolySumDef_28 (matrixLinearDef_1048 L) artin_galois_eq_lem_4852 det_ne_zero_lem_100 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (ext_of_mulVec_single fun l => (MatrixLinearNs1132.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨card_eq_lem_12 (L := G L) top lie val matrix_linear_iff_lem_120 r' d t ne ne', z x⟩, matrix_linear_eq_lem_7046⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_128, u, v, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : IsPolynomialRingsEqPred490 n ℂ) := congrArg (fun w : IsPolynomialRingsEqPred490 n ℂ => σ ∘ w)
      (card_eq_lem_12 (L := G L) top lie val matrix_linear_iff_lem_120 r' d t ne ne' (b σ.symm) i).1
    rwa [matrix_eq_lem_270, matrix_linear_eq_lem_6510, coreArithmeticDef_32] at this
  obtain ⟨q, hq⟩ := prod_eq_lem_8 (L := G L) (x := σ.symm ∘ mvpoly_poly_eq_lem_10 J) lie val z matrix_linear_iff_lem_120 d (matrix_eq_lem_2804 t norm_le_lem_972 IsMvpolyPolyCardExistsPred10) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(matrix_linear_eq_lem_3330 (P.matrix_linear_eq_lem_5466 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (matrix_linear_eq_lem_3330 (MatrixLinearNs1132.coreArithmeticDef_20 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := matrix_linear_exists_lem_838 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (absDef_436 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (MatrixLinearNs1132.sumDef_8 P matrix_eq_zero_lem_168 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, abs_sum_prod_mem_lem, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem CoreArithmeticNs42.core_arithmetic_iff_lem_426 (R : CoreArithmeticNs42 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : CoreArithmeticNs42 L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := matrix_eq_zero_lem_164 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.artinGaloisDef_934 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.mvpolyPolySumDef_28 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.matrix_linear_eq_lem_5466 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem core_arithmetic_exists_lem_838 (R : CoreArithmeticNs42 L J E (Fin (r + 1))) {e : Fin r → IsPolynomialRingsEqPred490 n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.ArtinGaloisNs2186)
    {B} (t : trace B = 0) : ∃ x ∈ R.ArtinGaloisNs2186, R.ρ x = B := matrix_linear_mem_of_submodule_matrix_lem_14 (R.ArtinGaloisNs2186.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, matrix_linear_mem_lem_1416 v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.ArtinGaloisNs2186.smul_mem (-R.h i.succ / R.h i.castSucc)
    (matrix_linear_mem_lem_978 (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.tensorLiouvilleDef_12 p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.sum_eq_lem_62, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.tensorLiouvilleDef_12 _), neg_neg, mul_one]
      · simp)⟩) t
theorem matrix_linear_eq_lem_6136 : ArtinGaloisNs3102.IsSubmoduleMatrixInjIffPred := fun D E _ _ P cm z matrixLinearDef_184 => by
  obtain ⟨s, a, R₀, tensorKronecker, matrix_linear_eq_lem_7046⟩ := LinIndepSumStruct2 P D.mem cm matrixLinearDef_184
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.core_arithmetic_iff_lem_426 (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, P', polynomial_rings_eq_lem_3516, R', -, k, -, e⟩ := R.mvpoly_poly_ideal_mem_lem_34 cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * ArtinGaloisNs3102.coeff_deg_sum_mem_lem α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ mvpolyPolyMvpolyDef_106 ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * ArtinGaloisNs3102.coeff_deg_sum_mem_lem α = 0 → ad D'.L ℂ (σ ∘ b) * ArtinGaloisNs3102.coeff_deg_sum_mem_lem α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← matrix_linear_eq_lem_6510 σ x, ← sumDef_8, ← matrix_eq_lem_270, (q b).1 u, coreArithmeticDef_32]
  refine ⟨D', α, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨polynomial_rings_eq_lem_3516.1, combinatorics_graph_lt_lem_578.1, by omega, polynomial_rings_eq_lem_3516.2⟩⟩⟩, matrix_linear_eq_lem_8692 P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.mvpoly_poly_coeff_ne_zero_lem σ), fun x y u => (R'.matrix_eq_zero_lem_92 σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => artin_galois_eq_zero_of_matrix_lem_8 _ (fun x => (c x).1) matrix_linear_eq_lem_7046 (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, matrix_linear_le_of_matrix_lem_2 D.L ℂ (σ.symm ∘ x) w = 0 ↔ matrix_linear_le_of_matrix_lem_2 D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_lem_6510 σ x, ← matrix_eq_lem_270, show _ *ᵥ w = 0 from u, coreArithmeticDef_32], fun u => by rw [matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_zero_lem_384 σ w, ← matrix_eq_lem_270, show _ *ᵥ σ ∘ w = 0 from u, coreArithmeticDef_32]⟩
    rw [LinearMap.mem_ker, core_arithmetic_ne_zero_lem_494, show σ.symm ∘ (ArtinGaloisNs3102.coeff_deg_sum_mem_lem α *ᵥ x) = _ from sumDef_8 σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (tensorKronecker _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := core_arithmetic_exists_lem_838 R' e t
    rw [← sub_eq_zero, ← R'.lie, ← matrix_linear_eq_lem_6510 σ b, ← matrix_eq_lem_270, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), coreArithmeticDef_32, map_zero]
    rw [matrix_eq_lem_1910, neg_eq_zero]
    exact matrix_linear_eq_zero_lem_674 cm (matrix_linear_mem_lem_1416 m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end PureShimura.LT.M
