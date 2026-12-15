import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810
import Proofs.MatrixLinear.MatrixLinearNs2288MatrixLinearEq
import Proofs.MatrixLinear.USubmoduleEqZero
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs1446
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs2232 PureShimura.Top.MatrixLinearNs2288 Submodule
open CoreArithmeticNs3762 (IsFinrankEqZeroPred ContainsSpecialLinear)

theorem matrix_linear_eq_lem_11058 (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (ch : AbelianHeightsNs16.IsDiffExistsPred10) : IsMatrixLinearLtPred68 := fun D d α Λ h l a b => by
  obtain ⟨U, c, u1, core_arithmetic_eq_lem_20322⟩ := (sp D).1
  have := (ch D).2.2.1.completeSpace_coe
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  obtain ⟨⟨γ, g⟩, y, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun γ : Λ => {x : D.X | submoduleMatrixMatrixDef_2 (α - submoduleDef_162 γ.1) *ᵥ x.1 = 0})
    (fun γ => isClosed_eq (continuous_const.matrix_mulVec continuous_subtype_val) continuous_const)
    (Set.eq_univ_of_forall fun x => let ⟨γ, g, e⟩ := b x x.2; Set.mem_iUnion.2 ⟨⟨γ, g⟩, show submoduleMatrixMatrixDef_2 (α - submoduleDef_162 γ) *ᵥ x.1 = 0 by
      rw [show submoduleMatrixMatrixDef_2 (α - submoduleDef_162 γ) = submoduleMatrixMatrixDef_2 α - submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mulVec, WittSubspaceNs26.matrix_linear_eq_lem_8040]
      exact sub_eq_zero.2 e⟩)
  obtain ⟨_, s, ⟨O, o, rfl⟩, m⟩ := mem_interior.1 m
  have artinGaloisDef_260 := (((lv D 3).1 γ).1 (l g)).1
  have k : ∀ x ∈ D.X, x ∈ O → x ∈ matrixLinearDef_666 ((⊥ : MatrixLinearNs1520 D.n).comap (α - submoduleDef_162 γ).mulVecLin) := fun x p q =>
    submodule_matrix_iff_lem_6.2 ((show submoduleMatrixMatrixDef_2 (α - submoduleDef_162 γ) *ᵥ x = 0 from s (a := ⟨x, p⟩) q) ▸ zero_mem _)
  have i : ∀ x, x ∈ (⊥ : MatrixLinearNs1520 D.n).comap (α - submoduleDef_162 γ).mulVecLin ↔ α *ᵥ x = submoduleDef_162 γ *ᵥ x := fun x => by simp [sub_eq_zero]
  have n := abelian_heights_eq_lem_404 ⟨y.2, fun x p x' q => (i _).2 (by
    rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 h.2.1.1, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 ((lv D 3).2 γ artinGaloisDef_260).2.2.1, (i x).1 p, (i x').1 q]), k y y.2 m⟩
  obtain ⟨t, core_arithmetic_le_lem_1694, -⟩ := core_arithmetic_eq_lem_20322 y y.2
  obtain ⟨_, rfl, w⟩ := (val_fld_3436 D U y t.1).2.2 O {_} o m (Set.finite_singleton _) (fun _ e => ⟨_, _, n, e⟩) fun x p =>
    ⟨_, rfl, p.2.1, sub_mem (k x p.2.1 p.1) (k y y.2 m)⟩
  have e : D.submoduleAbsDef U y = D.X := Set.sep_eq_self_iff_mem_true.2 fun x p => sub_mem (core_arithmetic_eq_lem_20322 x p).2.1 core_arithmetic_le_lem_1694
  exact ⟨γ, g, ext_iff_mulVec.2 fun x => (i x).1 (sup_le (((val_fld_3346 D U y).2 t).2.2 _ _ n w) (fun z p => (i z).2
    ((a z ((u1 z).1 p)).trans ((c2 D U y γ (l g) t (e.symm ▸ artinGaloisDef_260.2)).2 z p).symm)) (c.sup_eq_top.ge trivial))⟩

theorem witt_subspace_exists_lem_2 {n : ℕ} {X H : CoreArithmeticNs1920 n ℚ} (h : X * H - H * X = X) : IsNilpotent X := by_contra fun z =>
  Module.Finite.not_linearIndependent_of_infinite _ (End.eigenvectors_linearIndependent'
    (LinearMap.mulRight ℚ H - LinearMap.mulLeft ℚ H) (fun k : ℕ => (k : ℚ)) Nat.cast_injective (X ^ ·) fun k =>
      ⟨End.mem_eigenspace_iff.2 (show X ^ k * H - H * X ^ k = _ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← ih]
          linear_combination (norm := noncomm_ring) X ^ k * h), fun e => z ⟨k, e⟩⟩)
theorem matrix_linear_exists_lem_958 (D : PolynomialRingsNs280) {x} (h : IsNilpotent (ad D.L ℚ x)) : ∃ y, ad D.L ℚ x *ᵥ y = x := by_contra fun z => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad D.L ℚ x).mulVecLin) z inferInstance
  have d := det_ne_zero_lem_14 (R := ℚ) D.mem
  obtain ⟨w, e⟩ : ∃ w, ∀ y, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ y = f y := ⟨(fun i => f (Pi.single i 1)) ᵥ* (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹, fun y => by
    rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, f.pi_apply_eq_sum_univ y]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (y i * f ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm]))⟩
  have c : ad D.L ℚ x *ᵥ w = 0 := eq_zero_of_mulVec_eq_zero d (funext fun i => by
    have := matrix_eq_lem_1636 (L := D.L) x w (Pi.single i 1)
    rwa [e, show f (ad D.L ℚ x *ᵥ Pi.single i 1) = 0 from f2.le ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩, neg_zero, matrix_linear_eq_lem_2948,
      single_one_dotProduct] at this)
  have := matrix_linear_eq_lem_4996 (L := D.L) x w
  rw [c, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at this
  exact f1 (by rw [← e, matrix_linear_eq_lem_12614, (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left this.symm h)).eq_zero])

theorem finrank_det_le_of_submodule_matrix_lem (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) : IsMatrixLinearExistsPred206 := fun D c 𝔱 U b r => by
  have t := r.1
  have matrix_linear_eq_lem_1834 := ((val_fld_3346 D U c).2 t).2.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := artin_galois_eq_lem_9060 core_arithmetic_le_lem_6338 sp t.1 matrix_linear_eq_lem_1834
  have iq := LinearMap.ker_eq_bot.1 (matrix_linear_eq_zero_of_inj_lem_4 inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := matrix_linear_eq_lem_1280 hom ℝ
  have hq := matrix_linear_eq_lem_1280 hom ℚ
  have combinatoricsGraphDef_120 := matrix_linear_eq_lem_5110 la
  have complexAnalyticDef_58 := submodule_matrix_iff_lem_26 φ
  rw [← complexAnalyticDef_58] at z hr
  refine ⟨D₁, 𝔱.comap (φ.map Int.cast).mulVecLin, φ, c - φ.map Int.cast *ᵥ D₁.y₀, ?_⟩
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → SchemesCurvesNs.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.SchemesCurvesNs922 D₁ D α (c - submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀) ∧
      D.submoduleAbsDef U c = (submoduleMatrixMatrixDef_2 α *ᵥ · + (c - submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k _ rfl
    ⟨⟨linear_recurrence_eq_lem_486, b, r⟩, ⟨complexAnalyticDef_58 ▸ linear_recurrence_eq_lem_500, inj, la⟩, ⟨(add_sub_cancel _ _).symm, complexAnalyticDef_58 ▸ linear_recurrence_eq_lem_320⟩, linear_recurrence_eq_lem_844⟩
  intro α eα
  simp only [← eα] at iq hq hr combinatoricsGraphDef_120 z
  clear eα complexAnalyticDef_58 la hom inj φ
  have matrix_linear_le_of_matrix_lem_2 : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ submoduleMatrixMatrixDef_2 α *ᵥ v = submoduleMatrixMatrixDef_2 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have finrank_exists_lem_34 : ∀ x, x ∈ matrixLinearDef_666 U ↔ ∃ z, submoduleMatrixMatrixDef_2 α *ᵥ z = x := fun x => by
    rw [combinatoricsGraphDef_120, submodule_mem_lem_98]; exact exists_congr fun z => and_iff_right matrix_linear_mem_lem_2534
  have matrix_linear_iff_lem_120 : PolynomialRingsNs756 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨matrix_linear_eq_lem_426 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => matrix_linear_le_of_matrix_lem_2 x x', by rw [← matrix_eq_lem_1592, e]⟩⟩
    refine (map_injective_of_injective iq ((combinatoricsGraphDef_120.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, matrix_linear_le_of_matrix_lem_2 x x'⟩
    · obtain ⟨v, rfl⟩ := (finrank_exists_lem_34 w).1 c.1
      rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 t.1.1 c.2, e, e, submodule_mem_lem_98]
      exact ⟨_, b ⟨matrix_linear_mem_lem_2534, _, rfl⟩, rfl⟩
  have matrix_linear_le_lem_368 : D.cen 𝔱 = 𝔱 := Submodule.ext fun a => matrix_linear_iff_lem_1120.trans
    ((forall₂_congr fun x _ => by rw [matrix_eq_lem_1910, neg_eq_zero]).trans (b.2.1 a).symm)
  have h_mem_hyp_1832 : ∀ y ∈ matrixLinearDef_666 𝔱, ∀ a ∈ matrixLinearDef_666 U, y - a ∈ matrixLinearDef_666 (D.cen U) → a ∈ matrixLinearDef_666 𝔱 := fun y p a q o => matrix_linear_le_lem_368 ▸ matrix_linear_iff_lem_1038.2 fun s w => by
    have n := matrix_linear_mem_of_submodule_lem_100 (L := D.L) (W := matrixLinearDef_666 U) (fun x a x' b => submodule_iff_lem_144 (r.2.1 x a x' b)) s w
    refine matrix_linear_eq_zero_lem_512 sp t.1 matrix_linear_eq_lem_1834 (n a q) (matrix_linear_iff_lem_1038.2 fun u m => ?_)
    have := matrix_linear_eq_lem_128 (L := D.L) s u (y - a)
    rwa [matrix_linear_iff_lem_1038.1 o u m, matrix_linear_iff_lem_1038.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, matrix_linear_iff_lem_1038.1 (matrix_linear_le_lem_368.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have core_arithmetic_le_lem_1694 := h_mem_hyp_1832 c b.1.2.2 _ ((finrank_exists_lem_34 _).2 ⟨_, rfl⟩) (matrix_linear_iff_lem_1038.2 fun u m => by
    obtain ⟨v, rfl⟩ := (finrank_exists_lem_34 u).1 m
    rw [matrix_eq_lem_1910, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, combinatoricsGraphDef_120, Submodule.map_top]
  have fr := fun V : MatrixLinearNs1520 D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : IsFinrankEqZeroPred D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨matrix_linear_iff_lem_120.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← combinatoricsGraphDef_120, r.2.2.1],
    fun x _ n => (matrix_linear_exists_lem_958 D₁ n).elim fun y q => iq ((r.2.2.2 _ (combinatoricsGraphDef_120.ge ⟨x, trivial, rfl⟩) (witt_subspace_exists_lem_2 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← matrix_linear_eq_lem_4996, ← matrix_linear_le_of_matrix_lem_2, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, submoduleMatrixMatrixDef_2 α *ᵥ x + (c - submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (core_arithmetic_eq_lem_24986 _ _ _ _ _ _ matrix_linear_iff_lem_120 x ⟨p, matrix_linear_mem_lem_2534⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from matrix_linear_le_of_matrix_lem_2 x x' ▸ b.1.2.1 _ p _ q, submodule_matrix_iff_lem_6.2 core_arithmetic_le_lem_1694⟩, fun a => ⟨fun p x q =>
    iq ((matrix_linear_le_of_matrix_lem_2 a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 matrix_linear_mem_lem_2534)⟩, r1⟩, ⟨hq, ⟨z, Top.U.submodule_eq_zero_lem_50.2 fun φ ψ =>
        have := matrix_linear_iff_lem_1258.1 (sub_mem b.1.2.2 core_arithmetic_le_lem_1694); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (finrank_exists_lem_34 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := complex_analytic_exists_of_submodule_lem U (fun w => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 t.1) s
    have o : s - u ∈ D.cen U := matrix_linear_iff_lem_1120.2 fun x m => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 t.1 (by
      rw [mulVec_sub, matrix_eq_lem_1910]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [matrix_eq_lem_1636, core_arithmetic_eq_lem_20322 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, matrix_linear_iff_lem_854.1 (h_mem_hyp_1832 _ (submodule_iff_lem_144 w) _ (submodule_iff_lem_144 u1)
      ((congrArg (· ∈ matrixLinearDef_666 (D.cen U)) (funext fun _ => Rat.cast_sub _ _)).mp (submodule_iff_lem_144 o)))⟩
    have := matrix_linear_iff_lem_1120.1 o _ (combinatoricsGraphDef_120.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← matrix_linear_le_of_matrix_lem_2, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show matrix_linear_prop_of_prime_lem_26 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (matrix_mem_lem_164 D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (finrank_exists_lem_34 Y).1 a
    refine ⟨_, cont_mem_lem_18 Y x0, ?_⟩
    have := linear_recurrence_eq_lem_504 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := submoduleMatrixMatrixDef_2 α) (A' := ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [matrix_eq_lem_1910, matrix_eq_lem_1910 (submoduleMatrixMatrixDef_2 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end PureShimura.MatrixLinearNs832.MatrixLinearNs1446
