import Proofs.MvPolynomial.MvpolyPolyMatrix215
import Proofs.Matrix.MatrixSubmoduleSubring
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix Polynomial
open L (aux_sym_10576)
variable {n m : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {U V W : aux_sym_5898 n} {A B π : aux_sym_5046 n ℚ} {x y : aux_sym_3583 n K}

theorem aeval_eq_of_poly_matrix_lem_7 {A : aux_sym_5046 n K} {B : aux_sym_5046 m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, eq_of_matrix_lem_935 h]
theorem proj (hk : (aux_sym_9261 L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ aux_sym_9261 L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : aux_sym_5046 n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * aux_sym_9261 L ℚ = aux_sym_9261 L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (aux_sym_9261 L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (aux_sym_9261 L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : aux_sym_5046 n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ aux_sym_9261 L ℚ *ᵥ a = aux_sym_9261 L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (aux_sym_9261 L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (aux_sym_9261 L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have aux_sym_4960 : (aux_sym_9261 L ℚ)ᵀ = aux_sym_9261 L ℚ := aux_sym_6671.L.aux_lem_10768 fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, aux_sym_6671.L.trace_eq_lem_82, aux_sym_6671.L.trace_eq_lem_82, trace_mul_comm]
  have e : πᵀ * aux_sym_9261 L ℚ * π = aux_sym_9261 L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, aux_sym_4960, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem aux_decl_558 {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem aux_lem_23977 (A : aux_sym_5046 n ℚ) (x : aux_sym_3583 n ℚ) : A.map Rat.cast *ᵥ aux_decl_230 K x = aux_decl_230 K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem eq_of_linear_map_lem_37 (φ : K →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (x : aux_sym_3583 n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem mem_of_submodule_lem_9 {S : Submodule K (aux_sym_3583 n K)} {g : aux_sym_5046 n K} (h : ∀ a ∈ U, g *ᵥ aux_decl_230 K a ∈ S) (m : x ∈ auxDef_11078 K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem aux_eq_lem_11192 (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ auxDef_11078 K U) : A.map Rat.cast *ᵥ x = x := by
  have := mem_of_submodule_lem_9 (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, aux_lem_23977, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem aux_mem_lem_421 (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ auxDef_11078 K U :=
  aux_sym_6671.L.aux_sym_4674.2 fun φ => h _ (by rw [← eq_of_linear_map_lem_37, e])
theorem mem_of_submodule_lem_36 {S : Submodule K (aux_sym_3583 n K)} (h : ∀ a ∈ U, ∀ b ∈ U, aux_decl_230 K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ auxDef_11078 K U) (m' : y ∈ auxDef_11078 K U) :
    ad L K x *ᵥ y ∈ S := mem_of_submodule_lem_9 (fun a u => by
  rw [aux_sym_6671.L.aux_eq_lem_10312]
  exact neg_mem (mem_of_submodule_lem_9 (fun b v => by
    rw [show ad L K (aux_decl_230 K a) = _ from (aux_eq_lem_10227 (Rat.castHom K) a).symm]; exact (aux_lem_23977 (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem aux_sym_5155 (aux_sym_1524 : AuxNs5964.detNormAevalDef) : auxDef_12510 := fun D U y 𝔱 x ρ hU ⟨a₀, u1, aux_sym_8753⟩ mt it aux_sym_4826 F _ _ a g ha e hg z hz => by
  have hk := aux_sym_6671.L.det_ne_zero_lem_7 (R := ℚ) D.mem
  obtain ⟨π, p1, p2, aux_sym_838⟩ := proj hk fun w => aux_sym_122.aux_sym_5360 (aux_sym_122.aux_lem_4423 hU)
  have aux_sym_2364 : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (aux_sym_1524 D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((aux_sym_6671.L.aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 ρ).mulVecLin .id)).2
    (fun a m => (aux_sym_6671.L.eq_of_matrix_lem_481 ρ a).trans (congrArg aux_sym_8218 (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : aux_sym_5046 D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : aux_sym_5046 D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have aux_sym_10146 : ∀ v : aux_sym_3583 D.n ℚ, ι ∘ aux_decl_230 F v = aux_decl_230 K v := fun v => funext fun _ => map_ratCast ι _
  refine aux_mem_lem_421 aux_sym_2364 (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ aux_decl_230 K z ∈ auxDef_11078 K U := fun z m => aux_mem_lem_421 aux_sym_2364 (by
    rw [← aux_sym_10146, ← c2, ← c1, ← c2, aux_eq_lem_11192 p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.AuxNs120 D.L (ι.mapMatrix a) := aux_lem_16091 ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, aux_sym_10146]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have aux_sym_9412 := mulVec_injective_of_isUnit ha.1
  have aux_sym_1323 : ∀ v : aux_sym_3583 D.n K, π.map Rat.cast *ᵥ v ∈ auxDef_11078 K U := fun v => aux_sym_6671.L.aux_sym_4674.2 fun φ => by rw [eq_of_linear_map_lem_37]; exact p1 _
  have aux_sym_1492 : ∀ A : aux_sym_5046 D.n K, (∀ v ∈ auxDef_11078 K U, A *ᵥ v ∈ auxDef_11078 K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_11192 p2 (h _ (aux_sym_1323 v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ auxDef_11078 K 𝔱 := fun m o v c => aux_mem_lem_421 (aux_sym_4826 m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← eq_of_matrix_lem_935 e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ auxDef_11078 K 𝔱 → g *ᵥ v = v := fun v c => aux_sym_9412 (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, aux_eq_lem_11192 it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := aux_lem_16091 (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.AuxNs120 D.L ρ)
  refine aux_sym_216 (g := g) hk (by simpa only [one_mul] using aux_sym_1492 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => aux_sym_1492 _ fun v => mem_of_submodule_lem_36
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (aux_sym_1323 u)) ((aux_lem_23977 π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => aux_eq_lem_11192 p2 (aux_sym_6671.L.aux_sym_4674.2 fun φ => aux_sym_8753 _ ?_)) ?_ ?_ (aux_sym_1492 g fun _ => mem_of_submodule_lem_9 hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => aux_sym_9412 ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix aux_sym_838
    rwa [map_mul, map_mul, k] at this
  · rw [← eq_of_linear_map_lem_37, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (aux_decl_230 K a₀) from aux_eq_lem_10227 (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), aux_sym_10576.mul (aux_sym_10576.aux_decl_130 ha.2 i) (aux_sym_10576.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((aeval_eq_of_poly_matrix_lem_7 e.symm _).trans (by
      rw [aux_decl_558 (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [aux_sym_10576.aux_sym_1028 ha.2, mulVec_zero]
    exact mem_of_submodule_lem_36 (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end aux_sym_6671.aux_sym_4504.B
