import Proofs.MvPolynomial.MvpolyPolyMatrixInjective3
import Proofs.Matrix.MatrixDetSubmodule56
import Proofs.Matrix.MatrixLinearMapSubgroupMem
import Proofs.Padic.PadicPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset NormedSpace aux_sym_6671.L
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_3395 AuxNs2478 AuxStruct249 MatrixStruct4 aux_sym_9701 aux_sym_4416 AuxNs4985 AuxNs882)
open aux_sym_10278.A aux_sym_6529 aux_sym_6529.aux_sym_7990
open aux_sym_6529.AuxStruct26 hiding M
variable {D H H' H₁ : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a f : aux_sym_5046 m ℚ} {z G : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : aux_sym_3583 D.n ℝ} {c' : aux_sym_3583 H.n ℝ} {l : aux_sym_5046 D.n ℚ}
theorem aux_sym_192 {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : aux_sym_3583 j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem mem_of_submodule_lem_52 {n : ℕ} {W : Submodule ℝ (aux_sym_3583 n ℝ)} (h : ∀ x, aux_sym_8218 x ∈ W) (v : aux_sym_3583 n ℝ) : v ∈ W := aux_lem_31391.2 (fun x _ => h x) aux_lem_29828
theorem eq_zero_of_linear_map_lem_17 {n : ℕ} {v : aux_sym_3583 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def aux_sym_6863 : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_5046 m ℚ := Fintype.linearCombination ℚ ρ
theorem aux_lem_31049 (x : aux_sym_3583 D.n ℚ) : up ℝ (aux_sym_6863 ρ x) = aux_sym_3178 ρ (aux_sym_8218 x) := sum_eq_lem_835 x
theorem aux_sym_6485 (f : ℝ →ₗ[ℚ] ℚ) (v : aux_sym_3583 D.n ℝ) : (aux_sym_3178 ρ v).map f = aux_sym_6863 ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [aux_sym_3178, aux_sym_6863, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_1372, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def aux_sym_4881 : Set (aux_sym_5046 m ℚ) := insert a (Set.range fun i => aux_sym_6863 ρ (φ *ᵥ Pi.single i 1))
theorem aux_sym_8374 {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : aux_sym_3583 H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (aux_sym_6863 ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [aux_sym_6863, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem alg_hom_sum_mem_of_submodule_lem {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (aux_sym_5046 m Z)} (h : ∀ x, up Z (aux_sym_6863 ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : aux_sym_3583 H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := aux_sym_8374 x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure aux_sym_8165 (H D : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : aux_sym_3583 D.n ℝ) : Prop where
  s : auxDef_194 H
  inj : Function.Injective (aux_sym_4062 φ).mulVec
  hom : ∀ x v, ad D.L ℝ (aux_sym_4062 φ *ᵥ x) *ᵥ aux_sym_4062 φ *ᵥ v = aux_sym_4062 φ *ᵥ ad H.L ℝ x *ᵥ v
  aux_sym_7755 : ∀ v, ad D.L ℝ c *ᵥ aux_sym_4062 φ *ᵥ v = 0
  aux_sym_5619 : (∀ ω ∈ auxDef_2239 D, ∃ ω' ∈ auxDef_2239 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ auxDef_2239 H, ∃ ω ∈ auxDef_2239 D, ω * φ = φ * ω'
theorem aux_sym_8738 (s : MatrixStruct4 D l H φ c) : aux_sym_8165 H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (aux_sym_4062 φ).mulVecLin).2 fun v k => eq_zero_of_linear_map_lem_17 fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((eq_of_matrix_linear_map_lem_13 f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => mem_of_submodule_lem_52 (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (aux_sym_4062 φ *ᵥ v) ∘ₗ aux_sym_5248 D.L ℝ ∘ₗ (aux_sym_4062 φ).mulVecLin)
    ((aux_sym_4062 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ aux_sym_5248 H.L ℝ)) (fun x => aux_sym_192 (show ad D.L ℝ (aux_sym_4062 φ *ᵥ aux_sym_8218 x) * aux_sym_4062 φ = aux_sym_4062 φ * ad H.L ℝ (aux_sym_8218 x) by
      rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← (s.hom.2.2 x).1, aux_eq_lem_15563]) v) x,
  mem_of_submodule_lem_52 (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (aux_sym_4062 φ).mulVecLin)) fun x => (congrArg _ (eq_of_matrix_lem_481 φ x)).trans (s.hom.2.2 x).2, s.aux_sym_5619⟩
theorem aux_sym_1800 (s : auxDef_194 D) : aux_sym_8165 D D 1 0 := ⟨s, fun _ _ => by simp [aux_eq_lem_4667], by simp [aux_eq_lem_4667], by simp [aux_eq_zero_lem_1359],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem aux_sym_8165.comp (u : aux_sym_8165 H D φ c) (v : aux_sym_8165 H' H φ' c') : aux_sym_8165 H' D (φ * φ') (aux_sym_4062 φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [aux_eq_lem_15563, mulVec_mulVec] using k)),
    fun _ _ => by simp only [aux_eq_lem_15563, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [aux_eq_lem_15563, ← mulVec_mulVec, aux_sym_5935, add_mulVec, u.hom, u.aux_sym_7755, v.aux_sym_7755, mulVec_zero, add_zero],
    fun ω k => (u.aux_sym_5619.1 ω k).elim fun ω' k => (v.aux_sym_5619.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.aux_sym_5619.2 ω k).elim fun ω' k => (u.aux_sym_5619.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem aux_sym_8165.exp (u : aux_sym_8165 H D φ c) (x : aux_sym_3583 H.n ℝ) : exp (ad D.L ℝ (aux_sym_4062 φ *ᵥ x)) * aux_sym_4062 φ = aux_sym_4062 φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (aux_sym_4062 φ *ᵥ x) ^ i * aux_sym_4062 φ = aux_sym_4062 φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (aux_sym_4062 φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (aux_sym_4062 φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((aux_sym_4062 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (aux_sym_192 (k i) v))
theorem eq_zero_of_linear_map_lem_9 (s : auxDef_194 H) {W : Set (aux_sym_3583 H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : aux_sym_3583 H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => eq_zero_of_linear_map_lem_17 fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (aux_sym_8218 x) v p, f, by rw [aux_eq_lem_11692, eq_of_matrix_linear_map_lem_13]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem aux_eq_lem_11312 (s : MatrixStruct4 D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ aux_sym_2962.AuxNs4467.aux_decl_187 H, aux_sym_4062 (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((aux_sym_4062 (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (aux_sym_2962.AuxNs4467.aux_sym_3501 _ y (aux_sym_4062 (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - aux_sym_4062 l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : aux_sym_4062 l *ᵥ (aux_sym_4062 φ *ᵥ _ + c) = aux_sym_4062 φ *ᵥ _ + c := (s.aux_sym_4418.subset ⟨_, (aux_sym_2952 (exp_mem_lem_11 (r • x))).2 y p, rfl⟩).2
        rw [aux_sym_8511, mulVec_add] at this
        simp only [mulVecLin_apply, show aux_sym_4062 (l * φ - φ) = aux_sym_4062 l * aux_sym_4062 φ - aux_sym_4062 φ from aux_eq_lem_15563 l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (eq_zero_of_linear_map_lem_9 s.hom.1 (W := {v ∈ aux_sym_2962.AuxNs4467.aux_decl_187 H | aux_sym_4062 (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨aux_sym_2962.AuxNs4467.aux_decl_323 x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (eq_of_matrix_linear_map_lem_13 f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (aux_eq_zero_lem_300 H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (aux_sym_2962.AuxNs4467.aux_mem_lem_1004 (D := H))
  rw [aux_eq_lem_10312, h _ ⟨aux_sym_2962.AuxNs4467.aux_decl_323 x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem mem_of_submodule_lem_127 {v : aux_sym_3583 D.n ℝ} {S : Set (aux_sym_5046 m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (aux_sym_3178 ρ v)) {W : Submodule ℝ (aux_sym_3583 D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (aux_sym_6863 ρ x)) → aux_sym_8218 x ∈ W) : v ∈ W :=
  (aux_lem_31391 (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (aux_sym_6863 ρ))).2 k (aux_lem_33201.2 fun f s p => aux_sym_6485 f v ▸
    (aux_lem_14866 f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (aux_lem_14866 f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem aux_sym_5146 : aux_sym_6650 ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem aux_eq_lem_13211 : aux_sym_92 ψ a = -a := (aux_sym_5146 p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem aux_eq_lem_3376 (v : aux_sym_3583 D.n ℝ) : aux_sym_92 ψ (aux_sym_3178 ρ v) = -aux_sym_3178 ρ v := (aux_sym_5146 p).iff.2 ((aux_lem_25425 p v).trans (mul_neg _ _).symm)
theorem aux_eq_lem_6972 (v : aux_sym_3583 D.n ℚ) : aux_sym_92 ψ (aux_sym_6863 ρ v) = -aux_sym_6863 ρ v := aux_injective_lem_345 (K := ℝ) (by rw [← aux_eq_lem_3455, map_neg, aux_lem_31049, aux_eq_lem_3376 p])
theorem aux_sym_1028 (x y : aux_sym_3583 D.n ℝ) : aux_sym_3178 ρ (ad D.L ℝ x *ᵥ y) = aux_sym_3178 ρ x * aux_sym_3178 ρ y - aux_sym_3178 ρ y * aux_sym_3178 ρ x := aux_eq_lem_3010 p x y
theorem aux_sym_6886 {y : aux_sym_3583 D.n ℝ} (k : AuxNs11 ρ ψ z y) : AuxNs30 ψ (aux_sym_3313 ρ z y) := fun x u => aux_decl_1016 k (by
  have : aux_sym_92 ψ (aux_sym_3313 ρ z y) = -aux_sym_3313 ρ z y := by
    rw [aux_sym_3313, map_add, map_smul, aux_eq_lem_11820, aux_eq_lem_3376 p, (aux_sym_5146 p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((aux_sym_5146 p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((aux_sym_5146 p).aux_sym_1126 this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem aux_decl_67 : ∃ ω ∈ auxDef_2239 D, (∀ v, aux_sym_3178 ρ (aux_sym_4062 ω *ᵥ v) = up ℝ a * up ℝ a * aux_sym_3178 ρ v) ∧ auxDef_2239 D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := aux_sym_3178 ρ ∘ₗ (aux_sym_4062 ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ aux_sym_3178 ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (sum_eq_lem_835 fun j => ω j i).symm.trans (congrArg aux_sym_1372 (k.2.1 i))
      simp only [aux_eq_lem_6269, map_mul] at this
      simpa [← aux_eq_lem_11820, aux_eq_lem_2489, ← mul_assoc] using! this), k.2.2⟩
variable (u : aux_sym_8165 H D φ c)
include u
theorem mem_of_matrix_submodule_lem_5 {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : aux_sym_8415 H₁ H ι N X) {W : Submodule ℝ (aux_sym_5046 m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ aux_sym_4062 ι *ᵥ aux_sym_8218 x) ∈ W) (v : aux_sym_3583 H.n ℝ) : aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, aux_sym_9003, aux_sym_6212⟩ := aux_decl_67 p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, aux_sym_3178 ρ v ∈ W → aux_sym_3178 ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (aux_sym_9003 v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine mem_of_submodule_lem_52 (W := W.comap (aux_sym_3178 ρ ∘ₗ (aux_sym_4062 φ).mulVecLin)) (fun x => show aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ aux_sym_8218 x) ∈ W from eq_of_matrix_lem_481 φ x ▸ aux_lem_31049 (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ aux_sym_6863 ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.aux_sym_5619.2 ω r
  show up ℝ (aux_sym_6863 ρ (φ *ᵥ _)) ∈ W
  rw [← aux_sym_192 w, aux_lem_31049, ← eq_of_matrix_lem_481, ← eq_of_matrix_lem_481, ← eq_of_matrix_lem_481]
  exact s _ (aux_sym_6212 r') _ (h y)
theorem aux_sym_4391 : ∀ y ∈ LinearMap.range (aux_sym_3178 ρ ∘ₗ (aux_sym_4062 φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (aux_sym_3178 ρ ∘ₗ (aux_sym_4062 φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, aux_sym_9003, -⟩ := aux_decl_67 p
  obtain ⟨ω', -, w⟩ := u.aux_sym_5619.1 ω o
  exact ⟨aux_sym_4062 ω' *ᵥ v, (congrArg _ (aux_sym_192 (by rw [← aux_eq_lem_15563, ← w, aux_eq_lem_15563]) v)).trans (aux_sym_9003 _)⟩
theorem aux_lem_25222 (v : aux_sym_3583 H.n ℝ) : Commute (aux_sym_3178 ρ c) (aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v)) := sub_eq_zero.1 ((aux_sym_1028 p _ _).symm.trans (by rw [u.aux_sym_7755, map_zero]))
theorem aux_sym_8240 (k : ∀ v, Commute (up ℝ f) (aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v))) {x : aux_sym_3583 H.n ℚ} (h : aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ aux_sym_8218 x) * up ℝ f ≠ 0) :
    ∀ v, aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (eq_zero_of_linear_map_lem_9 u.s (W := {v | aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, aux_sym_1028 p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ aux_sym_6863 ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show aux_sym_6863 ρ (φ *ᵥ _) * f = 0 by
      rw [← eq_of_matrix_linear_map_lem_13, ← aux_sym_6485, ← (aux_lem_14866 g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [eq_of_matrix_lem_481, ← aux_lem_31049, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem aux_decl_159 : ∀ β ∈ aux_sym_11009 H, ∃ h ∈ aux_sym_11009 D, ∃ A, Lift ρ ψ a h A ∧ h * aux_sym_4062 φ = aux_sym_4062 φ * β ∧
    ∀ y, (∀ v, Commute y (aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : aux_sym_5046 H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ aux_sym_11009 H, P β from
    k _ ⟨1, aux_mem_lem_1225, 1, aux_lem_411, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, aux_sym_1252⟩ => ⟨_, aux_mem_lem_2090 (exp_mem_lem_11 _) r, _, aux_lem_264 (exp_lem_3 p (aux_sym_4062 φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (aux_sym_1252 y s)⟩
  exact fun P o k => aux_lem_12049 isPreconnected_connectedComponentIn subset_rfl aux_mem_lem_1225 Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, aux_eq_lem_14178, mul_eq_one_comm.1 (L.exp_eq_lem_88 (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem aux_lem_3196 {y : aux_sym_3583 H.n ℝ} (hy : aux_sym_4062 φ *ᵥ y + c ∈ D.X) (k : AuxNs11 ρ ψ z (aux_sym_4062 φ *ᵥ y + c)) :
    aux_sym_10849 (Algebra.adjoin ℚ (aux_sym_4881 ρ a φ)).toSubmodule := aux_lem_18060 k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (aux_eq_lem_3069 p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(aux_sym_1372 ψ * w)) (aux_lem_6290 p (Commute.refl _) (aux_lem_7826 p _).symm).eq
  refine ⟨-aux_sym_3178 ρ (aux_sym_4062 φ *ᵥ aux_sym_2332 H.L y *ᵥ aux_sym_8218 (Pi.single i 1)), neg_mem (alg_hom_sum_mem_of_submodule_lem (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' aux_sym_4881 ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := aux_eq_lem_5410 p hy (aux_sym_4062 φ *ᵥ aux_sym_8218 (Pi.single i 1))
  simp only [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, aux_sym_5935, u.hom, u.aux_sym_7755, add_zero] at this
  simp only [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, aux_lem_31049, ← eq_of_matrix_lem_481]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (aux_lem_25425 p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(aux_sym_1372 ψ * w)) this)
omit u
variable (inj : Function.Injective (aux_sym_3178 ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (aux_sym_6987 : (aux_sym_9261 D.L ℤ).det ∣ q)
include inj q0 dq aux_sym_6987
theorem aux_lem_4007 {x : aux_sym_3583 D.n ℝ} (h : aux_sym_3178 ρ x ∈ Λ m) : ∃ y : aux_sym_3583 D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, aux_sym_8218 y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← aux_lem_31049, ← aux_sym_6485, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (aux_sym_5046 D.n ℝ) := {
    carrier := {T | ∀ v, aux_sym_3178 ρ v ∈ Λ m → aux_sym_3178 ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, aux_sym_3178 ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← aux_eq_lem_11820, aux_eq_lem_2489]; exact dq k
  have h_step_6638 : ∀ v, aux_sym_3178 ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => aux_sym_1028 p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (aux_sym_3178 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (aux_eq_lem_12967 q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => aux_sym_6929.AuxNs1318.aux_lem_7705 (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) aux_injective_lem_345).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (h_step_6638 _ (b k)) (h_step_6638 _ h)
      rwa [show q • Pi.single k 1 = aux_sym_8218 (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [aux_sym_8218, r], aux_eq_lem_11692, aux_eq_lem_11692,
        ← aux_eq_lem_15563] at this)))
  obtain ⟨s, hs⟩ := aux_sym_6987
  refine ⟨s • (aux_sym_9261 D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = aux_sym_9261 D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← trace_eq_lem_82, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (aux_sym_9261 D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show aux_sym_9261 D.L ℚ = (aux_sym_9261 D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have aux_sym_7858 : (((aux_sym_9261 D.L ℤ).adjugate *ᵥ w) i : ℚ) = (aux_sym_9261 D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have aux_sym_755 : (q : ℚ) = (aux_sym_9261 D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((aux_sym_9261 D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [aux_sym_7858, sq]; linear_combination -(q * x i) * aux_sym_755).trans (by simp [aux_sym_8218])
theorem eq_of_linear_map_lem_79 (aux_sym_4711 : ∀ x ∈ Λ m, q • aux_sym_92 ψ x ∈ Λ m) {N : ℕ} (aux_sym_3759 : 0 < N) {v : aux_sym_5046 m ℝ} (aux_sym_6589 : v ∈ Λ m) (h_step_37178 : G = 1 + (q ^ 4 * N) • v)
    (g1 : aux_sym_92 ψ G * G = 1) (h : ∀ x, G * aux_sym_3178 ρ x * aux_sym_92 ψ G ∈ LinearMap.range (aux_sym_3178 ρ)) :
    ∃ γ : aux_sym_5527 D.n, aux_sym_2711 N γ.1 1 ∧ aux_sym_10576 D.L (aux_sym_7426 ℝ γ) ∧ ∀ x, G * aux_sym_3178 ρ x * aux_sym_92 ψ G = aux_sym_3178 ρ (aux_sym_7426 ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : aux_sym_92 ψ G = 1 + (q ^ 3 * N) • q • aux_sym_92 ψ v := by rw [h_step_37178, map_add, (aux_sym_5146 p).aux_sym_62, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => aux_lem_4007 p inj q0 dq aux_sym_6987 (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem aux_sym_6589 (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (aux_sym_4711 v aux_sym_6589) _) : aux_sym_92 ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (aux_sym_4711 v aux_sym_6589)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← aux_eq_lem_11820, aux_eq_lem_2489, congrArg (· * aux_sym_1372 (ρ k) * aux_sym_92 ψ G) h_step_37178, add_mul, add_mul, one_mul,
      congrArg (aux_sym_1372 (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show aux_sym_1372 (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : aux_sym_5046 D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * aux_sym_3178 ρ x * aux_sym_92 ψ G = aux_sym_3178 ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, aux_sym_92 ψ G) ∘ₗ aux_sym_3178 ρ) (g := aux_sym_3178 ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : aux_sym_10576 D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, aux_sym_1028 p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (aux_sym_92 ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.aux_sym_9261 hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end aux_sym_6671.aux_sym_532
