import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.Measure.MeasureMatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U.AuxNs4059
open aux_sym_9078 Matrix Complex aux_sym_9078.AuxNs6879
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def aux_sym_2926 (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem aux_eq_lem_14455 (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    aux_sym_2926 e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem aux_lem_1771 (A : Fin j → Matrix n n R) : (aux_sym_2926 e R A)ᵀ = aux_sym_2926 e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem aux_lem_20922 {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (aux_sym_2926 e R A).map f = aux_sym_2926 e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem aux_injective_lem_321 : Function.Injective (aux_sym_2926 e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [aux_eq_lem_14455] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem aux_lem_32661 {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (aux_sym_2926 e R A)⁻¹ = aux_sym_2926 e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (aux_sym_2926 e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem sum_eq_lem_715 (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem sum_eq_of_matrix_lem_51 (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ aux_sym_2926 e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [sum_eq_lem_715 e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, sum_eq_lem_715 e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, aux_eq_lem_14455, h.symm]) (by simp)]
  simp [dotProduct, mulVec, aux_eq_lem_14455]
theorem of_matrix_lem_282 {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (aux_sym_2926 e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((aux_lem_1771 e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [sum_eq_of_matrix_lem_51]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def aux_decl_150 (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : aux_sym_6975 g × Fin j ≃ aux_sym_6975 (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((aux_decl_150 g j).sumCongr (aux_decl_150 g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → AuxNs196 g R) →ₐ[R] AuxNs196 (j * g) R := aux_sym_2926 (e2 g j) R
theorem aux_eq_lem_1738 (τ : Fin j → aux_sym_3628 g) : aux_sym_3452 τ = aux_sym_2926 (aux_decl_150 g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem of_matrix_lem_92 (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (aux_sym_2926 (aux_decl_150 g j) R a) (aux_sym_2926 (aux_decl_150 g j) R b) (aux_sym_2926 (aux_decl_150 g j) R c) (aux_sym_2926 (aux_decl_150 g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem aux_eq_lem_10445 : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (of_matrix_lem_92 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem aux_iff_lem_1124 (A : Fin j → AuxNs196 g R) : aux_sym_2941 (φ R A) ↔ ∀ i, aux_sym_2941 (A i) := by
  rw [aux_sym_2941, aux_lem_1771, ← aux_eq_lem_10445, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (aux_injective_lem_321 _), funext_iff]; rfl
theorem aux_sym_10113 (A : Fin j → AuxNs196 g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := aux_lem_20922 _ _ Rat.cast_zero A
theorem aux_mem_lem_1202 {τ : Fin j → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g) : aux_sym_3452 τ ∈ aux_sym_5808 (j * g) :=
  ⟨(aux_lem_1771 (aux_decl_150 g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [aux_eq_lem_1738, aux_lem_20922 _ _ zero_im]; exact of_matrix_lem_282 _ fun i => (h i).2⟩
theorem aux_eq_lem_10365 {τ : Fin j → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g) : aux_sym_822 (aux_sym_3452 τ) = φ ℝ fun i => aux_sym_822 (τ i) := by
  refine Eq.trans ?_ (of_matrix_lem_92 _ _ _ _).symm
  rw [aux_sym_822, aux_eq_lem_1738, aux_lem_20922 _ _ zero_im, aux_lem_20922 _ _ zero_re, aux_lem_32661 _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def auxDef_10849 (γ : Fin j → aux_sym_5458 g) : aux_sym_5458 (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← aux_eq_lem_10445, aux_lem_1771, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem aux_eq_lem_2279 (aux_sym_1247 : AuxNs459) (γ : Fin j → aux_sym_5458 g) {τ : Fin j → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g) :
    aux_sym_47 (auxDef_10849 γ).1 (aux_sym_3452 τ) = aux_sym_3452 fun i => aux_sym_47 (γ i).1 (τ i) := by
  have e : (auxDef_10849 γ).1.map (Int.cast : ℤ → ℂ) = _ := (aux_lem_20922 _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (of_matrix_lem_92 _ _ _ _))
  rw [aux_sym_47, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, aux_eq_lem_1738, aux_eq_lem_1738]
  simp only [← map_mul, ← map_add]
  rw [aux_lem_32661, ← map_mul]
  · rfl
  · exact fun i => (((aux_sym_1247 g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem norm_sum_eq_of_complex_lem_11 {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem prod_eq_of_complex_lem_14 {τ : Fin j → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g) (y : aux_sym_6975 (j * g) → ℂ) :
    auxDef_12410 (aux_sym_3452 τ) y = ∏ i, auxDef_12410 (τ i) (y ∘ Sum.map (aux_sym_120 i) (aux_sym_120 i)) := by
  refine Eq.trans ?_ (norm_sum_eq_of_complex_lem_11 j _ fun i => norm_of_complex_lem_19 (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, aux_eq_lem_1738, sum_eq_of_matrix_lem_51, sum_eq_lem_715 (aux_decl_150 g j), sum_eq_lem_715 (aux_decl_150 g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem aux_sym_7739 (aux_sym_1247 : AuxNs459) : AuxNs4059 := fun _ _ => ⟨fun _ h => ⟨aux_mem_lem_1202 h, fun M c => by
    simp only [aux_sym_9136, aux_eq_lem_7111]; exact prod_eq_of_complex_lem_14 h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨aux_injective_lem_321 _, aux_iff_lem_1124⟩, aux_sym_10113, fun _ => aux_eq_lem_10365⟩, fun γ => ⟨auxDef_10849 γ, fun _ => aux_eq_lem_2279 aux_sym_1247 γ⟩⟩

theorem aux_lem_33201 (𝔩 : Lie g) (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_4713 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : aux_sym_6975 g × aux_sym_6975 g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : aux_sym_6975 g × aux_sym_6975 g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem aux_sym_7129 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : aux_sym_4713 𝔩 ≤ aux_sym_4713 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem aux_mem_lem_998 (𝔩 : Lie g) (A : AuxNs196 g ℚ) (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem aux_iff_lem_1886 {τ : Fin j → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g) (Y : Fin j → AuxNs196 g ℝ) :
    φ ℝ Y ∈ aux_sym_19 (aux_sym_3452 τ) ↔ ∀ i, Y i ∈ aux_sym_19 (τ i) := by
  show aux_sym_822 (aux_sym_3452 τ) * φ ℝ Y + φ ℝ Y * aux_sym_822 (aux_sym_3452 τ) = 0 ↔ _
  rw [aux_eq_lem_10365 h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (aux_injective_lem_321 _), funext_iff]; rfl

end aux_sym_3620.U.AuxNs4059
