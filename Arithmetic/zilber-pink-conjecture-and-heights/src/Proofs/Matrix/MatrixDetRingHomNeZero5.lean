import Proofs.MvPolynomial.MvpolyMatrixDetEq68
import Proofs.Matrix.MatrixDetSubmodule51
import Proofs.Matrix.MatrixSubmoduleLinearMapEq38
import Proofs.Matrix.MatrixRingHomComplexEq10

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.AuxNs5249 AuxNs6218
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_9036 aux_sym_1179 aux_sym_822)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_8656 AuxNs4330 auxDef_11792 aux_sym_7858 aux_sym_267 aux_sym_358)
open AuxNs1671.aux_sym_7646 (aux_decl_224 AuxNs5709)
open AuxNs1671.aux_sym_2591 (aux_sym_8154 aux_eq_lem_12518)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ x y : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) {A : aux_sym_5046 n ℝ}

theorem aux_sym_4725 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem det_norm_eq_lem_2 (l : aux_sym_9078.AuxNs382) {τ τ' : aux_sym_3628 g} (t : τ ∈ aux_sym_9078.aux_sym_5808 g) (t' : τ' ∈ aux_sym_9078.aux_sym_5808 g) {γ : AuxNs196 g ℝ} (d : γ.det ^ 2 = 1)
    (h : aux_sym_267 γ * aux_sym_267 (aux_sym_822 τ') = aux_sym_267 (aux_sym_822 τ) * aux_sym_267 γ) :
    ‖(aux_sym_9036 τ * aux_sym_267 γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, aux_sym_267 (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : aux_sym_9036 τ * aux_sym_267 γ * aux_sym_1179 τ' = 0 := by
    have := complex_eq_lem_296 t.1 (aux_lem_22712 ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← complex_eq_lem_189 t.1] at this
    have k : aux_sym_9036 τ * (aux_sym_267 (aux_sym_822 τ) * aux_sym_267 γ) * aux_sym_1179 τ' = I • (aux_sym_9036 τ * aux_sym_267 γ * aux_sym_1179 τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left aux_sym_4725
  generalize hm : aux_sym_9036 τ * aux_sym_267 γ * fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) = m
  have e1 : aux_sym_9036 τ * aux_sym_267 γ = m * aux_sym_9036 τ' := by
    rw [← fromCols_toCols (aux_sym_9036 τ * aux_sym_267 γ)] at z hm ⊢
    rw [aux_sym_1179, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [aux_sym_9036.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : aux_sym_3628 g, (aux_sym_9036 τ).map (starRingEnd ℂ) = aux_sym_9036 (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [aux_sym_9036, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (aux_sym_267 γ).map (starRingEnd ℂ) = aux_sym_267 γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : aux_sym_3628 g, (fromRows (aux_sym_9036 τ) (aux_sym_9036 (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [aux_sym_9036, aux_sym_9036, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • aux_sym_267 (τ.map im) from
      Matrix.ext fun i j => by simp [aux_sym_267, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have aux_sym_7858 : fromRows (aux_sym_9036 τ) (aux_sym_9036 (τ.map (starRingEnd ℂ))) * aux_sym_267 γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (aux_sym_9036 τ') (aux_sym_9036 (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have aux_sym_755 := congrArg (fun X => ‖det X‖) aux_sym_7858
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (aux_sym_267 γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at aux_sym_755
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g aux_sym_4725)) (by linarith)

theorem eq_of_matrix_lem_235 {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : aux_sym_267 X *ᵥ star x = star (aux_sym_267 X *ᵥ x) := by ext; simp [aux_sym_267, mulVec, dotProduct]
theorem complex_eq_lem_542 (m : μ ∈ aux_sym_94 D μ₀) : AuxNs49 D ℂ *ᵥ (μ + star μ) = -aux_decl_221 ℂ D.w := by
  obtain ⟨y, v, s, h, aux_sym_6589, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (complex_eq_lem_154 h aux_sym_6589 hs).1
  rw [← show μ = aux_sym_6220 D y v s from o, ← aux_eq_lem_6086 ofRealHom] at this
  erw [mulVec_add, ← aux_eq_lem_6086 ofRealHom, eq_of_matrix_lem_235, this]
  ext; simp [aux_sym_135, AuxNs1671.aux_decl_221]; ring
theorem aux_sym_8999 (h₀ : μ₀ ∈ aux_sym_8060 D) (h : auxDef_4889 D μ₀ A) (o : AuxNs49 D ℂ *ᵥ y = 0) : AuxNs49 D ℂ *ᵥ aux_sym_267 A *ᵥ y = 0 := by
  have p := complex_eq_lem_542 (mem_connectedComponentIn h₀)
  have p' := complex_eq_lem_542 (aux_mem_lem_2342 h (mem_connectedComponentIn h₀))
  rw [← eq_of_matrix_lem_235, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, AuxNs49 D ℂ *ᵥ x = -aux_decl_221 ℂ D.w → AuxNs49 D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(aux_sym_2134 x z).1, p, aux_eq_lem_14178, neg_mulVec, show ad D.L ℂ (aux_decl_221 ℂ D.w) *ᵥ _ = _ from aux_lem_419 z]; simp
  have d := aux_decl_456 (D := D) (ad D.L ℂ x *ᵥ aux_sym_918 D ℂ *ᵥ y)
  rw [k _ _ p, (aux_sym_2134 x _).2.1, p, (aux_lem_15571 (aux_sym_341 y)).1, (aux_lem_15571 (aux_sym_341 y)).2.1, aux_eq_lem_14178, neg_mulVec,
    show ad D.L ℂ (aux_decl_221 ℂ D.w) *ᵥ _ = _ from aux_sym_341 y, mulVec_zero] at d
  have s := add_mem (aux_sym_1112 (D := D) (ad D.L ℂ x *ᵥ aux_sym_918 D ℂ *ᵥ y)) (aux_sym_1112 y)
  rw [show y = aux_sym_3199 D ℂ *ᵥ ad D.L ℂ x *ᵥ aux_sym_918 D ℂ *ᵥ y + aux_sym_3199 D ℂ *ᵥ y - ad D.L ℂ x *ᵥ aux_sym_918 D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - aux_decl_456 (D := D) y, mulVec_sub, S.aux_sym_10901 h.2.2.1 s, (aux_iff_lem_921.1 h.2.1).aux_sym_1028, mulVec_sub, k _ _ p',
      (aux_sym_8228 s).1, sub_zero]
theorem aux_lem_1604 : aux_sym_3042 ℂ e.α *ᵥ x = 0 ↔ AuxNs49 D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => of_linear_map_lem_17 fun φ => by
    rw [← aux_eq_lem_6243, aux_eq_lem_4021, S.aux_eq_lem_3564, (aux_sym_7646.aux_iff_lem_1817 e).1 (by rw [← aux_eq_lem_13155, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => eq_zero_of_linear_map_lem_18 fun φ => by rw [aux_eq_lem_13155, aux_sym_7646.aux_iff_lem_1817, ← S.aux_eq_lem_3564, ← aux_eq_lem_4021, aux_eq_lem_6243, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem aux_eq_lem_4675 (x : aux_sym_3583 n ℂ) : aux_sym_3042 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (aux_sym_3042 ℂ e.α *ᵥ x) * aux_sym_3042 ℂ e.α :=
  aux_eq_lem_4159 fun y => by simpa only [mulVec_mulVec] using aux_sym_2591.aux_eq_lem_5909 e x y
theorem aux_sym_310 (h₀ : μ₀ ∈ aux_sym_8060 D) (h : auxDef_4889 D μ₀ A) : ∃ δ δ' : aux_sym_5046 B.D.n ℂ, aux_sym_3042 ℂ e.α * aux_sym_267 A = δ * aux_sym_3042 ℂ e.α ∧ δ * δ' = 1 ∧ aux_sym_10576 B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := aux_sym_7646.aux_decl_349 e
  replace hs : aux_sym_3042 ℂ e.α * aux_sym_3042 ℂ s = 1 := by rw [← eq_of_matrix_lem_643, hs, aux_eq_lem_9661]
  obtain ⟨hm, i⟩ : aux_sym_10576 D.L (aux_sym_267 A) ∧ aux_sym_267 A * aux_sym_267 A⁻¹ = 1 := aux_sym_2591.aux_sym_2239 h
  have al : aux_sym_3042 ℂ e.α * aux_sym_267 A = aux_sym_3042 ℂ e.α * aux_sym_267 A * aux_sym_3042 ℂ s * aux_sym_3042 ℂ e.α := aux_eq_lem_4159 fun v => by
    have := (aux_lem_1604 e).1 (show aux_sym_3042 ℂ e.α *ᵥ (v - aux_sym_3042 ℂ s *ᵥ aux_sym_3042 ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, aux_lem_1604, hm.aux_eq_lem_13733 i]
    exact aux_eq_lem_4159 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact aux_sym_8999 h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, aux_sym_3042 ℂ e.α * (aux_sym_267 A⁻¹ * aux_sym_3042 ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_267 A), i, Matrix.one_mul, hs]
  · have := aux_eq_lem_4675 e (aux_sym_3042 ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (aux_sym_267 A), hm, ← Matrix.mul_assoc, aux_eq_lem_4675]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, aux_sym_3042, aux_sym_267]

def aux_sym_5049 (x : aux_sym_3583 n ℂ) : aux_sym_8656 g r ℂ := of fun i j => (aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ x) i
theorem eq_of_complex_lem_316 {c a v S} (h : aux_sym_8154 e ℂ x = aux_sym_241 c a v S) : aux_sym_5049 e x = v := of_linear_map_lem_17 fun φ => Matrix.ext fun i j => by
  have := congrFun (aux_eq_lem_13155 φ (aux_decl_224 e j) x) i
  rw [aux_sym_7646.aux_lem_8259] at this
  exact this.trans ((congrFun₂ ((aux_sym_2591.aux_eq_lem_15335 e φ.toAddMonoidHom x).trans (aux_sym_2591.aux_eq_lem_14408 e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (AuxNs5249.aux_eq_lem_16263 ..))))
variable (a : AuxStruct182) (aux_sym_10918 : ∀ {x}, AuxNs49 D ℂ *ᵥ x = 0 → ∃ S, aux_sym_8154 e ℂ x = aux_sym_241 0 0 (aux_sym_5049 e x) S)
include a aux_sym_10918
theorem complex_eq_lem_620 (m : μ ∈ aux_sym_94 D μ₀) (o : AuxNs49 D ℂ *ᵥ x = 0) (j) :
    aux_sym_267 (aux_sym_822 (aux_sym_358 (e.σ μ).1)) *ᵥ aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ x = aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := aux_sym_10918 o
  have := (aux_eq_lem_12518 e ((2 * I) • μ) x).symm
  rw [map_smul, ← (aux_sym_2591.aux_sym_283 e m).2.2.2, (a.l.aux_sym_8447 g r _ (aux_sym_2591.aux_sym_283 e m).1).2.2.1, h, ((a.l.aux_sym_1008 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show aux_sym_2941 (aux_sym_267 (aux_sym_822 (aux_sym_358 (e.σ μ).1))) from aux_lem_22712 ofRealHom ((a.G.f.fld_267 g).1 _ (aux_sym_2591.aux_sym_283 e m).1.2).2.1) aux_sym_8210, aux_sym_8511, smul_mulVec] at this
  funext i
  have := congrFun₂ (eq_of_complex_lem_316 e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, aux_sym_5049, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem of_complex_lem_714 (o : AuxNs49 D ℂ *ᵥ x = 0) (o' : AuxNs49 D ℂ *ᵥ y = 0) (j) : (aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ y =
    2⁻¹ * aux_sym_8154 e ℂ (ad D.L ℂ x *ᵥ y) (aux_sym_7858 g r (.inr (.inl j))) (aux_sym_7858 g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := aux_sym_10918 o
  obtain ⟨S', h'⟩ := aux_sym_10918 o'
  rw [aux_eq_lem_12518, h, h', ((a.l.aux_sym_1008 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 aux_sym_8210 aux_sym_8210, show aux_sym_241 _ _ _ _ _ _ = aux_sym_6869 (aux_sym_5049 e x) (aux_sym_5049 e y) j j by simp [aux_sym_241, aux_sym_2832.aux_sym_7739],
    aux_sym_6869, Matrix.sub_apply, ← transpose_apply ((aux_sym_5049 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem aux_sym_9676 (h₀ : μ₀ ∈ aux_sym_8060 D) (h : auxDef_4889 D μ₀ A) : ∃ γ : AuxNs196 g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, AuxNs49 D ℂ *ᵥ x = 0 → aux_sym_5049 e (aux_sym_267 A *ᵥ x) = aux_sym_267 γ * aux_sym_5049 e x) ∧
    ∀ μ ∈ aux_sym_94 D μ₀, aux_sym_267 γ * aux_sym_267 (aux_sym_822 (aux_sym_358 (e.σ μ).1)) = aux_sym_267 (aux_sym_822 (aux_sym_358 (e.σ (aux_sym_267 A *ᵥ μ)).1)) * aux_sym_267 γ := by
  obtain ⟨F, hF⟩ := aux_sym_7646.aux_decl_695 e a
  obtain ⟨γ, eγ⟩ : ∃ γ : AuxNs196 g ℝ, aux_sym_267 γ = ∑ j, aux_sym_3042 ℂ (aux_decl_224 e j) * aux_sym_267 A * aux_sym_3042 ℂ (F j) :=
    ⟨∑ j, aux_sym_3042 ℝ (aux_decl_224 e j) * A * aux_sym_3042 ℝ (F j), by ext; simp [aux_sym_267, aux_sym_3042, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, aux_sym_3042 ℂ (aux_decl_224 e j) * aux_sym_3042 ℂ (F j) = 1 := by
    simp only [← eq_of_matrix_lem_643]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, aux_sym_3042 ℂ (F i) * aux_sym_3042 ℂ (aux_decl_224 e j) = if i = j then aux_sym_918 D ℂ else 0 := fun i j => by
    rw [← eq_of_matrix_lem_643, hF.2.2]
    split_ifs
    exacts [aux_eq_lem_4477, Matrix.map_zero _ Rat.cast_zero]
  have aux_sym_2616 : ∀ j v, aux_sym_3042 ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = aux_sym_918 D ℚ * F j from aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, (aux_lem_15571 (hF.2.1 j v)).2.1], eq_of_matrix_lem_643, aux_eq_lem_4477, ← mulVec_mulVec]
    exact aux_sym_341 _
  have aux_sym_9157 : ∀ j, aux_sym_3042 ℂ (aux_decl_224 e j) * aux_sym_918 D ℂ = aux_sym_3042 ℂ (aux_decl_224 e j) := fun j => by rw [← aux_eq_lem_4477, ← eq_of_matrix_lem_643, aux_sym_7646.aux_eq_lem_10443 e a]
  have gc : ∀ j x, AuxNs49 D ℂ *ᵥ x = 0 → aux_sym_267 γ *ᵥ aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ x = aux_sym_3042 ℂ (aux_decl_224 e j) *ᵥ aux_sym_267 A *ᵥ x := fun j x o => by
    conv_rhs => rw [← aux_decl_456 (D := D) x, o, zero_add, mulVec_add, S.aux_sym_10901 h.2.2.1 (aux_sym_1112 x), mulVec_add]
    rw [← aux_sym_9157, ← mulVec_mulVec (aux_sym_3199 D ℂ *ᵥ x), (aux_sym_8228 (aux_sym_1112 x)).2.1, mulVec_zero, add_zero, aux_sym_9157, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => aux_eq_lem_4159 fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (aux_lem_15571 (aux_sym_2616 j v)).1
    simp only [← mulVec_mulVec]
    rw [complex_eq_lem_620 e a aux_sym_10918 m o, gc _ _ o, complex_eq_lem_620 e a aux_sym_10918 (aux_mem_lem_2342 h m) (aux_sym_8999 h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (aux_sym_2134 _ _).1, o]; simp), mulVec_add (aux_sym_267 A), mulVec_smul, mulVec_smul, (aux_iff_lem_921.1 h.2.1).aux_sym_1028]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (aux_decl_224 e j * F j)ᵀ * -J (Fin g) ℚ * (aux_decl_224 e j * F j) = K
  have pd : (aux_sym_3042 ℝ K * aux_sym_822 (aux_sym_358 (e.σ μ₀).1)).PosDef := by
    convert aux_sym_7646.sum_lem_263 (aux_sym_7646.aux_lem_11738 e a m) (E := fun j => aux_sym_3042 ℝ (aux_decl_224 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show aux_sym_3042 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change aux_sym_3042 ℝ _ * _ = _
    rw [eq_of_matrix_lem_643 _ (aux_decl_224 e j * F j), eq_of_matrix_lem_643 _ (-J _ ℚ), aux_sym_7646.eq_of_matrix_lem_739, mul_assoc, hF.aux_eq_lem_9485 a h₀ m]
    simp only [mul_assoc]
  have aux_sym_5270 : (aux_sym_3042 ℂ K).det ≠ 0 := by
    rw [← eq_of_ring_hom_lem_161 ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have aux_sym_5336 : (aux_sym_267 γ)ᵀ * aux_sym_3042 ℂ K * aux_sym_267 γ = aux_sym_3042 ℂ K := by
    rw [← hK, show aux_sym_3042 ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => aux_lem_10768 fun x y => ?_
    have o := fun x => (aux_lem_15571 (aux_sym_2616 j x)).1
    have u : aux_sym_3042 ℂ (aux_decl_224 e j) * aux_sym_3042 ℂ (F j) * aux_sym_267 γ = aux_sym_3042 ℂ (aux_decl_224 e j) * aux_sym_267 A * aux_sym_3042 ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (aux_sym_3042 ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_9157], by simp [o.symm]]
    change _ ⬝ᵥ (_ * aux_sym_3042 ℂ _ * _) *ᵥ _ = _ ⬝ᵥ aux_sym_3042 ℂ _ *ᵥ _
    rw [eq_of_matrix_lem_643 _ (aux_decl_224 e j * F j), eq_of_matrix_lem_643 _ (-J _ ℚ), aux_sym_7646.eq_of_matrix_lem_739, show aux_sym_3042 ℂ (-J (Fin g) ℚ) = -aux_sym_3042 ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, aux_sym_7646.aux_eq_lem_15628, eq_of_matrix_lem_643, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (aux_sym_267 γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [of_complex_lem_714 e a aux_sym_10918 (o _) (o _), of_complex_lem_714 e a aux_sym_10918 (aux_sym_8999 h₀ h (o _)) (aux_sym_8999 h₀ h (o _)), ← (aux_iff_lem_921.1 h.2.1).aux_sym_1028, S.aux_sym_10901 h.2.2.1 (aux_sym_2047 (aux_sym_2616 j x) (aux_sym_2616 j y))]
  replace aux_sym_5336 := congrArg det aux_sym_5336
  rw [det_mul, det_mul, det_transpose, show (aux_sym_267 γ).det = γ.det from (ofRealHom.map_det _).symm] at aux_sym_5336
  exact_mod_cast mul_left_cancel₀ aux_sym_5270 (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination aux_sym_5336)
end AuxNs5875.AuxNs399
