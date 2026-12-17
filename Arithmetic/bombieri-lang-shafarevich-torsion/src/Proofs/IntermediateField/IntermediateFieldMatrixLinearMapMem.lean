import Proofs.Matrix.MatrixZmodComplexEq2
import Proofs.IntermediateField.IntermediateFieldPolyRingHomEq
import Proofs.Matrix.MatrixSubmoduleFinsetEq
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixDetLinearMap4
import Proofs.NumberField.NumberFieldMatrixComplex2
set_option autoImplicit false
noncomputable section
namespace aux_sym_3085.P.AuxNs3942
open Matrix aux_sym_1701 AuxNs2092.K aux_sym_9917 aux_sym_9716.P.AuxNs3812
open aux_sym_9716 (aux_sym_364 aux_sym_1428 eq_of_matrix_lem_185)
open aux_sym_9078 (aux_sym_6975 aux_sym_5808 aux_sym_9036 aux_sym_9137)
open AuxNs1944 (aux_sym_4014)
variable {h : ℕ} {W : aux_sym_9078.aux_sym_3628 h}

theorem aux_sym_3596 {e : aux_sym_4014 →+* ℂ} {ε θ c} (aux_sym_5355 : aux_sym_6412 e W c ε θ) {a b : aux_sym_9092 (Fin h)} (q : aux_sym_10744 4 ε θ a = aux_sym_10744 4 ε θ b) :
    a - b ∈ AuxStruct291 (Fin h) := by
  have v : ∀ a, AuxNs2092.K.aux_sym_317 4 W (aux_sym_152 a) = c • (e ∘ aux_sym_10744 4 ε θ a) := fun a => by
    rw [← aux_sym_2950.T.aux_sym_4814.aux_eq_lem_11672]
    funext i
    simp only [aux_sym_10744, aux_sym_5355.aux_sym_5344, ← aux_sym_5355.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := aux_sym_2950.T.aux_sym_4814.inj aux_sym_5355.sg (a := aux_sym_152 a) (a' := aux_sym_152 b) (c := 1) (by rw [one_smul, v, v, q])
  refine AuxNs4764.aux_iff_lem_1106.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (aux_sym_152 b) (aux_sym_5846 l), ← hl]
  ext <;> simp [aux_sym_152]

theorem aux_mem_lem_1969 {N N' : ℕ} (d : N ∣ N') {a : aux_sym_9092 (Fin h)} (ha : N • a ∈ AuxStruct291 (Fin h)) : N' • a ∈ AuxStruct291 (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem aux_sym_7916 {e : aux_sym_4014 →+* ℂ} {ε θ c} (aux_sym_5355 : aux_sym_6412 e W c ε θ) (k : IntermediateField ℚ aux_sym_4014)
    (H : ∀ (s : aux_sym_4014 ≃ₐ[k] aux_sym_4014) (N : ℕ), N ≠ 0 → ∃ U, aux_sym_2950.aux_decl_536 ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ AuxStruct291 (Fin h) → s ∘ aux_sym_10744 4 ε θ a = aux_sym_10744 4 ε θ (U a)) : aux_sym_9716.Over (k.map e.toRatAlgHom) W := by
  refine ⟨aux_sym_5355.sg, fun σ hσ => ?_⟩
  choose! U hU using H (aux_sym_9716.P.AuxNs451.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := aux_sym_6215 aux_sym_5355 (σ := σ) (fun x => aux_sym_9716.P.AuxNs451.eq_of_ring_hom_complex_lem_16 e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (aux_mem_lem_1969 (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (aux_mem_lem_1969 (d N) ha)).2 b (aux_mem_lem_1969 (d N) hb)⟩⟩)
    fun N N' n' aux_sym_4684 a ha => aux_sym_3596 aux_sym_5355 (((hU N (ne_zero_of_dvd_ne_zero n' aux_sym_4684)).2 a ha).symm.trans ((hU N' n').2 a (aux_mem_lem_1969 aux_sym_4684 ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : aux_sym_9078.aux_sym_345 (1 : aux_sym_9078.aux_sym_5458 h).1 = 1 := by
    ext i l
    simp [aux_sym_9078.aux_sym_345, one_apply]
  rw [(aux_sym_9078.aux_lem_15994 h).1, o]
  exact ((aux_sym_9078.aux_lem_15994 h).2.2.1 W).1

def aux_decl_24 (y : aux_sym_6975 h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem aux_eq_lem_12050 (a : V (Fin h)) : ∃ y, aux_decl_24 y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [aux_decl_24]⟩
theorem complex_eq_lem_519 (W : aux_sym_9078.aux_sym_3628 h) (y : aux_sym_6975 h → ℝ) : aux_sym_5201 W (aux_decl_24 y) = aux_sym_9036 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [aux_sym_5201, aux_decl_24, aux_sym_9036, AuxNs2092.K.aux_sym_822, mulVec, dotProduct, one_apply, add_comm]
theorem aux_eq_lem_3838 (x y : aux_sym_6975 h → ℝ) : sym (aux_decl_24 x) (aux_decl_24 y) = x ⬝ᵥ aux_sym_364 ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, aux_decl_24, J, dotProduct, mulVec, one_apply, add_comm]
theorem complex_injective_lem (s : W ∈ aux_sym_5808 h) : Function.Injective fun x : aux_sym_6975 h → ℝ => aux_sym_9036 W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := aux_sym_2950.T.aux_eq_lem_3945 s ((complex_eq_lem_519 W x).trans (e.trans (complex_eq_lem_519 W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem matrix_complex_eq_lem_17 : aux_sym_9036 W * (fromRows 1 0 : Matrix (aux_sym_6975 h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [aux_sym_9036, mul_apply, one_apply, apply_ite Complex.ofReal]

def aux_decl_389 (b : aux_sym_9078.AuxNs196 h ℤ) : aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h) := co.toLinearMap ∘ₗ (aux_sym_364 ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem aux_eq_lem_14496 (b : aux_sym_9078.AuxNs196 h ℤ) (y : aux_sym_6975 h → ℚ) : aux_decl_389 b (co y) = co (aux_sym_364 ℚ b *ᵥ y) := by simp [aux_decl_389]
def linearMapDef_58 : aux_sym_9078.AuxNs196 h ℤ →+ (aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h)) := .mk' aux_decl_389 fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, aux_eq_lem_14496, aux_eq_lem_14496, aux_eq_lem_14496, eq_of_matrix_lem_185, add_mulVec, map_add]
theorem aux_mem_lem_2737 (b : aux_sym_9078.AuxNs196 h ℤ) : ∀ l ∈ AuxStruct291 (Fin h), aux_decl_389 b l ∈ AuxStruct291 (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := aux_iff_lem_1416.1 m
  rw [aux_eq_lem_14496]
  exact aux_iff_lem_1416.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem eq_of_linear_map_lem_59 (y : aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h)) (hy : ∀ l ∈ AuxStruct291 (Fin h), y l ∈ AuxStruct291 (Fin h)) : ∃ a, aux_decl_389 a = y := by
  choose m hm using fun k : aux_sym_6975 h => aux_iff_lem_1416.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (aux_iff_lem_1416.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : aux_sym_364 ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [aux_eq_lem_14496, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem aux_lem_290 (s : W ∈ aux_sym_5808 h) {a : aux_sym_9078.AuxNs196 h ℤ} (l : matrixComplexDef_58 W W (aux_decl_389 a)) : aux_sym_364 ℝ a * -aux_sym_9078.aux_sym_822 W = -aux_sym_9078.aux_sym_822 W * aux_sym_364 ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact aux_sym_378 s (aux_eq_lem_14745 s) (complex_injective_lem s) (N := N) (D := 1) fun x => by rw [one_smul, ← complex_eq_lem_102, ← complex_eq_lem_102, ← aux_eq_lem_14496, hN]

theorem aux_eq_lem_9948 (s : W ∈ aux_sym_5808 h) {b : aux_sym_9078.AuxNs196 h ℤ} (c : aux_sym_364 ℝ b * -aux_sym_9078.aux_sym_822 W = -aux_sym_9078.aux_sym_822 W * aux_sym_364 ℝ b) :
    (aux_sym_364 ℝ b)ᵀ * aux_sym_9137 W * aux_sym_364 ℝ b = aux_sym_9137 W * aux_sym_364 ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← aux_sym_9716.P.AuxStruct228.aux_lem_9372 s, Matrix.mul_assoc (-aux_sym_9078.aux_sym_822 W)ᵀ, ← aux_sym_1428, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    aux_sym_1428, aux_sym_1428, ← Matrix.mul_assoc (aux_sym_364 ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem aux_sym_8430 (s : W ∈ aux_sym_5808 h) {b : aux_sym_9078.AuxNs196 h ℤ} {N : aux_sym_9078.aux_sym_3628 h} {C : ℝ} (c : aux_sym_364 ℝ b * -aux_sym_9078.aux_sym_822 W = -aux_sym_9078.aux_sym_822 W * aux_sym_364 ℝ b)
    (hN : ∀ x : aux_sym_6975 h → ℝ, (aux_sym_9036 W *ᵥ fun i => ((aux_sym_364 ℝ b *ᵥ x) i : ℂ)) = N *ᵥ aux_sym_9036 W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (aux_sym_364 ℝ b *ᵥ x) ⬝ᵥ aux_sym_9137 W *ᵥ (aux_sym_364 ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ aux_sym_9137 W *ᵥ x)) :
    (∀ a, aux_sym_5201 W (aux_sym_152 (aux_decl_389 b a)) = N *ᵥ aux_sym_5201 W (aux_sym_152 a)) ∧ ∀ a a' v v', aux_sym_5201 W a' = Complex.I • aux_sym_5201 W a →
      aux_sym_5201 W v = N *ᵥ aux_sym_5201 W a → aux_sym_5201 W v' = N *ᵥ aux_sym_5201 W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 aux_sym_7858 => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [aux_eq_lem_14496, complex_eq_lem_102, complex_eq_lem_102]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := aux_eq_lem_12050 a
  obtain ⟨x', rfl⟩ := aux_eq_lem_12050 a'
  obtain ⟨w, rfl⟩ := aux_eq_lem_12050 v
  obtain ⟨w', rfl⟩ := aux_eq_lem_12050 v'
  rw [complex_eq_lem_519, complex_eq_lem_519] at e1 e2 aux_sym_7858
  obtain rfl : x' = (-aux_sym_9078.aux_sym_822 W) *ᵥ x := complex_injective_lem s (e1.trans (by
    rw [← smul_mulVec, ← aux_eq_lem_14745 s, ← mulVec_mulVec]
    refine congrArg (aux_sym_9036 W *ᵥ ·) (funext fun i => ?_)
    generalize -aux_sym_9078.aux_sym_822 W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = aux_sym_364 ℝ b *ᵥ x := complex_injective_lem s (e2.trans (hN x).symm)
  obtain rfl : w' = aux_sym_364 ℝ b *ᵥ (-aux_sym_9078.aux_sym_822 W) *ᵥ x := complex_injective_lem s (aux_sym_7858.trans (hN _).symm)
  have q : ∀ z, sym (aux_decl_24 ((-aux_sym_9078.aux_sym_822 W) *ᵥ z)) (aux_decl_24 z) = z ⬝ᵥ aux_sym_9137 W *ᵥ z := fun z => by
    rw [aux_eq_lem_3838, ← aux_sym_9716.P.AuxStruct228.aux_lem_9372 s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end aux_sym_3085.P.AuxNs3942
