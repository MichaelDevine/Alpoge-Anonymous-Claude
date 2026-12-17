import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.Matrix.MatrixDetSubmoduleEq54
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix Complex aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.L
variable {D : AuxStruct54} {s : AuxStruct242} {E : aux_sym_2504 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ}
  {c z : aux_sym_3583 s.s.N ℂ}

variable (s) in
theorem aux_sym_1573 : AuxStruct77 s.H s.μ ℂ := (⟨s.hH.1.aux_sym_9261.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : AuxStruct77 s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def aux_sym_65 : aux_sym_3583 s.s.N ℂ := I • (aux_sym_1573 s).h
theorem complex_eq_lem_664 : AuxNs307 s.H.L (aux_sym_65 s) ∧ complexDef_523 (aux_decl_427 s.H.L (aux_sym_65 s)) = AuxNs51 s.H (-s.μ) ℂ ∧ complexDef_267 (aux_decl_427 s.H.L (aux_sym_65 s)) = AuxNs51 s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((aux_sym_1573 s).w i); omega
  rw [AuxNs307, aux_decl_427, aux_sym_65, aux_sym_8511, AuxStruct77.aux_eq_lem_6403, smul_smul, I_mul_I, neg_one_smul]
  simp only [complexDef_523, complexDef_267, aux_sym_6867, AuxNs51, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem aux_decl_76 {n : ℕ} (L : MatrixSumStruct n) (c : aux_sym_3583 n ℂ) : (complexDef_523 (aux_decl_427 L c))ᵀ * aux_sym_9261 L ℂ = aux_sym_9261 L ℂ * complexDef_267 (aux_decl_427 L c) := by
  have a : (aux_decl_427 L c)ᵀ * aux_sym_9261 L ℂ = -(aux_sym_9261 L ℂ * aux_decl_427 L c) := by
    rw [aux_decl_427, transpose_smul, smul_mul_assoc, aux_eq_lem_351, mul_smul_comm, smul_neg]
  rw [complexDef_523, complexDef_267, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (aux_decl_427 L c)ᵀ * a - a * aux_decl_427 L c - a)
theorem aux_sym_8093 : aux_sym_10408 s.H.L (aux_sym_65 s) z ↔ AuxNs51 s.H (-s.μ) ℂ *ᵥ z = z := by rw [aux_sym_10408, complex_eq_lem_664.2.1]
theorem iff_of_complex_lem_32 {c' : aux_sym_3583 s.s.N ℂ} : complexDef_523 (aux_decl_427 s.H.L c') * complexDef_523 (aux_decl_427 s.H.L c) = complexDef_523 (aux_decl_427 s.H.L c) ↔
    complexDef_267 (aux_decl_427 s.H.L c) * complexDef_267 (aux_decl_427 s.H.L c') = complexDef_267 (aux_decl_427 s.H.L c) := by
  simpa only [one_mul, mul_one] using aux_decl_343 (g := 1) (g' := 1) (aux_sym_1573 s).k (aux_decl_76 _ c) (aux_decl_76 _ c') (by simp)
theorem aux_sym_2245 (aux_sym_3044 : AuxNs307 s.H.L c) : aux_sym_10408 s.H.L (aux_sym_65 s) (aux_sym_65 s - c) ↔ AuxNs51 s.H (-s.μ) ℂ * complexDef_523 (aux_decl_427 s.H.L c) = complexDef_523 (aux_decl_427 s.H.L c) ∧
    AuxNs51 s.H s.μ ℂ * complexDef_267 (aux_decl_427 s.H.L c) = AuxNs51 s.H s.μ ℂ := by
  have pp : ∀ {c}, AuxNs307 s.H.L c → ∀ v, aux_sym_10408 s.H.L c (complexDef_523 (aux_decl_427 s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [aux_sym_10408, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold AuxNs307 at h
    simp only [complexDef_523, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← complex_eq_lem_664.2.1, ← complex_eq_lem_664.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.aux_sym_1626 complex_eq_lem_664.1 aux_sym_3044 _).2 (pp aux_sym_3044 v)),
    iff_of_complex_lem_32.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.aux_sym_1626 complex_eq_lem_664.1 aux_sym_3044 _).1 (pp complex_eq_lem_664.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := iff_of_complex_lem_32.1 a
  have b' := iff_of_complex_lem_32.2 b
  have e : ad s.H.L ℂ (I • (aux_sym_65 s - c)) = complexDef_267 (aux_decl_427 s.H.L (aux_sym_65 s)) - complexDef_267 (aux_decl_427 s.H.L c) + (complexDef_523 (aux_decl_427 s.H.L c) - complexDef_523 (aux_decl_427 s.H.L (aux_sym_65 s))) := by
    rw [aux_sym_8511, aux_sym_6328, smul_sub, ← aux_decl_427, ← aux_decl_427]
    simp only [complexDef_523, complexDef_267]
    module
  rw [complex_eq_lem_664.2.1] at a b' e
  rw [complex_eq_lem_664.2.2] at a' b e
  have w := fun i => abs_le.1 ((aux_sym_1573 s).w i)
  suffices k : aux_sym_5458 s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (aux_sym_65 s - c))) from aux_sym_8093.2 (aux_eq_lem_5308 (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (aux_sym_1573 s).aux_sym_8367 k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine aux_sym_5458.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) AuxStruct26 a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) AuxStruct26 b).trans (sub_self _))) i j
    generalize AuxNs51 s.H s.μ ℂ - complexDef_267 (aux_decl_427 s.H.L c) = X at n h1 h2
    simp only [AuxNs51, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a AuxStruct26)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' AuxStruct26).trans (sub_self _))) i j
    generalize complexDef_523 (aux_decl_427 s.H.L c) - AuxNs51 s.H (-s.μ) ℂ = X at n h1 h2
    simp only [AuxNs51, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem aux_lem_23147 (a : aux_sym_10576 s.H.L q) (e : q * q' = 1) : AuxNs6441 s.H s.μ q ↔ aux_sym_10408 s.H.L (aux_sym_65 s) (aux_sym_65 s - q *ᵥ aux_sym_65 s) := by
  have e' := mul_eq_one_comm.1 e
  rw [aux_sym_2245 (a.aux_sym_3044 e complex_eq_lem_664.1), a.aux_decl_427 e, aux_eq_lem_11307 e', aux_eq_lem_10122 e', complex_eq_lem_664.2.1, complex_eq_lem_664.2.2, (aux_sym_1573 s).aux_iff_lem_1314]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure aux_sym_4509 : Prop where
  aux_sym_4847 : ∀ z, E *ᵥ S *ᵥ z = z
  aux_sym_10896 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ v = 0
theorem aux_sym_578 {v : aux_sym_3583 D.n ℂ} (k : ∀ z, z ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem aux_lem_7773 (u : Function.Surjective E.mulVec) (aux_sym_10896 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ v = 0) : ∃ S, aux_sym_4509 E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ aux_sym_9261 s.H.L ℂ *ᵥ z :=
    ⟨(aux_sym_9261 D.L ℂ)⁻¹ * (Eᵀ * aux_sym_9261 s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_7 D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (aux_sym_578 fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← aux_eq_lem_8861, t, aux_sym_10896, aux_eq_lem_8861, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (aux_sym_1573 s).aux_sym_1099 fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((trace_eq_lem_82 _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 _ w, as, mulVec_neg, as, mulVec_neg, as, e, aux_eq_zero_lem_1359]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], aux_sym_10896, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, aux_sym_10896, r'], ker⟩
namespace aux_sym_4509
variable (h : aux_sym_4509 E S)
include h
theorem aux_sym_6198 (z : aux_sym_3583 s.s.N ℂ) (v : aux_sym_3583 D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [aux_eq_lem_10312, h.as, aux_eq_lem_10312, mulVec_neg, neg_neg]
theorem aux_sym_3644 (m : y ∈ D.X) : S *ᵥ E *ᵥ aux_sym_135 y = aux_sym_135 y := sub_eq_zero.1 (aux_sym_578 fun z => by
  rw [trace_eq_lem_82, aux_sym_6328, (ext_iff_mulVec.2 fun v => by
    rw [h.aux_sym_6198, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.aux_sym_4847, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ aux_sym_135 y) = ad D.L ℂ (aux_sym_135 y)), sub_self,
    mul_zero, trace_zero])
theorem aux_eq_lem_7527 (a v : aux_sym_3583 D.n ℂ) : E *ᵥ complexDef_523 (aux_decl_427 D.L a) *ᵥ v = complexDef_523 (aux_decl_427 s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ complexDef_267 (aux_decl_427 D.L a) *ᵥ v = complexDef_267 (aux_decl_427 s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [complexDef_523, complexDef_267, aux_decl_427, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.aux_sym_10896, and_self]
theorem aux_eq_lem_1196 (y : aux_sym_3583 D.n ℝ) : complexDef_523 (aux_decl_427 s.H.L (E *ᵥ aux_sym_135 y)) * E = E * D.aux_sym_68 y ∧ complexDef_267 (aux_decl_427 s.H.L (E *ᵥ aux_sym_135 y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, aux_eq_lem_15987, aux_eq_lem_16556, h.aux_eq_lem_7527, implies_true, and_self]
theorem eq_of_complex_lem_627 (a : aux_sym_3583 D.n ℂ) (z : aux_sym_3583 s.s.N ℂ) : complexDef_523 (aux_decl_427 D.L a) *ᵥ S *ᵥ z = S *ᵥ complexDef_523 (aux_decl_427 s.H.L (E *ᵥ a)) *ᵥ z ∧
    complexDef_267 (aux_decl_427 D.L a) *ᵥ S *ᵥ z = S *ᵥ complexDef_267 (aux_decl_427 s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [complexDef_523, complexDef_267, aux_decl_427, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem aux_sym_3044 (m : y ∈ D.X) : AuxNs307 s.H.L (E *ᵥ aux_sym_135 y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (aux_lem_30361 (connectedComponentIn_subset _ _ m) : AuxNs307 D.L (aux_sym_135 y))
  simpa only [aux_decl_427, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.aux_sym_10896, h.aux_sym_4847] using this
theorem aux_decl_416 (a : aux_sym_10576 s.H.L q) (e : q * q' = 1) : aux_sym_4509 (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.aux_sym_4847, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.aux_sym_10896, a.aux_sym_1028]
  · simp only [← mulVec_mulVec, h.as, (a.aux_decl_130 e).aux_sym_1028]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end aux_sym_4509
theorem aux_iff_lem_1463 (m : y ∈ D.X) : AuxNs6498.Frame s.s y E ↔ (∃ S, aux_sym_4509 E S) ∧ aux_sym_10408 s.H.L (aux_sym_65 s) (aux_sym_65 s - E *ᵥ aux_sym_135 y) := by
  have aux_sym_2416 : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have aux_sym_6643 : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, aux_sym_4509 E S → (aux_sym_10408 s.H.L (aux_sym_65 s) (aux_sym_65 s - E *ᵥ aux_sym_135 y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.aux_sym_68 y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : aux_sym_5046 s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.aux_sym_4847 z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [aux_sym_2245 (h.aux_sym_3044 m), ← c (_ * complexDef_523 _), ← c (_ * complexDef_267 _), Matrix.mul_assoc, Matrix.mul_assoc, (h.aux_eq_lem_1196 y).1, (h.aux_eq_lem_1196 y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, AuxNs51, diagonal_mul, aux_sym_2416, aux_sym_6643] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [AuxNs6498.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := aux_lem_7773 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : aux_sym_5046 s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.aux_sym_4847])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.aux_sym_10896, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (aux_sym_2245 (h.aux_sym_3044 m)).1 u
  rw [← complex_eq_lem_664.2.2, ← iff_of_complex_lem_32, complex_eq_lem_664.2.1] at b
  rw [← (h.aux_eq_lem_1196 y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (aux_sym_1573 s).k, aux_eq_lem_1297, rank_mul_eq_right_of_isUnit_det _ _ (aux_sym_1573 s).k, AuxNs51, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [aux_sym_6643])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : aux_sym_5046 s.s.N ℂ) : aux_sym_5046 D.n ℂ := S * q * E + (1 - S * E)
theorem eq_of_complex_lem_373 (v : aux_sym_3583 D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem aux_lem_411 : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem aux_sym_4509.aux_eq_lem_4908 (h : aux_sym_4509 E S) (v : aux_sym_3583 D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [eq_of_complex_lem_373, mulVec_add, mulVec_sub, h.aux_sym_4847, sub_self, add_zero]
theorem aux_sym_4509.aux_lem_264 (h : aux_sym_4509 E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, eq_of_complex_lem_373, h.aux_eq_lem_4908, eq_of_complex_lem_373, eq_of_complex_lem_373, ← mulVec_mulVec, add_sub_cancel_left]
theorem aux_sym_4509.aux_lem_18847 (h : aux_sym_4509 E S) (a : aux_sym_10576 s.H.L q) : aux_sym_10576 D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, eq_of_complex_lem_373, aux_sym_5935, aux_sym_6328, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.aux_sym_6198, h.aux_sym_10896,
    h.aux_sym_4847, a.aux_sym_1028]
  abel
theorem aux_sym_4509.aux_lem_20500 (h : aux_sym_4509 E S) (f : aux_sym_10408 s.H.L (aux_sym_65 s) (aux_sym_65 s - E *ᵥ aux_sym_135 y)) (m : y ∈ D.X) (a : aux_sym_10576 s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ AuxNs6498.Frame s.s x (q' * E) ↔ N.complexDef_122 D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.aux_decl_416 (a.aux_decl_130 e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [aux_iff_lem_1463 k, and_iff_right ⟨_, h'⟩, aux_eq_lem_15987]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.aux_sym_1626 complex_eq_lem_664.1 (h'.aux_sym_3044 k) _).1 (f.aux_sym_60 u)))
    simp only [← mulVec_mulVec, c, ← (h.eq_of_complex_lem_627 _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.aux_sym_3644 k, ← add_zero (S *ᵥ _), ← sub_self (aux_sym_135 y), ← congrArg (aux_sym_135 y - ·) (h.aux_sym_3644 m),
      ← eq_of_complex_lem_373] at this
  · have := (a.aux_decl_130 e).up e' ((h.aux_eq_lem_7527 _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.aux_eq_lem_4908, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.aux_sym_60 ((f.aux_sym_1626 complex_eq_lem_664.1 (h.aux_sym_3044 m) _).2 ((this.aux_sym_1626 (h'.aux_sym_3044 k) (h.aux_sym_3044 m) _).1 this))

end aux_sym_6671.aux_sym_5162.Q
