module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank16

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField Module
open AuxNs3019.AuxNs6255 (AuxNs143 AuxNs19)

namespace AuxNs3900

def AuxNs2411 {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem AuxNs2411.mono {p : R[X][X]} {a b : ℕ} (h : AuxNs2411 p a) (hab : a ≤ b) : AuxNs2411 p b :=
  fun i => (h i).trans hab

theorem poly_lem_137 (c : R[X]) : AuxNs2411 (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem poly_lem_79 : AuxNs2411 (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem poly_lem_168 (b : ℕ) : AuxNs2411 (0 : R[X][X]) b := fun i => by simp

theorem poly_lem_149 (z : ℤ) : AuxNs2411 (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem AuxNs2411.add {p q : R[X][X]} {b : ℕ} (hp : AuxNs2411 p b) (hq : AuxNs2411 q b) :
    AuxNs2411 (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem AuxNs2411.aux_sym_60 {p q : R[X][X]} {b : ℕ} (hp : AuxNs2411 p b) (hq : AuxNs2411 q b) :
    AuxNs2411 (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem sum_mem_of_poly_finset_lem_2 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, AuxNs2411 (f i) b) :
    AuxNs2411 (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem AuxNs2411.mul {p q : R[X][X]} {a b : ℕ} (hp : AuxNs2411 p a) (hq : AuxNs2411 q b) :
    AuxNs2411 (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem sum_prod_mem_of_poly_lem {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, AuxNs2411 (f i) (b i)) : AuxNs2411 (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (poly_lem_137 (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem AuxNs2411.pow {p : R[X][X]} {a : ℕ} (hp : AuxNs2411 p a) (e : ℕ) : AuxNs2411 (p ^ e) (e * a) := by
  simpa using sum_prod_mem_of_poly_lem (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem det_card_of_poly_lem {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, AuxNs2411 (A i j) b) : AuxNs2411 A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine sum_mem_of_poly_finset_lem_2 _ _ fun σ _ => ?_
  have aux_sym_8200 := sum_prod_mem_of_poly_lem Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at aux_sym_8200
  simpa using (poly_lem_149 _).mul aux_sym_8200

theorem poly_det_le_lem {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := det_card_of_poly_lem (A.map C) fun i j => (poly_lem_137 (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem card_of_poly_matrix_lem {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : AuxNs2411 M.charpoly (Fintype.card n * b) := by
  refine det_card_of_poly_lem _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine AuxNs2411.aux_sym_60 ?_ ((poly_lem_137 _).mono (h i j))
  split_ifs
  · exact poly_lem_79.mono (Nat.zero_le _)
  · exact poly_lem_168 _

theorem poly_lem_129 (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : AuxNs2411 p b) (hm : p.natDegree ≤ m) :
    AuxNs2411 (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine sum_mem_of_poly_finset_lem_2 _ _ fun e he => ?_
  have hq : AuxNs2411 (C c * X) c.natDegree := by simpa using (poly_lem_137 c).mul poly_lem_79
  refine ((poly_lem_137 (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)

theorem alg_hom_aeval_eq_of_poly_lem_6 (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def polyMatrixDef_12 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem trace_aeval_eq_lem_2 (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (polyMatrixDef_12 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.fld_2087, mul_one, ← alg_hom_aeval_eq_of_poly_lem_6, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, polyMatrixDef_12, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← alg_hom_aeval_eq_of_poly_lem_6, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.aux_sym_4869 a ha, smul_zero]
  · simp

def matrixDef_68 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem aeval_eq_lem_156 : (polyMatrixDef_12 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * matrixDef_68 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, matrixDef_68 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.aux_sym_1202 a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, trace_aeval_eq_lem_2, Matrix.map_apply, mul_comm]

def polyDetDef : k[X] := (polyMatrixDef_12 𝓑).det

theorem matrix_aeval_lem :
    (polyMatrixDef_12 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (polyDetDef 𝓑) • matrixDef_68 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (polyMatrixDef_12 𝓑).adjugate.map ψ = ((polyMatrixDef_12 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have aux_sym_6395 : ψ (polyDetDef 𝓑) = ((polyMatrixDef_12 𝓑).map ψ).det := by
    rw [polyDetDef, RingHom.map_det, RingHom.mapMatrix_apply]
  change (polyMatrixDef_12 𝓑).adjugate.map ψ = ψ (polyDetDef 𝓑) • matrixDef_68 𝓑
  rw [hadj, aux_sym_6395]
  calc ((polyMatrixDef_12 𝓑).map ψ).adjugate = ((polyMatrixDef_12 𝓑).map ψ).adjugate * ((polyMatrixDef_12 𝓑).map ψ * matrixDef_68 𝓑) := by
        rw [show (polyMatrixDef_12 𝓑).map ψ * matrixDef_68 𝓑 = 1 from aeval_eq_lem_156 𝓑, Matrix.mul_one]
    _ = ((polyMatrixDef_12 𝓑).map ψ).det • matrixDef_68 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem aux_ne_zero_lem_837 : polyDetDef 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (aeval_eq_lem_156 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (polyMatrixDef_12 𝓑).det = polyDetDef 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem matrix_aeval_eq_lem (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (polyDetDef 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((polyMatrixDef_12 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (matrix_aeval_lem 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← alg_hom_aeval_eq_of_poly_lem_6, ← alg_hom_aeval_eq_of_poly_lem_6, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)

def sumDef_50 (c : 𝓑.AuxNs73 → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.AuxNs73, C (c a) * X ^ (a.2 : ℕ) * (polyMatrixDef_12 𝓑).adjugate l a.1

theorem aeval_sum_eq_lem_16 (c : 𝓑.AuxNs73 → k) :
    aeval 𝓑.t (polyDetDef 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (sumDef_50 𝓑 c l) * 𝓑.ω l := by
  simp only [sumDef_50, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := matrix_aeval_eq_lem 𝓑 a.1
  calc aeval 𝓑.t (polyDetDef 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (polyDetDef 𝓑) * 𝓑.dual a.1) := by
        rw [AuxNs3019.AuxNs6255.AuxNs143.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def matrixDef_21 (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem aeval_sum_eq_of_poly_lem_2 (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (matrixDef_21 𝓑 q a b) * 𝓑.ω b := by
  simp only [matrixDef_21, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem eval_eq_zero_of_matrix_ring_hom_lem {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) {D : ℕ}

theorem poly_le_lem_75 (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.poly_fld_10 l a b h
    have := hd l
    have := hd a
    omega

theorem poly_le_lem_24 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (polyMatrixDef_12 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact poly_le_lem_75 𝓑 hd l l' 0

theorem poly_matrix_le_lem_3 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((polyMatrixDef_12 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (poly_det_le_lem _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact poly_le_lem_24 𝓑 hd i j

theorem poly_le_lem_163 (hd : ∀ l, 𝓑.d l ≤ D) : (polyDetDef 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (poly_det_le_lem _ fun i j => poly_le_lem_24 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem poly_le_lem_143 (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.AuxNs73, (a.2 : ℕ) ≤ J)
    (c : 𝓑.AuxNs73 → k) (l : Fin (𝓑.m + 1)) : (sumDef_50 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact poly_matrix_le_lem_3 𝓑 hd l a.1

theorem poly_le_lem_42 (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (matrixDef_21 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (poly_le_lem_75 𝓑 hd l a b))

theorem aux_sym_1636 (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.AuxNs73 + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.AuxNs73 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end AuxNs3900

theorem aux_lem_2000 : AuxNs3900 := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, aux_sym_4595⟩ := hS k K hK t ht
  obtain ⟨-, h_step_26873, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.AuxNs73 = g := by rw [← hg, hgen aux_sym_4595]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ AuxNs3900.aux_sym_1636 𝓑 l
  have hj : ∀ a : 𝓑.AuxNs73, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h_step_26873 y hy)
  set Δ := AuxNs3900.polyDetDef 𝓑 with h_step_54219
  set M := AuxNs3900.matrixDef_21 𝓑 (AuxNs3900.sumDef_50 𝓑 c) with h_step_20107
  set G₀ := M.charpoly.comp (C Δ * X) with h_step_8344
  have hΔ : Δ ≠ 0 := AuxNs3900.aux_ne_zero_lem_837 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, AuxNs3900.aeval_sum_eq_lem_16, AuxNs3900.aeval_sum_eq_of_poly_lem_2]
  have hχ := AuxNs3900.eval_eq_zero_of_matrix_ring_hom_lem (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.fld_2087] using congrFun h 0) hz
  have aux_sym_5102 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_step_8344, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_step_35347 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_step_8344, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have h_step_1503 : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at h_step_35347
    omega
  have hcont : G₀.content ≠ 0 := fun h => h_step_1503 (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [aux_sym_5102] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, h_step_35347]
    omega
  · rw [natDegree_primPart, h_step_35347, hm]
  · rw [natDegree_primPart, h_step_35347]
    omega
  · have aux_sym_8282 : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at aux_sym_8282
        exact (mul_eq_zero.1 aux_sym_8282.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [aux_sym_8282, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      AuxNs3900.poly_le_lem_42 𝓑 hd _
        (AuxNs3900.poly_le_lem_143 𝓑 hd hj c) a b
    have h_step_16723 := AuxNs3900.card_of_poly_matrix_lem M hM
    rw [Fintype.card_fin] at h_step_16723
    have hG := AuxNs3900.poly_lem_129 M.charpoly Δ h_step_16723
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have h_step_42885 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := AuxNs3900.poly_le_lem_163 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end aux_sym_5167.aux_sym_9420
