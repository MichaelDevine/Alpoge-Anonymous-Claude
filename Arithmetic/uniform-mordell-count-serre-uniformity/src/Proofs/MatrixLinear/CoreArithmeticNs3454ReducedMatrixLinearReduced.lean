module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField Module
open Corollaries.Curves (CombinatoricsGraphNs10 LinearRecurrenceNs)

namespace MatrixLinearReducedNs2

def MatrixLinearReducedNs {R : Type*} [CommRing R] (p : R[X][X]) (b : ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ b

variable {R : Type*} [CommRing R]

theorem MatrixLinearReducedNs.mono {p : R[X][X]} {a b : ℕ} (h : MatrixLinearReducedNs p a) (hab : a ≤ b) : MatrixLinearReducedNs p b :=
  fun i => (h i).trans hab

theorem coeff_nat_deg_lt_lem_2 (c : R[X]) : MatrixLinearReducedNs (C c) c.natDegree := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp

theorem coeff_lt_lem_34 : MatrixLinearReducedNs (X : R[X][X]) 0 := by
  intro i
  rw [coeff_X]
  split_ifs <;> simp

theorem matrix_linear_eq_lem_13326 (b : ℕ) : MatrixLinearReducedNs (0 : R[X][X]) b := fun i => by simp

theorem coeff_lt_lem_62 (z : ℤ) : MatrixLinearReducedNs (z : R[X][X]) 0 := by
  intro i
  rw [← C_eq_intCast, coeff_C]
  split_ifs <;> simp

theorem MatrixLinearReducedNs.add {p q : R[X][X]} {b : ℕ} (hp : MatrixLinearReducedNs p b) (hq : MatrixLinearReducedNs q b) :
    MatrixLinearReducedNs (p + q) b := fun i => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

theorem MatrixLinearReducedNs.core_arithmetic_prop_lem_12 {p q : R[X][X]} {b : ℕ} (hp : MatrixLinearReducedNs p b) (hq : MatrixLinearReducedNs q b) :
    MatrixLinearReducedNs (p - q) b := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

theorem sum_mem_lem_234 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) {b : ℕ} (h : ∀ i ∈ s, MatrixLinearReducedNs (f i) b) :
    MatrixLinearReducedNs (∑ i ∈ s, f i) b := fun e => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi e

theorem MatrixLinearReducedNs.mul {p q : R[X][X]} {a b : ℕ} (hp : MatrixLinearReducedNs p a) (hq : MatrixLinearReducedNs q b) :
    MatrixLinearReducedNs (p * q) (a + b) := fun e => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem sum_prod_mem_lem_14 {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, MatrixLinearReducedNs (f i) (b i)) : MatrixLinearReducedNs (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (coeff_nat_deg_lt_lem_2 (1 : R[X])).mono (by simp)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MatrixLinearReducedNs.pow {p : R[X][X]} {a : ℕ} (hp : MatrixLinearReducedNs p a) (e : ℕ) : MatrixLinearReducedNs (p ^ e) (e * a) := by
  simpa using sum_prod_mem_lem_14 (Finset.range e) (fun _ => p) (fun _ => a) fun _ _ => hp

theorem det_card_prop_of_matrix_lem_6 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X][X]) {b : ℕ}
    (h : ∀ i j, MatrixLinearReducedNs (A i j) b) : MatrixLinearReducedNs A.det (Fintype.card n * b) := by
  rw [Matrix.det_apply']
  refine sum_mem_lem_234 _ _ fun σ _ => ?_
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_lem_14 Finset.univ (fun i => A (σ i) i) (fun _ => b) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at mvpoly_poly_tot_deg_le_lem_206
  simpa using (coeff_lt_lem_62 _).mul mvpoly_poly_tot_deg_le_lem_206

theorem det_nat_deg_le_of_poly_matrix_lem_2 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  have hd := det_card_prop_of_matrix_lem_6 (A.map C) fun i j => (coeff_nat_deg_lt_lem_2 (A i j)).mono (h i j)
  have he : (A.map C).det = C A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  simpa [he] using hd 0

theorem card_prop_of_matrix_nat_deg_lem {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) {b : ℕ}
    (h : ∀ i j, (M i j).natDegree ≤ b) : MatrixLinearReducedNs M.charpoly (Fintype.card n * b) := by
  refine det_card_prop_of_matrix_lem_6 _ fun i j => ?_
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine MatrixLinearReducedNs.core_arithmetic_prop_lem_12 ?_ ((coeff_nat_deg_lt_lem_2 _).mono (h i j))
  split_ifs
  · exact coeff_lt_lem_34.mono (Nat.zero_le _)
  · exact matrix_linear_eq_lem_13326 _

theorem nat_deg_prop_lem_18 (p : R[X][X]) (c : R[X]) {b m : ℕ} (hp : MatrixLinearReducedNs p b) (hm : p.natDegree ≤ m) :
    MatrixLinearReducedNs (p.comp (C c * X)) (b + m * c.natDegree) := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine sum_mem_lem_234 _ _ fun e he => ?_
  have hq : MatrixLinearReducedNs (C c * X) c.natDegree := by simpa using (coeff_nat_deg_lt_lem_2 c).mul coeff_lt_lem_34
  refine ((coeff_nat_deg_lt_lem_2 (p.coeff e)).mul (hq.pow e)).mono (add_le_add ?_ ?_)
  · exact (hp e)
  · exact Nat.mul_le_mul_right _ ((le_natDegree_of_mem_supp e he).trans hm)


section Reduced

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)

theorem artin_galois_eq_lem_2492 (p : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) = aeval 𝓑.t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

def matrixDef_866 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun l l' => ((𝓑.m + 1 : ℕ) : k[X]) * 𝓑.table l l' 0

theorem matrix_linear_eq_lem_7160 (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') = aeval (AdjoinSimple.gen k 𝓑.t) (matrixDef_866 𝓑 l l') := by
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.prop_fld_1652, mul_one, ← artin_galois_eq_lem_2492, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin, matrixDef_866, map_mul, map_natCast, nsmul_eq_mul, mul_comm]
  · intro a _ ha
    rw [← artin_galois_eq_lem_2492, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.prod_mem_lem_156 a ha, smul_zero]
  · simp

def matrixDef_184 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ := fun l l' => 𝓑.ω.repr (𝓑.dual l') l

theorem matrix_sum_eq_lem_200 : (matrixDef_866 𝓑).map (aeval (AdjoinSimple.gen k 𝓑.t)) * matrixDef_184 𝓑 = 1 := by
  refine Matrix.ext fun a l' => ?_
  have hsum : 𝓑.ω a * 𝓑.dual l' = ∑ l, matrixDef_184 𝓑 l l' • (𝓑.ω a * 𝓑.ω l) := by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul_comm _ _ _
  rw [Matrix.mul_apply, Matrix.one_apply, ← 𝓑.artin_galois_eq_lem_924 a l', hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul, matrix_linear_eq_lem_7160, Matrix.map_apply, mul_comm]

def detDef_16 : k[X] := (matrixDef_866 𝓑).det

theorem matrix_linear_eq_lem_7302 :
    (matrixDef_866 𝓑).adjugate.map (aeval (AdjoinSimple.gen k 𝓑.t)) =
      aeval (AdjoinSimple.gen k 𝓑.t) (detDef_16 𝓑) • matrixDef_184 𝓑 := by
  set ψ := (aeval (AdjoinSimple.gen k 𝓑.t) : k[X] →ₐ[k] k⟮𝓑.t⟯).toRingHom
  have hadj : (matrixDef_866 𝓑).adjugate.map ψ = ((matrixDef_866 𝓑).map ψ).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have diff_det_eq_of_matrix_lem_6 : ψ (detDef_16 𝓑) = ((matrixDef_866 𝓑).map ψ).det := by
    rw [detDef_16, RingHom.map_det, RingHom.mapMatrix_apply]
  change (matrixDef_866 𝓑).adjugate.map ψ = ψ (detDef_16 𝓑) • matrixDef_184 𝓑
  rw [hadj, diff_det_eq_of_matrix_lem_6]
  calc ((matrixDef_866 𝓑).map ψ).adjugate = ((matrixDef_866 𝓑).map ψ).adjugate * ((matrixDef_866 𝓑).map ψ * matrixDef_184 𝓑) := by
        rw [show (matrixDef_866 𝓑).map ψ * matrixDef_184 𝓑 = 1 from matrix_sum_eq_lem_200 𝓑, Matrix.mul_one]
    _ = ((matrixDef_866 𝓑).map ψ).det • matrixDef_184 𝓑 := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem matrix_linear_ne_zero_lem_596 : detDef_16 𝓑 ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (matrix_sum_eq_lem_200 𝓑)
  rw [Matrix.det_mul, Matrix.det_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    show (matrixDef_866 𝓑).det = detDef_16 𝓑 from rfl, h, map_zero, zero_mul] at h1
  exact zero_ne_one h1

theorem sum_eq_lem_2056 (l' : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (detDef_16 𝓑) * 𝓑.dual l' = ∑ l, aeval 𝓑.t ((matrixDef_866 𝓑).adjugate l l') * 𝓑.ω l := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrFun (congrFun (matrix_linear_eq_lem_7302 𝓑) l) l'
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← artin_galois_eq_lem_2492, ← artin_galois_eq_lem_2492, h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  rfl

end Reduced

section Element

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)

def mvpolyPolySuppDef_20 (c : 𝓑.WittSubspaceNs16 → k) (l : Fin (𝓑.m + 1)) : k[X] :=
  ∑ a : 𝓑.WittSubspaceNs16, C (c a) * X ^ (a.2 : ℕ) * (matrixDef_866 𝓑).adjugate l a.1

theorem sum_eq_lem_2392 (c : 𝓑.WittSubspaceNs16 → k) :
    aeval 𝓑.t (detDef_16 𝓑) * ∑ a, c a • 𝓑.s a = ∑ l, aeval 𝓑.t (mvpolyPolySuppDef_20 𝓑 c l) * 𝓑.ω l := by
  simp only [mvpolyPolySuppDef_20, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := sum_eq_lem_2056 𝓑 a.1
  calc aeval 𝓑.t (detDef_16 𝓑) * (c a • 𝓑.s a)
      = (algebraMap k K (c a) * 𝓑.t ^ (a.2 : ℕ)) * (aeval 𝓑.t (detDef_16 𝓑) * 𝓑.dual a.1) := by
        rw [Corollaries.Curves.CombinatoricsGraphNs10.s, Algebra.smul_def]; ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, aeval_C, map_pow, aeval_X]
        ring

def matrixSumDef_2 (q : Fin (𝓑.m + 1) → k[X]) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] :=
  fun a b => ∑ l, q l * 𝓑.table l a b

theorem sum_eq_lem_2314 (q : Fin (𝓑.m + 1) → k[X]) (a : Fin (𝓑.m + 1)) :
    (∑ l, aeval 𝓑.t (q l) * 𝓑.ω l) * 𝓑.ω a = ∑ b, aeval 𝓑.t (matrixSumDef_2 𝓑 q a b) * 𝓑.ω b := by
  simp only [matrixSumDef_2, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, 𝓑.mul_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Element

theorem matrix_linear_eq_zero_of_matrix_sum_lem_2 {A F : Type*} [CommRing A] [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (f : A →+* F) (M : Matrix n n A) (z : F) (w : n → F) (hw : w ≠ 0)
    (h : ∀ a, z * w a = ∑ b, f (M a b) * w b) : M.charpoly.eval₂ f z = 0 := by
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, funext fun a => ?_⟩
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero, h a]
  simp [Matrix.mulVec, dotProduct]

section Degrees

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) {D : ℕ}

theorem nat_deg_le_lem_110 (hd : ∀ l, 𝓑.d l ≤ D) (l a b : Fin (𝓑.m + 1)) :
    (𝓑.table l a b).natDegree ≤ 2 * D := by
  by_cases h : 𝓑.table l a b = 0
  · simp [h]
  · have := 𝓑.nat_deg_ne_zero_fld l a b h
    have := hd l
    have := hd a
    omega

theorem nat_deg_le_lem_32 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    (matrixDef_866 𝓑 l l').natDegree ≤ 2 * D := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact nat_deg_le_lem_110 𝓑 hd l l' 0

theorem nat_deg_le_lem_280 (hd : ∀ l, 𝓑.d l ≤ D) (l l' : Fin (𝓑.m + 1)) :
    ((matrixDef_866 𝓑).adjugate l l').natDegree ≤ (𝓑.m + 1) * (2 * D) := by
  rw [Matrix.adjugate_apply]
  refine (det_nat_deg_le_of_poly_matrix_lem_2 _ fun i j => ?_).trans (by rw [Fintype.card_fin])
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact nat_deg_le_lem_32 𝓑 hd i j

theorem card_nat_deg_le_lem_14 (hd : ∀ l, 𝓑.d l ≤ D) : (detDef_16 𝓑).natDegree ≤ (𝓑.m + 1) * (2 * D) :=
  (det_nat_deg_le_of_poly_matrix_lem_2 _ fun i j => nat_deg_le_lem_32 𝓑 hd i j).trans (by rw [Fintype.card_fin])

theorem nat_deg_le_lem_222 (hd : ∀ l, 𝓑.d l ≤ D) {J : ℕ} (hj : ∀ a : 𝓑.WittSubspaceNs16, (a.2 : ℕ) ≤ J)
    (c : 𝓑.WittSubspaceNs16 → k) (l : Fin (𝓑.m + 1)) : (mvpolyPolySuppDef_20 𝓑 c l).natDegree ≤ J + (𝓑.m + 1) * (2 * D) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (hj a)
  · exact nat_deg_le_lem_280 𝓑 hd l a.1

theorem nat_deg_le_lem_58 (hd : ∀ l, 𝓑.d l ≤ D) {Q : ℕ} (q : Fin (𝓑.m + 1) → k[X])
    (hq : ∀ l, (q l).natDegree ≤ Q) (a b : Fin (𝓑.m + 1)) : (matrixSumDef_2 𝓑 q a b).natDegree ≤ Q + 2 * D :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_mul_le.trans (add_le_add (hq l) (nat_deg_le_lem_110 𝓑 hd l a b))

theorem card_le_lem_162 (l : Fin (𝓑.m + 1)) : 𝓑.d l ≤ Fintype.card 𝓑.WittSubspaceNs16 + 1 := by
  have h : 𝓑.d l - 1 ≤ Fintype.card 𝓑.WittSubspaceNs16 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := fun l => 𝓑.d l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  omega

end Degrees

end MatrixLinearReducedNs2

theorem matrix_linear_eq_lem_812 : MatrixLinearReducedNs2 := by
  intro hS hF g m
  refine ⟨m + m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) + m * (m * (2 * (g + 1))), ?_⟩
  intro k K _ _ _ _ hK hg t y ht hm hy hadj
  classical
  obtain ⟨𝓑, rfl, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hS k K hK t ht
  obtain ⟨-, h_mem_hyp_2074, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.WittSubspaceNs16 = g := by rw [← hg, hgen polynomial_rings_eq_of_mvpoly_poly_lem_560]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ MatrixLinearReducedNs2.card_le_lem_162 𝓑 l
  have hj : ∀ a : 𝓑.WittSubspaceNs16, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h_mem_hyp_2074 y hy)
  set Δ := MatrixLinearReducedNs2.detDef_16 𝓑 with h_step_hyp_61278
  set M := MatrixLinearReducedNs2.matrixSumDef_2 𝓑 (MatrixLinearReducedNs2.mvpolyPolySuppDef_20 𝓑 c) with h_step_hyp_22732
  set G₀ := M.charpoly.comp (C Δ * X) with h_step_hyp_9498
  have hΔ : Δ ≠ 0 := MatrixLinearReducedNs2.matrix_linear_ne_zero_lem_596 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, MatrixLinearReducedNs2.sum_eq_lem_2392, MatrixLinearReducedNs2.sum_eq_lem_2314]
  have hχ := MatrixLinearReducedNs2.matrix_linear_eq_zero_of_matrix_sum_lem_2 (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _ (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.prop_fld_1652] using congrFun h 0) hz
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_step_hyp_9498, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_nat_deg_hyp_50 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_step_hyp_9498, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_C_mul_X Δ hΔ,
      mul_one]
  have h_ne_zero_hyp_56 : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at h_nat_deg_hyp_50
    omega
  have hcont : G₀.content ≠ 0 := fun h => h_ne_zero_hyp_56 (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, h_nat_deg_hyp_50]
    omega
  · rw [natDegree_primPart, h_nat_deg_hyp_50, hm]
  · rw [natDegree_primPart, h_nat_deg_hyp_50]
    omega
  · have matrix_linear_eq_lem_10524 : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at matrix_linear_eq_lem_10524
        exact (mul_eq_zero.1 matrix_linear_eq_lem_10524.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [matrix_linear_eq_lem_10524, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      MatrixLinearReducedNs2.nat_deg_le_lem_58 𝓑 hd _
        (MatrixLinearReducedNs2.nat_deg_le_lem_222 𝓑 hd hj c) a b
    have h_step_hyp_18932 := MatrixLinearReducedNs2.card_prop_of_matrix_nat_deg_lem M hM
    rw [Fintype.card_fin] at h_step_hyp_18932
    have hG := MatrixLinearReducedNs2.nat_deg_prop_lem_18 M.charpoly Δ h_step_hyp_18932
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) i
    have h_nat_deg_le_hyp_90 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * (g + 1)) := MatrixLinearReducedNs2.card_nat_deg_le_lem_14 𝓑 hd
    calc (G₀.coeff i).natDegree
        ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) + (𝓑.m + 1) * Δ.natDegree := hG
      _ ≤ (𝓑.m + 1) * (g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1)) +
            (𝓑.m + 1) * ((𝓑.m + 1) * (2 * (g + 1))) := by gcongr
      _ ≤ _ := by
        rw [add_assoc (𝓑.m + 1)]
        exact Nat.le_add_left _ _

end Arithmetic2.CoreArithmeticNs3454
