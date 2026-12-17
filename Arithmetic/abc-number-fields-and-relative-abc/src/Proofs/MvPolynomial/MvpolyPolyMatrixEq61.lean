import Proofs.NumberField.NumberFieldMvpolyPoly130

section

noncomputable section
namespace aux_sym_5167.One
open Polynomial

namespace AuxNs2841

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem ring_hom_eq_of_poly_alg_hom_lem_4 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    polyDef_59 n (g.map (φ : R →+* S)) = (polyDef_59 n g).map (φ : R →+* S) := by
  ext i
  simp [polyDef_59, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem ring_hom_eq_of_poly_alg_hom_lem_2 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    aux_decl_775 n (g.map (φ : R →+* S)) = (aux_decl_775 n g).map φ := by
  ext i j
  simp only [aux_decl_775, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_eq_of_poly_matrix_lem_6 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem ring_hom_eq_of_poly_alg_hom_lem_3 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    polyAevalDef_10 n k (g.map (φ : R →+* S)) = (polyAevalDef_10 n k g).map (φ : R →+* S) := by
  rw [polyAevalDef_10, polyAevalDef_10, ring_hom_eq_of_poly_alg_hom_lem_4, ring_hom_eq_of_poly_alg_hom_lem_2, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_eq_of_poly_matrix_lem_6 (φ : R →+* S) _ _

theorem ring_hom_eq_of_poly_alg_hom_lem (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    aux_decl_197 n (g.map (φ : R →+* S)) = (aux_decl_197 n g).map φ := by
  induction n generalizing g with
  | zero => simp [aux_decl_197]
  | succ n ih =>
    simp only [aux_decl_197, List.map_append, List.map_map, List.map_flatMap, ring_hom_eq_of_poly_alg_hom_lem_4, ih,
      ring_hom_eq_of_poly_alg_hom_lem_3]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem eq_of_poly_lem_53 (n : ℕ) (g : R[X]) : (aux_decl_197 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [aux_decl_197]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (aux_decl_197 n q).length = m := fun q => by have := ih q; omega
    simp only [aux_decl_197, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem ring_hom_eq_of_alg_hom_lem_5 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    polySumDef (φ ∘ t) = (polySumDef t).map (φ : R →+* S) := by
  simp [polySumDef, Polynomial.map_add, Polynomial.map_sum]

theorem eq_of_alg_hom_lem_273 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    listDef_51 (φ ∘ t) = (listDef_51 t).map φ := by
  have h2 : (-1) ^ d * (polySumDef (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (polySumDef t).comp (1 - X)).map (φ : R →+* S) := by
    simp [ring_hom_eq_of_alg_hom_lem_5, Polynomial.map_mul, Polynomial.map_comp]
  rw [listDef_51, listDef_51, h2, ring_hom_eq_of_alg_hom_lem_5, ring_hom_eq_of_poly_alg_hom_lem, ring_hom_eq_of_poly_alg_hom_lem, List.map_append]

theorem aux_le_lem_4066 {d : ℕ} (t : Fin d → R) : (listDef_51 t).length ≤
    2 * (d + 1).factorial := by
  have h1 := eq_of_poly_lem_53 d (polySumDef t)
  have h2 := eq_of_poly_lem_53 d ((-1) ^ d * (polySumDef t).comp (1 - X))
  rw [listDef_51, List.length_append]
  omega

end AuxNs2841
end aux_sym_5167.One

end

end

section

noncomputable section
namespace aux_sym_5167.One
open Polynomial

namespace AuxNs3138

variable {σ : Type}

def AuxNs3868 (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem AuxNs3868.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : AuxNs3868 e p) (he : e ≤ e') :
    AuxNs3868 e' p := fun i => (h i).trans he

theorem of_mvpoly_lem_266 {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : AuxNs3868 e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem mvpoly_lem_217 (k : ℕ) : AuxNs3868 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem AuxNs3868.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : AuxNs3868 e p) (hq : AuxNs3868 e q) :
    AuxNs3868 e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem AuxNs3868.aux_sym_191 {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : AuxNs3868 e p) : AuxNs3868 e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem AuxNs3868.aux_sym_60 {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : AuxNs3868 e p) (hq : AuxNs3868 e q) :
    AuxNs3868 e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.aux_sym_191

theorem AuxNs3868.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : AuxNs3868 e p)
    (hq : AuxNs3868 f q) :
    AuxNs3868 (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem sum_mem_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, AuxNs3868 e (f i)) : AuxNs3868 e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem card_prod_mem_of_mvpoly_lem_3 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, AuxNs3868 e (f i)) : AuxNs3868 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_mvpoly_lem_266 (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem AuxNs3868.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : AuxNs3868 e p) (k : ℕ) :
    AuxNs3868 (k * e) (p ^ k) := by
  simpa using card_prod_mem_of_mvpoly_lem_3 (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem mvpoly_le_of_matrix_lem {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem mvpoly_le_of_matrix_lem_5 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mvpoly_le_of_matrix_lem _ _ ih hA i j

theorem of_mvpoly_matrix_lem_6 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : AuxNs3868 (n * e) A.charpoly := by
  have h_step_1308 : ∀ i j, AuxNs3868 e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine AuxNs3868.aux_sym_60 ?_ (of_mvpoly_lem_266 (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (mvpoly_lem_217 (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sum_mem_of_mvpoly_finset_lem_11 _ _ fun p _ => ?_
  have hp : AuxNs3868 (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using card_prod_mem_of_mvpoly_lem_3 Finset.univ _ fun i _ => h_step_1308 (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.aux_sym_191

theorem poly_le_of_mvpoly_matrix_lem_2 {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem poly_le_of_mvpoly_lem_6 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : AuxNs3868 δ g) : (polyDef_59 n g).natDegree ≤ n ∧
        AuxNs3868 δ (polyDef_59 n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [polyDef_59, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem mvpoly_le_lem_11 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : AuxNs3868 δ g)
    (i j : Fin n) :
    (aux_decl_775 n g i j).totalDegree ≤ δ := by
  simp only [aux_decl_775, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem of_mvpoly_lem_42 {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : AuxNs3868 δ g) (k : ℕ) :
    AuxNs3868 δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem poly_le_of_mvpoly_lem_15 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : AuxNs3868 δ g) (k : ℕ) :
    (polyAevalDef_10 n k g).natDegree ≤ n ∧ AuxNs3868 (n * ((n + 2) * δ)) (polyAevalDef_10 n k g) := by
  refine ⟨poly_le_of_mvpoly_matrix_lem_2 _, of_mvpoly_matrix_lem_6 _ fun i j => ?_⟩
  set M := aux_decl_775 n (polyDef_59 n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    mvpoly_le_lem_11 (poly_le_of_mvpoly_lem_6 hg hc).2
  have hh := of_mvpoly_lem_42 hc k
  have aux_sym_8921 : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans aux_sym_8921
  have := mvpoly_le_of_matrix_lem_5 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem mvpoly_le_of_poly_coeff_lem_5 (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ aux_decl_197 n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [aux_decl_197]
  | succ n ih =>
    intro s hs
    simp only [aux_decl_197, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := poly_le_of_mvpoly_lem_6 hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := poly_le_of_mvpoly_lem_15 hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem mvpoly_poly_le_lem_30 (d : ℕ) :
    (polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      AuxNs3868 1 (polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((mvpoly_lem_217 d).mono (Nat.zero_le 1)).add (sum_mem_of_mvpoly_finset_lem_11 _ _ fun i _ => ?_)
  simpa using (of_mvpoly_lem_266 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (mvpoly_lem_217 (σ := Fin d) i)

theorem mvpoly_poly_le_lem_57 (d : ℕ) :
    ((-1) ^ d * (polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      AuxNs3868 1 ((-1) ^ d * (polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : AuxNs3868 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvpoly_lem_217 (σ := Fin d) 0
    have h1 := mvpoly_lem_217 (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.aux_sym_60 h1
  have hs : AuxNs3868 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvpoly_lem_217 (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.aux_sym_191.pow d
  have h_step_23280 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (mvpoly_poly_le_lem_30 d).1 h_step_23280
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [polySumDef, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sum_mem_of_mvpoly_finset_lem_11 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (of_mvpoly_lem_266 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem mvpoly_le_lem_55 (d : ℕ) :
    ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [listDef_51, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact mvpoly_le_of_poly_coeff_lem_5 d 1 _ (mvpoly_poly_le_lem_30 d).1 (mvpoly_poly_le_lem_30 d).2 f hf
  · exact mvpoly_le_of_poly_coeff_lem_5 d 1 _ (mvpoly_poly_le_lem_57 d).1 (mvpoly_poly_le_lem_57 d).2 f hf

end AuxNs3138
end aux_sym_5167.One

end

end
