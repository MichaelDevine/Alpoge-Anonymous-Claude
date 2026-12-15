import Proofs.WittSubspace.OneSymbolsIdealNormIdeal

section

noncomputable section
namespace Arithmetic2.One
open Polynomial

namespace LinearRecurrenceNs68

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem linear_recurrence_eq_lem_846 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivDef_54 n (g.map (φ : R →+* S)) = (derivDef_54 n g).map (φ : R →+* S) := by
  ext i
  simp [derivDef_54, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem linear_recurrence_eq_lem_448 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    polyMatrixCoeffDef_2 n (g.map (φ : R →+* S)) = (polyMatrixCoeffDef_2 n g).map φ := by
  ext i j
  simp only [polyMatrixCoeffDef_2, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem linear_recurrence_eq_of_matrix_lem_38 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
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

theorem linear_recurrence_eq_lem_592 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    coeffAbsDef_4 n k (g.map (φ : R →+* S)) = (coeffAbsDef_4 n k g).map (φ : R →+* S) := by
  rw [coeffAbsDef_4, coeffAbsDef_4, linear_recurrence_eq_lem_846, linear_recurrence_eq_lem_448, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact linear_recurrence_eq_of_matrix_lem_38 (φ : R →+* S) _ _

theorem linear_recurrence_eq_lem_380 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    coeffAbsDef n (g.map (φ : R →+* S)) = (coeffAbsDef n g).map φ := by
  induction n generalizing g with
  | zero => simp [coeffAbsDef]
  | succ n ih =>
    simp only [coeffAbsDef, List.map_append, List.map_map, List.map_flatMap, linear_recurrence_eq_lem_846, ih,
      linear_recurrence_eq_lem_592]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem abs_exists_lem_116 (n : ℕ) (g : R[X]) : (coeffAbsDef n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [coeffAbsDef]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (coeffAbsDef n q).length = m := fun q => by have := ih q; omega
    simp only [coeffAbsDef, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem linear_recurrence_eq_lem_782 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    sumDef_18 (φ ∘ t) = (sumDef_18 t).map (φ : R →+* S) := by
  simp [sumDef_18, Polynomial.map_add, Polynomial.map_sum]

theorem linear_recurrence_eq_lem_922 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    linearRecurrenceDef_122 (φ ∘ t) = (linearRecurrenceDef_122 t).map φ := by
  have h2 : (-1) ^ d * (sumDef_18 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (sumDef_18 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [linear_recurrence_eq_lem_782, Polynomial.map_mul, Polynomial.map_comp]
  rw [linearRecurrenceDef_122, linearRecurrenceDef_122, h2, linear_recurrence_eq_lem_782, linear_recurrence_eq_lem_380, linear_recurrence_eq_lem_380, List.map_append]

theorem linear_recurrence_le_lem_44 {d : ℕ} (t : Fin d → R) : (linearRecurrenceDef_122 t).length ≤
    2 * (d + 1).factorial := by
  have h1 := abs_exists_lem_116 d (sumDef_18 t)
  have h2 := abs_exists_lem_116 d ((-1) ^ d * (sumDef_18 t).comp (1 - X))
  rw [linearRecurrenceDef_122, List.length_append]
  omega

end LinearRecurrenceNs68
end Arithmetic2.One

end

end

section

noncomputable section
namespace Arithmetic2.One
open Polynomial

namespace CombinatoricsGraphNs480

variable {σ : Type}

def CombinatoricsGraphNs596 (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem CombinatoricsGraphNs596.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CombinatoricsGraphNs596 e p) (he : e ≤ e') :
    CombinatoricsGraphNs596 e' p := fun i => (h i).trans he

theorem mvpoly_poly_coeff_eq_lem_144 {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CombinatoricsGraphNs596 e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem mvpoly_poly_coeff_lt_lem_22 (k : ℕ) : CombinatoricsGraphNs596 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem CombinatoricsGraphNs596.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CombinatoricsGraphNs596 e p) (hq : CombinatoricsGraphNs596 e q) :
    CombinatoricsGraphNs596 e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem CombinatoricsGraphNs596.mvpoly_poly_eq_lem_14 {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CombinatoricsGraphNs596 e p) : CombinatoricsGraphNs596 e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem CombinatoricsGraphNs596.core_arithmetic_prop_lem_12 {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CombinatoricsGraphNs596 e p) (hq : CombinatoricsGraphNs596 e q) :
    CombinatoricsGraphNs596 e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.mvpoly_poly_eq_lem_14

theorem CombinatoricsGraphNs596.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CombinatoricsGraphNs596 e p)
    (hq : CombinatoricsGraphNs596 f q) :
    CombinatoricsGraphNs596 (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem sum_mem_of_mvpoly_poly_lem_90 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CombinatoricsGraphNs596 e (f i)) : CombinatoricsGraphNs596 e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem card_prod_mem_of_mvpoly_poly_lem_6 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CombinatoricsGraphNs596 e (f i)) : CombinatoricsGraphNs596 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_coeff_eq_lem_144 (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CombinatoricsGraphNs596.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CombinatoricsGraphNs596 e p) (k : ℕ) :
    CombinatoricsGraphNs596 (k * e) (p ^ k) := by
  simpa using card_prod_mem_of_mvpoly_poly_lem_6 (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem tot_deg_le_of_mvpoly_poly_lem_24 {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem tot_deg_le_of_mvpoly_poly_lem_178 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact tot_deg_le_of_mvpoly_poly_lem_24 _ _ ih hA i j

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_24 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : CombinatoricsGraphNs596 (n * e) A.charpoly := by
  have h_step_hyp_1538 : ∀ i j, CombinatoricsGraphNs596 e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine CombinatoricsGraphNs596.core_arithmetic_prop_lem_12 ?_ (mvpoly_poly_coeff_eq_lem_144 (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (mvpoly_poly_coeff_lt_lem_22 (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sum_mem_of_mvpoly_poly_lem_90 _ _ fun p _ => ?_
  have hp : CombinatoricsGraphNs596 (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using card_prod_mem_of_mvpoly_poly_lem_6 Finset.univ _ fun i _ => h_step_hyp_1538 (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.mvpoly_poly_eq_lem_14

theorem nat_deg_le_of_mvpoly_poly_lem_38 {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem nat_deg_le_of_mvpoly_poly_lem_12 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CombinatoricsGraphNs596 δ g) : (derivDef_54 n g).natDegree ≤ n ∧
        CombinatoricsGraphNs596 δ (derivDef_54 n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [derivDef_54, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem tot_deg_le_of_mvpoly_poly_lem_8 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CombinatoricsGraphNs596 δ g)
    (i j : Fin n) :
    (polyMatrixCoeffDef_2 n g i j).totalDegree ≤ δ := by
  simp only [polyMatrixCoeffDef_2, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_12 {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CombinatoricsGraphNs596 δ g) (k : ℕ) :
    CombinatoricsGraphNs596 δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem nat_deg_le_of_mvpoly_poly_lem_28 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CombinatoricsGraphNs596 δ g) (k : ℕ) :
    (coeffAbsDef_4 n k g).natDegree ≤ n ∧ CombinatoricsGraphNs596 (n * ((n + 2) * δ)) (coeffAbsDef_4 n k g) := by
  refine ⟨nat_deg_le_of_mvpoly_poly_lem_38 _, combinatorics_graph_prop_of_mvpoly_poly_lem_24 _ fun i j => ?_⟩
  set M := polyMatrixCoeffDef_2 n (derivDef_54 n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    tot_deg_le_of_mvpoly_poly_lem_8 (nat_deg_le_of_mvpoly_poly_lem_12 hg hc).2
  have hh := combinatorics_graph_prop_of_mvpoly_poly_lem_12 hc k
  have IsPolyCoeffNatDegLePred6 : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans IsPolyCoeffNatDegLePred6
  have := tot_deg_le_of_mvpoly_poly_lem_178 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem tot_deg_le_of_mvpoly_poly_lem_214 (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ coeffAbsDef n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [coeffAbsDef]
  | succ n ih =>
    intro s hs
    simp only [coeffAbsDef, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := nat_deg_le_of_mvpoly_poly_lem_12 hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := nat_deg_le_of_mvpoly_poly_lem_28 hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem mvpoly_poly_nat_deg_le_lem_14 (d : ℕ) :
    (sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CombinatoricsGraphNs596 1 (sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((mvpoly_poly_coeff_lt_lem_22 d).mono (Nat.zero_le 1)).add (sum_mem_of_mvpoly_poly_lem_90 _ _ fun i _ => ?_)
  simpa using (mvpoly_poly_coeff_eq_lem_144 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (mvpoly_poly_coeff_lt_lem_22 (σ := Fin d) i)

theorem mvpoly_poly_nat_deg_le_lem_44 (d : ℕ) :
    ((-1) ^ d * (sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      CombinatoricsGraphNs596 1 ((-1) ^ d * (sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : CombinatoricsGraphNs596 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvpoly_poly_coeff_lt_lem_22 (σ := Fin d) 0
    have h1 := mvpoly_poly_coeff_lt_lem_22 (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.core_arithmetic_prop_lem_12 h1
  have hs : CombinatoricsGraphNs596 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := mvpoly_poly_coeff_lt_lem_22 (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.mvpoly_poly_eq_lem_14.pow d
  have h_val_hyp_146 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (mvpoly_poly_nat_deg_le_lem_14 d).1 h_val_hyp_146
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [sumDef_18, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (sum_mem_of_mvpoly_poly_lem_90 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (mvpoly_poly_coeff_eq_lem_144 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem mvpoly_poly_tot_deg_le_lem_42 (d : ℕ) :
    ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [linearRecurrenceDef_122, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact tot_deg_le_of_mvpoly_poly_lem_214 d 1 _ (mvpoly_poly_nat_deg_le_lem_14 d).1 (mvpoly_poly_nat_deg_le_lem_14 d).2 f hf
  · exact tot_deg_le_of_mvpoly_poly_lem_214 d 1 _ (mvpoly_poly_nat_deg_le_lem_44 d).1 (mvpoly_poly_nat_deg_le_lem_44 d).2 f hf

end CombinatoricsGraphNs480
end Arithmetic2.One

end

end
