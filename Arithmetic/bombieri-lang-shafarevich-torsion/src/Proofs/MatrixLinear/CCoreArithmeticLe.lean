import Proofs.MatrixLinear.CCoreArithmeticNs2062
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.C
open MvPolynomial Module Matrix ArtinGaloisNs2890.PolynomialRingsNs1370
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight)
noncomputable section
variable {f : CoreArithmeticNs2062 2} {R n J m : ℕ} {ι : Fin 3 → CombinatoricsGraphNs8 1} {q : CombinatoricsGraphNs8 2} {A : Fin 2 → CombinatoricsGraphNs8 2}

theorem core_arithmetic_le_lem_1384 {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 h) hn le_rfl
theorem polynomial_rings_le_lem_1844 {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (abs_le_lem_1250 j k _).symm.trans_le (abs_le_lem_1406 _ (h.trans (Nat.le_add_right _ _)))
theorem val_mem_lem : IsMatrixLinearEqPred1446 := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (PolynomialRingsNs.ArtinGaloisNs82.deriv_sum_eq_lem_24 _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [ArtinGaloisNs2890.PolynomialRingsNs1370.comp, PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_eq_lem_3552, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [ArtinGaloisNs2890.PolynomialRingsNs1370.comp, PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_eq_lem_8762, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (PolynomialRingsNs.matrix_linear_eq_lem_5798 (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem abs_eq_lem (f : CoreArithmeticNs2062 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.abs_eq_lem_24, ← ih]; rfl
theorem matrix_linear_eq_lem_11338 (ι : Fin 3 → CombinatoricsGraphNs8 1) (t : MatrixLinearStruct196 1) (G : CombinatoricsGraphNs8 2) : eval (IsConvexMeasureExistsPred2 ι t) G = eval t (bind₁ ι G) := (ArtinGaloisNs2890.matrix_linear_eq_lem_13820 _ _ _).symm
theorem polynomial_rings_iff_of_mvpoly_poly_lem_2 (h : CoreArithmeticInjNs2 m ι q) {G : CombinatoricsGraphNs8 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (artin_galois_prop_of_mvpoly_poly_lem_186 ArtinGaloisStruct462 m ι q h).1 G (PolynomialRingsNs232.tot_deg_eq_lem_24 g n).1
theorem submodule_sum_iff_lem_2 {e : ℕ} (a : MatrixLinearNs2814 e A) (c : Fin 2 → ArtinGaloisStruct462) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ ArtinGaloisStruct462 e).smul_mem _ (a i)
theorem core_arithmetic_eq_lem_22818 (h : CoreArithmeticInjNs2 m ι q) {e : ℕ} (a : MatrixLinearNs2814 e A) : PolynomialRingsNs64 0 ι A ↔ IsSumExistsPred80 A q := by
  have k : ∀ c : Fin 2 → ArtinGaloisStruct462, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, linear_recurrence_eq_lem_476, x0, x1, core_arithmetic_le_lem_5742⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((polynomial_rings_iff_of_mvpoly_poly_lem_2 h (submodule_sum_iff_lem_2 a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans linear_recurrence_eq_lem_476))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (polynomial_rings_iff_of_mvpoly_poly_lem_2 h (submodule_sum_iff_lem_2 a _)).1 ((k _).trans (by simpa only [← e] using core_arithmetic_le_lem_5742))⟩
theorem lin_indep_tot_deg_le_lem (h : CoreArithmeticInjNs2 m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem PolynomialRingsNs64.le (h : CoreArithmeticInjNs2 m ι q) {e : ℕ} (a : MatrixLinearNs2814 e A) (i : LinearIndependent ArtinGaloisStruct462 A) (d : PolynomialRingsNs64 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (core_arithmetic_eq_lem_22818 h a).1 d
  ((lin_indep_tot_deg_le_lem h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (submodule_sum_iff_lem_2 a c).totalDegree_le
theorem CoreArithmeticNs812.log_card_sum_le_lem_2 (c : CoreArithmeticNs812 f R) {S : Finset ℕ} {G : CombinatoricsGraphNs8 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem CoreArithmeticNs812.card_le_lem_964 (c : CoreArithmeticNs812 f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).nat_deg_exists_lem_2)
theorem CoreArithmeticNs812.artin_galois_exists_lem_6 (c : CoreArithmeticNs812 f R) {S : Finset ℕ} {G : CombinatoricsGraphNs8 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.card_le_lem_964 S).trans (c.log_card_sum_le_lem_2 g fun j a => ⟨h j a, k j a⟩))
theorem MatrixLinearNs730.matrix_linear_le_lem_2436 (c : MatrixLinearNs730 f n J) : 0 < c.D := (c.pr 0).nat_deg_exists_lem_2.trans_le (c.le 0 (Nat.zero_le _))
theorem MatrixLinearNs730.core_arithmetic_eq_of_matrix_lem_476 (c : MatrixLinearNs730 f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.matrix_linear_le_lem_2338.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.matrix_linear_le_lem_2436)).trans c.matrix_linear_mem_of_mvpoly_poly_lem_134))
theorem MatrixLinearNs730.matrix_linear_exists_lem_1164 (c : MatrixLinearNs730 f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.core_arithmetic_eq_of_matrix_lem_476 ((tensorLiouvilleDef_134 2 k ((Le.coreArithmeticDef_56 d).pow (Le.coreArithmeticDef_56 h))).trans l)
theorem matrix_linear_exists_lem_1032 (f : CoreArithmeticNs2062 2) {k : ℕ} {y : MatrixLinearStruct196 2} (h : eval y (f.pow k).matrix_linear_eq_lem_128 = 0) : ∃ s, eval (f.matrix_linear_exists_lem_20^[s] y) f.matrix_linear_eq_lem_128 = 0 := by
  rw [f.matrix_det_abs_mem_lem, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.abs_eq_lem_822 s y ▸ ((f.pow s).matrix_linear_eq_lem_7390 y _).symm.trans h⟩

end
end PolynomialRingsNs1172.C
