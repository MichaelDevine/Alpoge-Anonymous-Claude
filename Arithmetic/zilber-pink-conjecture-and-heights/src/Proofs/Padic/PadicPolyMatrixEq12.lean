import Proofs.Polynomial.PolyMatrixDetLe23
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial
open L (aux_sym_10576)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : MatrixSumStruct n} {a b c : Type}
theorem aux_sym_192 [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem aux_decl_370 [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem aux_decl_282 (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem aux_eq_lem_5615 : (aux_sym_9261 L R).map f = aux_sym_9261 L S := by ext i j; simp [aux_sym_9261]
theorem aux_sym_6299 (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem aux_lem_419 : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem aux_sym_341 : (1 : aux_sym_5046 n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem aux_decl_976 (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem aux_eq_lem_189 (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem aux_eq_lem_15398 (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem aux_decl_40 : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem aux_eq_lem_2765 (i : Fin n) : f ∘ (Pi.single i 1 : aux_sym_3583 n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem aux_sym_378 (P : aux_sym_3583 n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : aux_sym_3583 n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem aux_lem_29620 {g : aux_sym_5046 n R} (h : aux_sym_10576 L g) : aux_sym_10576 L (g.map f) := aux_sym_378 _ (by simp [aux_sym_6671.L.aux_eq_zero_lem_1359]) (fun x y p q => by
    rw [mulVec_add, aux_sym_6671.L.aux_sym_5935, aux_sym_6671.L.aux_sym_5935, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, aux_sym_6671.L.aux_sym_8511, aux_sym_6671.L.aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, ← aux_eq_lem_2765 f, ← aux_sym_192, ← aux_decl_282, ← aux_decl_282, ← aux_decl_370, ← aux_decl_370, h]
theorem aux_sym_8248 {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : aux_sym_5046 n R} {N : aux_sym_5046 m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem aux_sym_47 {A : aux_sym_5046 n R} {μ : R} {y : aux_sym_3583 n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem aux_eq_lem_4159 [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : MatrixSumStruct n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem aux_sym_3596 {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem aux_sym_5879 {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem aux_iff_lem_396 {S : Set (aux_sym_5046 n K)} : g ∈ aux_decl_411 S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem aux_iff_lem_1168 {z : aux_sym_5046 n K} : g ∈ aux_decl_411 {z} ↔ z * g.1 = g.1 * z := by simp [aux_iff_lem_396]
theorem aux_iff_lem_665 {x : aux_sym_3583 n K} : g ∈ aux_decl_371 x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem aux_iff_lem_718 : g ∈ G L K ↔ aux_sym_10576 L g.1 ∧ ∀ z ∈ aux_sym_5619 L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.aux_decl_130 g.mul_inv⟩⟩) aux_iff_lem_396)
theorem aux_lem_18597 {z : aux_sym_5046 n K} (h : z ∈ aux_sym_5619 L K) : z.map f ∈ aux_sym_5619 L K' := aux_sym_378 _ (by simp [aux_sym_6671.L.aux_eq_zero_lem_1359]) (fun x y p q => by
    rw [aux_sym_6671.L.aux_sym_5935, mul_add, add_mul, p, q]) fun i t => by
  rw [aux_sym_6671.L.aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, ← aux_eq_lem_2765 f, ← aux_decl_282, ← aux_decl_370, ← aux_decl_370, h]
theorem eq_of_ring_hom_lem_118 (f : K →+* K') {A : aux_sym_5046 n K} (h : ∀ z ∈ aux_sym_5619 L K, z * A = A * z) : ∀ z ∈ aux_sym_5619 L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : aux_sym_5046 n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, aux_decl_282, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem aux_sym_5801 (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  aux_iff_lem_718.2 ⟨aux_lem_29620 f (aux_iff_lem_718.1 h).1, eq_of_ring_hom_lem_118 f (aux_iff_lem_718.1 h).2⟩
theorem aux_eq_lem_1350 {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) (a : aux_sym_3583 n K) : ad L K (z *ᵥ a) = z * ad L K a := aux_eq_lem_4159 fun y => by
  rw [aux_sym_6671.L.aux_eq_lem_10312, mulVec_mulVec, ← hz y, ← mulVec_mulVec, aux_sym_6671.L.aux_eq_lem_10312 y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem aux_eq_lem_10577 {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) : zᵀ * aux_sym_9261 L K = aux_sym_9261 L K * z := aux_sym_6671.L.aux_lem_10768 fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, aux_sym_6671.L.trace_eq_lem_82, aux_sym_6671.L.trace_eq_lem_82, aux_eq_lem_1350 hz, aux_eq_lem_1350 hz, hz x, mul_assoc]
theorem aux_iff_lem_1775 {h y : aux_sym_3583 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem aux_mem_lem_1498 {h y : aux_sym_3583 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem of_i_sup_lem {h : aux_sym_3583 n K} {I : ℤ → Prop} (P : aux_sym_3583 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : aux_sym_3583 n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem aux_lem_27012 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) (P : aux_sym_3583 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : aux_sym_3583 n K) : P y := of_i_sup_lem P z ad w (hz.ge Submodule.mem_top)
theorem aux_decl_456 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  aux_eq_lem_4159 (aux_lem_27012 hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem aux_lem_25887 {c c' : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) (hc : c ≤ c') : aux_sym_9732 L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem aux_lem_3856 {h y : aux_sym_3583 n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [aux_iff_lem_1775, aux_iff_lem_1775, ← aux_decl_282, ← aux_sym_192, ← map_intCast f, ← aux_eq_lem_15398]; exact ⟨aux_sym_3596 f, congrArg _⟩
theorem aux_lem_13674 {h y : aux_sym_3583 n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  of_i_sup_lem (f ∘ · ∈ lo L (f ∘ h) i) (by simp [aux_decl_40]) (fun x y p q => by simpa only [aux_eq_lem_189] using add_mem p q)
    (fun _ p _ q => aux_mem_lem_1498 p ((aux_lem_3856 f).2 q)) m
theorem mem_of_matrix_lem_18 {m : ℕ} {L' : MatrixSumStruct m} {A : Matrix (Fin m) (Fin n) K} {h y : aux_sym_3583 n K} {h' : aux_sym_3583 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [aux_iff_lem_1775] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem mem_of_matrix_lem_24 {m : ℕ} {L' : MatrixSumStruct m} {A : Matrix (Fin m) (Fin n) K} {h y : aux_sym_3583 n K} {h' : aux_sym_3583 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  of_i_sup_lem (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => aux_mem_lem_1498 p (mem_of_matrix_lem_18 e q)) p
theorem aux_mem_lem_1383 {h x y : aux_sym_3583 n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [aux_iff_lem_1775] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (aux_sym_6671.L.aux_eq_lem_5927 h x).symm, p, aux_sym_6671.L.aux_sym_8511, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem aux_sym_3266 {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := aux_le_lem_93 (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (aux_le_lem_6295 v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def aux_sym_874 (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem aeval_prod_eq_of_finset_lem (s : Finset ℤ) (μ : K) : aeval μ (aux_sym_874 s) = ∏ i ∈ s, (μ - i) := by simp [aux_sym_874, map_prod]
theorem aeval_i_sup_eq_zero_of_finset_lem (h : aux_sym_3583 n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (aux_sym_874 s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [aux_sym_874] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := aux_sym_874 s)
    have n0 : (aux_sym_874 s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, aeval_prod_eq_of_finset_lem]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show aux_sym_874 (insert a s) = (X - C (a : ℚ)) * aux_sym_874 s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (aux_sym_874 s).eval (a : ℚ) • y = aeval (ad L K h) (aux_sym_874 s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (aux_iff_lem_1775.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show aux_sym_874 s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * aux_sym_874 s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem finset_aeval_iff_lem {c : ℕ} {h : aux_sym_3583 n K} : aux_sym_9732 L c h ↔ aeval (ad L K h) (aux_sym_874 (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => aux_decl_456 z fun i m y p => by
    rw [aeval_eq_of_poly_lem_53 (aux_iff_lem_1775.1 p), aeval_prod_eq_of_finset_lem, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using aeval_i_sup_eq_zero_of_finset_lem h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem aeval_eq_of_poly_lem_10 (A : aux_sym_5046 n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : aux_sym_5046 n K →+* aux_sym_5046 n K').toRatAlgHom A p).symm
theorem aux_iff_lem_1896 {c : ℕ} {h : aux_sym_3583 n K} : aux_sym_9732 L c (f ∘ h) ↔ aux_sym_9732 L c h := by
  rw [finset_aeval_iff_lem, finset_aeval_iff_lem, ← aux_decl_282, ← aeval_eq_of_poly_lem_10, ← aux_lem_419 f]; exact ⟨aux_sym_5879 f, congrArg (Matrix.map · f)⟩
theorem aux_lem_9408 (c : ℕ) : aux_sym_9732 L c (0 : aux_sym_3583 n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : aux_sym_3583 n K)) (i := 0) (by simp) (aux_iff_lem_1775.2 (by simp [aux_sym_6671.L.aux_eq_zero_lem_1359]))
theorem aux_decl_478 {c : ℕ} {h : aux_sym_3583 n K} (z : aux_sym_9732 L c h) {M : aux_sym_5046 n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [aux_sym_47 (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [aux_eq_zero_lem_854 L z hi m]
theorem tor {c : ℕ} {x : aux_sym_3583 n K} (z : aux_sym_9732 L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := aux_decl_478 z (fun _ _ => aux_iff_lem_1775.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := aux_decl_478 z (fun _ _ => aux_iff_lem_1775.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := aux_decl_456 z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, aux_iff_lem_718.2 ⟨show aux_sym_10576 L (aeval (ad L K x) p) from aux_lem_27012 z _ (by simp [aux_sym_6671.L.aux_eq_zero_lem_1359]) (fun x y p q => by
    rw [mulVec_add, aux_sym_6671.L.aux_sym_5935, aux_sym_6671.L.aux_sym_5935, mul_add, add_mul, p, q]) fun i _ a m => aux_decl_456 z fun j _ y m' => ?_,
    fun M m => aux_sym_8248 (m x) p⟩, hp, fun M m => aux_sym_8248 m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (aux_mem_lem_1383 m m'), hp i a m, hp j y m', aux_sym_6671.L.aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem aux_lem_1771 {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {c c' : ℕ} {b : ℝ} (ok : AuxNs149 L v c b) (hπ : ∀ i, aux_sym_8736 v b (R.π i)) {a : aux_sym_3583 n K}
    (m : a ∈ T) (z : aux_sym_9732 L c' a) : AuxNs34 v (b * b) a := by
  have aux_sym_3389 := one_pos.le.trans (aux_ne_zero_lem_808 v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := aux_eq_lem_4159 fun y => by
    have := (R.aux_sym_7358 a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.aux_sym_7358 a m).2 i).1, smul_comm]
  have p : aux_sym_8736 v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine aux_le_lem_93 _ aux_sym_3389 fun i _ => ?_
    have := aeval_eq_of_poly_lem_53 ((R.aux_sym_7358 a m).2 i).1 (aux_sym_874 (Finset.Icc (-c') c'))
    rw [finset_aeval_iff_lem.1 z, zero_mulVec, aeval_prod_eq_of_finset_lem, eq_comm, smul_eq_zero_iff_left (R.aux_sym_3763 i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (aux_le_lem_6295 v t)).trans (hπ i j k)
  have q : AuxNs34 v (1 * b) (aux_sym_9261 L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (aux_sym_9261 L K *ᵥ a), aux_sym_6671.L.trace_eq_lem_82]
    exact aux_le_lem_93 _ (by positivity) fun i _ => (aux_lem_22698 v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le aux_sym_3389 i i
  have r : aux_sym_8736 v 1 (aux_sym_9261 L K).adjugate := fun i j => by
    rw [← aux_eq_lem_5615 (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact aux_le_lem_6295 v _
  intro i
  have s := r.aux_sym_317 q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (aux_le_lem_5052 v _)) aux_sym_3389)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s aux_sym_3389)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem aux_sym_8639 {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem aux_sym_887 (v : aux_sym_360 l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, aux_sym_8639 h]
theorem of_matrix_ring_hom_lem_6 (v : aux_sym_360 l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : AuxNs5577 q A) (σ : ℂ ≃+* ℂ) :
    aux_sym_8736 v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := aux_sym_3266 (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← aux_sym_887 v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end aux_sym_6671.aux_sym_6929.aux_sym_4990
