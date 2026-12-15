import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial Module V.SchemeSetting

namespace MatrixLinearNs474

variable {K : Type} [Field K] [CharZero K]

def MatrixLinearNs82 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def MatrixLinearNs2196 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem core_arithmetic_eq_lem_184 (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem ideal_prop_lem {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem matrix_linear_eq_lem_3520 {y : K} (h : y ∈ A) : MatrixLinearNs82 A q y :=
  ⟨1, core_arithmetic_eq_lem_184 q, by simpa using h⟩

theorem MatrixLinearNs82.mul {y y' : K} (h : MatrixLinearNs82 A q y) (h' : MatrixLinearNs82 A q y') : MatrixLinearNs82 A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_val_eq_hyp_4⟩ := h'
  refine ⟨s * s', ideal_prop_lem hs hs', ?_⟩
  have := A.mul_mem hsy h_val_eq_hyp_4
  push_cast
  convert this using 1
  ring

theorem prod_mem_lem_94 {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, MatrixLinearNs82 A q (y i)) :
    MatrixLinearNs82 A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (matrix_linear_eq_lem_3520 A.one_mem) h

theorem submodule_eq_lem_380 {L : Submodule A K} {y : K} (h : y ∈ L) : MatrixLinearNs2196 A q L y :=
  ⟨1, core_arithmetic_eq_lem_184 q, by simpa using h⟩

theorem MatrixLinearNs2196.add {L : Submodule A K} {y y' : K} (h : MatrixLinearNs2196 A q L y)
    (h' : MatrixLinearNs2196 A q L y') : MatrixLinearNs2196 A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_val_eq_hyp_4⟩ := h'
  refine ⟨s * s', ideal_prop_lem hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s h_val_eq_hyp_4)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem MatrixLinearNs2196.mul {L : Submodule A K} {c y : K} (hc : MatrixLinearNs82 A q c) (h : MatrixLinearNs2196 A q L y) :
    MatrixLinearNs2196 A q L (c * y) := by
  obtain ⟨s, hs, mvpoly_poly_supp_mem_lem_114⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', ideal_prop_lem hs hs', ?_⟩
  have := L.smul_mem (⟨_, mvpoly_poly_supp_mem_lem_114⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem sum_mem_of_submodule_lem_16 {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, MatrixLinearNs2196 A q L (y i)) : MatrixLinearNs2196 A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (submodule_eq_lem_380 L.zero_mem) h

theorem ideal_mem_of_submodule_lem_2 (L : Submodule A K) (y : K) (h : ∀ q, MatrixLinearNs2196 A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have matrix_eq_zero_lem_168 : J = ⊤ := by
    by_contra matrix_eq_zero_lem_168
    obtain ⟨m, hm, h_step_hyp_51740⟩ := Ideal.exists_le_maximal J matrix_eq_zero_lem_168
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (h_step_hyp_51740 (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := matrix_eq_zero_lem_168 ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem sum_eq_lem_752 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm h_step_hyp_56996 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ h_step_hyp_56996 (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_eq_of_prime_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : MatrixLinearNs82 _ q z) :
    ∃ c : ι → K, (∀ j, MatrixLinearNs82 _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, log_height_finrank_log_le_lem_8⟩ := hz
  obtain ⟨c, hc, hD⟩ := sum_eq_lem_752 u log_height_finrank_log_le_lem_8
  obtain ⟨c', hc', hD'⟩ := sum_eq_lem_752 u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, ideal_prop_lem hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ log_height_finrank_log_le_lem_8 (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem prod_eq_of_sum_lem_4 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    matrixDetDerivDef δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * matrixDetDerivDef δ fun a => u (J a) := by
  unfold matrixDetDerivDef
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem submodule_sum_eq_of_prime_lem {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, MatrixLinearNs82 _ q (c a))
    (hz : ∀ a e i, MatrixLinearNs82 _ q (z a e i)) :
    MatrixLinearNs2196 _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, matrixDetDerivDef δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, matrixDetDerivDef δ (z a e)) := by
  refine sum_mem_of_submodule_lem_16 _ _ fun a _ => MatrixLinearNs2196.mul (hc a) ?_
  choose C hC hCD using fun e i => sum_eq_of_prime_lem_8 u (hz a e i)
  have matrix_linear_eq_lem_5150 : ∀ e, matrixDetDerivDef δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * matrixDetDerivDef δ fun i => u (J i) :=
    fun e => prod_eq_of_sum_lem_4 δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [matrix_linear_eq_lem_5150]
  rw [Finset.prod_univ_sum]
  refine sum_mem_of_submodule_lem_16 _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact MatrixLinearNs2196.mul (prod_mem_lem_94 _ _ fun e _ => prod_mem_lem_94 _ _ fun i _ => hC e i (I e i))
    (submodule_eq_lem_380 (Submodule.subset_span ⟨I, rfl⟩))

end MatrixLinearNs474

end Arithmetic2.SearchHeights
