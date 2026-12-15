import Proofs.MatrixLinear.SearchHeightsMatrixLinearNs82

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial Module V.SchemeSetting

namespace MatrixLinearNs474

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def sum_eq_lem_32 {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : PluriForm ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z a e) : PluriForm ℚ K n m)

theorem sum_eq_lem_2294 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm ℚ K n m →ₗ[K] K)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (sum_eq_lem_32 c z) = ∑ a, c a * ∏ e, matrixDetDerivDef δ (z a e) := by
  simp [sum_eq_lem_32, map_sum, map_smul, matrix_linear_eq_of_mvpoly_poly_lem_12, matrixDetDerivDef]

theorem analytic_norm_exists_lem (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDetDerivDef δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, matrixDetDerivDef δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose submoduleDef_176 h_eq_hyp_7932 using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => submoduleDef_176 a e i, fun a => (c a).2, fun a e i => (submoduleDef_176 a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h_eq_hyp_7932 a, Algebra.smul_def]
  rfl

open Classical in
def combinatorics_graph_eq_of_finrank_lem {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem artin_galois_ne_zero_lem_346 {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : combinatorics_graph_eq_of_finrank_lem η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [combinatorics_graph_eq_of_finrank_lem]
  · by_cases h : η i = 0 <;> simp [combinatorics_graph_eq_of_finrank_lem, h]

theorem artin_galois_mem_lem_228 {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [combinatorics_graph_eq_of_finrank_lem, h]⟩

def mvpolyPolyDef_62 {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    ArtinGaloisNs80 ℚ K where
  M := N
  x := combinatorics_graph_eq_of_finrank_lem η
  x_zero := by simp [combinatorics_graph_eq_of_finrank_lem]
  x_ne := artin_galois_ne_zero_lem_346 η
  adjoin_x := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact artin_galois_mem_lem_228 η i

theorem mvpoly_poly_exists_lem_122 (matrix_linear_eq_of_mvpoly_poly_lem_12 : MatrixDetInjStruct2) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDetDerivDef δ fun a => z e a}) :
    ∃ (ev : PluriForm ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → PluriForm ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        IsRegularOn ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => analytic_norm_exists_lem δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, h_step_hyp_42504⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 ℚ K n m δ
  have hω : ∀ i, ev (sum_eq_lem_32 (c i) (z i)) = f i := fun i => (sum_eq_lem_2294 δ ev h_step_hyp_42504 _ _).trans (hf i).symm
  refine ⟨ev, fun i => sum_eq_lem_32 (c i) (z i), h_step_hyp_42504, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    analytic_norm_exists_lem δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (sum_eq_lem_2294 δ ev h_step_hyp_42504 c' z').symm))⟩

omit [CharZero K] in
theorem surj_exists_lem_2 {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * combinatorics_graph_eq_of_finrank_lem η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * combinatorics_graph_eq_of_finrank_lem η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (artin_galois_ne_zero_lem_346 η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem sum_prod_exists_of_matrix_det_lem (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm ℚ K n m →ₗ[K] K)
    (h_step_hyp_42504 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : PluriForm ℚ K n m}
    (h : IsRegularOn ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, matrixDetDerivDef δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (sum_eq_lem_2294 δ ev h_step_hyp_42504 c z)⟩

def primeSpectrumIdealPrimeSpectrumDef_12 {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem artin_galois_prop_of_prime_lem_64 (Y : ArtinGaloisNs80 ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.artin_galois_eq_lem_7100 b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.localRing b₁ (primeSpectrumIdealPrimeSpectrumDef_12 hle q)) : MatrixLinearNs82 B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem artin_galois_prop_of_matrix_det_lem_4 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm ℚ K n m →ₗ[K] K)
    (h_step_hyp_42504 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : ArtinGaloisNs80 ℚ K) (ω : PluriForm ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), IsRegularOn ℚ n m (Y.localRing b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.artin_galois_eq_lem_7100 b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, matrixDetDerivDef δ fun a => x (I e a) / x b) := by
  refine ideal_mem_of_submodule_lem_2 _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', h_step_hyp_25444⟩ := sum_prod_exists_of_matrix_det_lem δ ev h_step_hyp_42504 (hY b₁ (primeSpectrumIdealPrimeSpectrumDef_12 hle q'))
  rw [h_step_hyp_25444]
  exact submodule_sum_eq_of_prime_lem δ (fun j => x j / x b) q' c' z'
    (fun a => artin_galois_prop_of_prime_lem_64 Y b₁ hle q' (hc' a))
    fun a e' j => artin_galois_prop_of_prime_lem_64 Y b₁ hle q' (hz' a e' j)

end MatrixLinearNs474

open MatrixLinearNs474 in
theorem artin_galois_eq_lem_3998 : MatrixLinearNs474 := by
  intro matrix_linear_eq_of_mvpoly_poly_lem_12 absDef_164 K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, h_step_hyp_42504, hω, zmodDef_48⟩ := mvpoly_poly_exists_lem_122 matrix_linear_eq_of_mvpoly_poly_lem_12 δ f hreg
  obtain ⟨Y, hY⟩ := absDef_164 ℚ K n m (n + 1) ω ⟨mvpolyPolyDef_62 η hη⟩ zmodDef_48
  obtain ⟨M, x, e, he, he0, h_step_hyp_18298, hx⟩ := surj_exists_lem_2 Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, h_step_hyp_18298, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [combinatorics_graph_eq_of_finrank_lem]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [combinatorics_graph_eq_of_finrank_lem, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine artin_galois_prop_of_matrix_det_lem_4 δ ev h_step_hyp_42504 Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (artin_galois_ne_zero_lem_346 η d₁)

end Arithmetic2.SearchHeights
