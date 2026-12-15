module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.MatrixLinear.CoreArithmeticNs3454MatrixLinearMem
public import Proofs.ArtinGalois.ArtinGaloisNs2180MatrixLinearEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3454Sum314
public import Proofs.MatrixLinear.CoreArithmeticNs3454ReducedMatrixLinearReduced

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Module Arithmetic2.CoreArithmeticNs3454.MatrixLinearReducedNs2

private theorem card_prop_of_matrix_nat_deg_lem_4 {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    MatrixLinearReducedNs (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine det_card_prop_of_matrix_lem_6 _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine MatrixLinearReducedNs.core_arithmetic_prop_lem_12 ?_ ((coeff_nat_deg_lt_lem_2 _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((coeff_nat_deg_lt_lem_2 c).mul coeff_lt_lem_34).mono         hc
  · simpa using matrix_linear_eq_lem_13326 (R := R) b

private theorem artin_galois_prop_of_finrank_lem_12 (hS : MatrixLinearStruct164) (hF : LinIndepSubmoduleBijStruct) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : MatrixLinearNs232 k K) (hg : genus k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : LinearRecurrenceNs k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], IsModel G t y ∧ DegreeLe G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hS k K hK t ht
  obtain ⟨-, h_mem_hyp_2074, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.WittSubspaceNs16 = g := by rw [← hg, hgen polynomial_rings_eq_of_mvpoly_poly_lem_560]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ card_le_lem_162 𝓑 l
  have hj : ∀ a : 𝓑.WittSubspaceNs16, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h_mem_hyp_2074 y hy)
  set Δ := detDef_16 𝓑 with h_step_hyp_61278
  set M := matrixSumDef_2 𝓑 (mvpolyPolySuppDef_20 𝓑 c) with h_step_hyp_22732
  set G₀ := M.charpoly.comp (C Δ * X) with h_step_hyp_9498
  have hΔ : Δ ≠ 0 := matrix_linear_ne_zero_lem_596 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, sum_eq_lem_2392, sum_eq_lem_2314]
  have hχ := matrix_linear_eq_zero_of_matrix_sum_lem_2 (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.prop_fld_1652] using congrFun h 0) hz
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_step_hyp_9498, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_nat_deg_hyp_50 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_step_hyp_9498, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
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
    exact Nat.le_mul_of_pos_right _ (by omega)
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
      nat_deg_le_lem_58 𝓑 hd _ (nat_deg_le_lem_222 𝓑 hd hj c) a b
    have h_nat_deg_le_hyp_90 : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (card_nat_deg_le_lem_14 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := card_prop_of_matrix_nat_deg_lem_4 M Δ hM h_nat_deg_le_hyp_90 i
    rwa [Fintype.card_fin] at hG

private theorem sum_prop_lem_86 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, LinearRecurrenceNs k t (σ a)) :
    LinearRecurrenceNs k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold LinearRecurrenceNs
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have supp_deg_mem_lem : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [supp_deg_mem_lem]
  exact Submodule.smul_mem _ _ (h a)

private theorem artin_galois_prop_lem_2202 {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : DegreeLe G n)
    (hn : n ≤ n') : DegreeLe G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem artin_galois_le_lem_660 {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ matrix_linear_eq_lem_1754 g := by
  unfold matrix_linear_eq_lem_1754
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem artin_galois_le_lem_1436 {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ matrix_linear_eq_lem_1754 g := by
  unfold matrix_linear_eq_lem_1754
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem artin_galois_eq_lem_1454 : IsArtinGaloisEqPred1570 := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr h_norm_le_hyp_26 σ hσ h_step_hyp_59072
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := Arithmetic2.CoreArithmeticNs3454.matrix_linear_eq_lem_1754 hS hF k K hC 𝓑.t s ht hs hsr h_norm_le_hyp_26
  have htop := Arithmetic2.CoreArithmeticNs3454.artin_galois_eq_lem_6788 hS hF k K hC 𝓑.t s ht hs hsr h_norm_le_hyp_26 σ hσ h_step_hyp_59072
  obtain ⟨e, he, hy⟩ := Arithmetic2.CoreArithmeticNs3454.combinatorics_graph_eq_lem_3960 k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, h_eq_hyp_7670, h_eq_hyp_2620⟩ := artin_galois_prop_of_finrank_lem_12 hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (sum_prop_lem_86 σ e h_step_hyp_59072) hy
  exact ⟨e, G, he.trans (artin_galois_le_lem_660 hm), hG,
    artin_galois_prop_lem_2202 h_eq_hyp_7670 (artin_galois_le_lem_1436 hm), h_eq_hyp_2620⟩

end Corollaries.Curves
