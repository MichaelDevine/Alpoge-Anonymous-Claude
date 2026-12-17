module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldValuationKaehlerMem
public import Proofs.IntermediateField.IntermediateFieldPolyTrace12
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank19
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix17

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial IntermediateField Module aux_sym_5167.aux_sym_9420.AuxNs3900

private theorem card_of_poly_matrix_lem_3 {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    AuxNs2411 (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine det_card_of_poly_lem _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine AuxNs2411.aux_sym_60 ?_ ((poly_lem_137 _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((poly_lem_137 c).mul poly_lem_79).mono         hc
  · simpa using poly_lem_168 (R := R) b

private theorem poly_exists_of_finrank_lem (hS : auxDef_5886) (hF : kaehlerSubmoduleLinIndepDef_2) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : AuxNs699 k K) (hg : aux_sym_2928 k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : AuxNs19 k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], AuxNs6188 G t y ∧ auxDef_682 G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, aux_sym_4595⟩ := hS k K hK t ht
  obtain ⟨-, h_step_26873, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.AuxNs73 = g := by rw [← hg, hgen aux_sym_4595]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ aux_sym_1636 𝓑 l
  have hj : ∀ a : 𝓑.AuxNs73, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h_step_26873 y hy)
  set Δ := polyDetDef 𝓑 with h_step_54219
  set M := matrixDef_21 𝓑 (sumDef_50 𝓑 c) with h_step_20107
  set G₀ := M.charpoly.comp (C Δ * X) with h_step_8344
  have hΔ : Δ ≠ 0 := aux_ne_zero_lem_837 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, aeval_sum_eq_lem_16, aeval_sum_eq_of_poly_lem_2]
  have hχ := eval_eq_zero_of_matrix_ring_hom_lem (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.fld_2087] using congrFun h 0) hz
  have aux_sym_5102 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_step_8344, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_step_35347 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_step_8344, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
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
    exact Nat.le_mul_of_pos_right _ (by omega)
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
      poly_le_lem_42 𝓑 hd _ (poly_le_lem_143 𝓑 hd hj c) a b
    have h_step_42885 : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (poly_le_lem_163 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := card_of_poly_matrix_lem_3 M Δ hM h_step_42885 i
    rwa [Fintype.card_fin] at hG

private theorem sum_lem_171 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, AuxNs19 k t (σ a)) :
    AuxNs19 k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold AuxNs19
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have aux_sym_2955 : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [aux_sym_2955]
  exact Submodule.smul_mem _ _ (h a)

private theorem of_poly_lem_206 {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : auxDef_682 G n)
    (hn : n ≤ n') : auxDef_682 G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem aux_le_lem_2015 {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ aux_decl_521 g := by
  unfold aux_decl_521
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem aux_le_lem_4242 {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ aux_decl_521 g := by
  unfold aux_decl_521
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem aux_lem_4801 : auxDef_10049 := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr h_step_7907 σ hσ h_step_52280
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := aux_sym_5167.aux_sym_9420.aux_decl_521 hS hF k K hC 𝓑.t s ht hs hsr h_step_7907
  have htop := aux_sym_5167.aux_sym_9420.aux_lem_21657 hS hF k K hC 𝓑.t s ht hs hsr h_step_7907 σ hσ h_step_52280
  obtain ⟨e, he, hy⟩ := aux_sym_5167.aux_sym_9420.aux_lem_21149 k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, h_step_43943, h_step_15045⟩ := poly_exists_of_finrank_lem hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (sum_lem_171 σ e h_step_52280) hy
  exact ⟨e, G, he.trans (aux_le_lem_2015 hm), hG,
    of_poly_lem_206 h_step_43943 (aux_le_lem_4242 hm), h_step_15045⟩

end AuxNs3019.AuxNs6255
