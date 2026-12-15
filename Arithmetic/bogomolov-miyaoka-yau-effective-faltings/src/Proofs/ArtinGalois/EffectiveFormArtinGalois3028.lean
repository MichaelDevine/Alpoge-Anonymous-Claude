module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Arithmetic2.V.EffectiveForm
open Matrix Submodule Module

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y 0 := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · simpa using hg
  · simpa [MvPolynomial.support_X] using Nat.one_le_two_pow

private theorem det_card_mem_of_submodule_matrix_lem {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
    (L : IntermediateField ℚ K) (M : Matrix n n K) (hM : ∀ i j, M i j ∈ L) : M.det ∈ L := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hM _ _) _

private theorem det_inj_exists_lem_2 {K μ ι : Type} [Field K] [Finite ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (a : Fin r → μ) (h : Fin r → ι), Function.Injective h ∧
      (of fun i k => A (a i) (h k)).det ≠ 0 ∧
      ∀ m, A m ∈ span K (Set.range fun i => A (a i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, a, -, h_mem_hyp_2074, hind⟩ := exists_linearIndependent' K A
  have : Finite κ := hind.finite
  let _ := Fintype.ofFinite κ
  let B : Matrix κ ι K := of fun i j => A (a i) j
  have hcols : span K (Set.range B.col) = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, show B.row = A ∘ a from rfl,
      finrank_span_eq_card hind,
      finrank_fintype_fun_eq_card]
  obtain ⟨κ', f, hf, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' K B.col
  let e := (Basis.mk hli (by rw [mvpoly_poly_submodule_exists_lem_6, hcols])).indexEquiv (Pi.basisFun K κ)
  let n := Fintype.equivFin κ
  let S : Matrix κ κ K := of fun i k => B i (f (e.symm k))
  have hS : S.det ≠ 0 := by
    refine (isUnit_iff_isUnit_det S).1 (linearIndependent_cols_iff_isUnit.1 ?_) |>.ne_zero
    exact hli.comp _ e.symm.injective
  refine ⟨Fintype.card κ, a ∘ n.symm, f ∘ e.symm ∘ n.symm,
    hf.comp (e.symm.injective.comp n.symm.injective), ?_, fun m => ?_⟩
  · rwa [show (of fun i k => A ((a ∘ n.symm) i) ((f ∘ e.symm ∘ n.symm) k)) =
      S.submatrix n.symm n.symm from rfl, det_submatrix_equiv_self]
  · rw [show (fun i => A ((a ∘ n.symm) i)) = (A ∘ a) ∘ n.symm from rfl,
      n.symm.surjective.range_comp, h_mem_hyp_2074]
    exact subset_span ⟨m, rfl⟩

private theorem det_sum_eq_of_inj_lem {K μ ι : Type} [Field K] [Fintype ι] {r : ℕ} (A : μ → ι → K)
    (b : μ → K) (a : Fin r → μ) (h : Fin r → ι) (hh : Function.Injective h)
    (diff_det_eq_of_matrix_lem_6 : (of fun i k => A (a i) (h k)).det ≠ 0)
    (h_mem_hyp_2074 : ∀ m, A m ∈ span K (Set.range fun i => A (a i)))
    (h_exists_hyp_20 : ∃ c : ι → K, ∀ m, ∑ j, A m j * c j = b m) (m : μ) :
    ∑ j, A m j * Function.extend h (fun k => (of fun i k => A (a i) (h k)).det⁻¹ *
      ((of fun i k => A (a i) (h k)).updateCol k (b ∘ a)).det) 0 j = b m := by
  obtain ⟨c₀, hc₀⟩ := h_exists_hyp_20
  set M : Matrix (Fin r) (Fin r) K := of fun i k => A (a i) (h k)
  set c := Function.extend h (fun k => M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0
  have hsum (v : ι → K) : ∑ j, v j * c j = ∑ k, v (h k) * (M.det⁻¹ * (M.updateCol k (b ∘ a)).det) :=
    (Fintype.sum_of_injective h hh _ _ (fun j hj => by simp [c, Function.extend_apply' _ _ _ hj])
      fun k => by simp [c, hh.extend_apply]).symm
  have artin_galois_le_lem_3434 (i : Fin r) : ∑ j, A (a i) j * c j = ∑ j, A (a i) j * c₀ j := by
    have := congrFun (mulVec_cramer M (b ∘ a)) i
    simp only [mulVec, dotProduct, cramer_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at this
    rw [hsum, hc₀, ← inv_mul_cancel_left₀ diff_det_eq_of_matrix_lem_6 (b (a i)), ← this, Finset.mul_sum]
    simp [M, mul_left_comm]
  have key : ∀ v ∈ span K (Set.range fun i => A (a i)), ∑ j, v j * c j = ∑ j, v j * c₀ j := by
    intro v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact artin_galois_le_lem_3434 i
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul t x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  rw [key _ (h_mem_hyp_2074 m), hc₀]

theorem PolynomialRingsNs10.matrix_linear_eq_lem_5098 : PolynomialRingsNs10.IsArtinGaloisEqPred1724 := by
  intro G G' hG h_mem_hyp_2498 hR E g L μ ι _ A b hcard h_step_hyp_1538 h_exists_hyp_20
  classical
  obtain ⟨r, a, h, hh, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := det_inj_exists_lem_2 A
  set M : Matrix (Fin r) (Fin r) E.K := of fun i k => A (a i) (h k)
  refine ⟨Function.extend h (fun k => M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0, fun j => ?_,
    det_sum_eq_of_inj_lem A b a h hh diff_det_eq_of_matrix_lem_6 h_mem_hyp_2074 h_exists_hyp_20⟩
  have hr : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective h hh).trans hcard
  have hlt (n : ℕ) : n < G n :=
    (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.1.2 n))
  have hle : G^[3] g ≤ G' g :=
    (Function.monotone_iterate_of_id_le (fun n => (hlt n).le) (by norm_num : 3 ≤ 99) g).trans
      (hG.2 g)
  by_cases hj : ∃ k, h k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [hh.extend_apply]
    have hM (i l : Fin r) : M i l ∈ L ∧ AlgOfSize g E.y (M i l) := (h_step_hyp_1538 (a i)).2 (h l)
    have hU (i l : Fin r) : M.updateCol k (b ∘ a) i l ∈ L ∧
        AlgOfSize g E.y (M.updateCol k (b ∘ a) i l) := by
      rw [updateCol_apply]
      split_ifs
      exacts [(h_step_hyp_1538 (a i)).1, hM i l]
    have h_step_hyp_20084 := (hR E g (Fin r)).2 M hr fun i l => (hM i l).2
    have hdU := (hR E g (Fin r)).2 _ hr fun i l => (hU i l).2
    have hinv := (h_mem_hyp_2498 E (G g) _ _ h_step_hyp_20084 h_step_hyp_20084).2.2.2.1
    refine ⟨mul_mem (inv_mem (det_card_mem_of_submodule_matrix_lem L M fun i l => (hM i l).1))
      (det_card_mem_of_submodule_matrix_lem L _ fun i l => (hU i l).1), artin_galois_prop_lem_3028 hle ?_⟩
    simpa [Function.iterate_succ_apply'] using
      (h_mem_hyp_2498 E (G (G g)) _ _ hinv (artin_galois_prop_lem_3028 (hlt _).le hdU)).2.1
  · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj ⟨k, hk⟩, Pi.zero_apply]
    exact ⟨zero_mem L, matrix_linear_le_lem_1434 _
      (((Nat.zero_le _).trans_lt (hlt (G (G g)))).trans_le hle)⟩

end Arithmetic2.V.EffectiveForm
