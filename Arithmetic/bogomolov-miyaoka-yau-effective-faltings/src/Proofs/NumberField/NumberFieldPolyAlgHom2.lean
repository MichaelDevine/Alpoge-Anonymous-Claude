module
public import Proofs.NumberField.NumberFieldMatrixSubmoduleEq7
public import Proofs.Polynomial.PolyAlgHomFinsetEq2
public import Proofs.NumberField.NumberFieldPolySubmodule2
public import Proofs.NumberField.NumberFieldMvpolyPoly54
import all Proofs.NumberField.NumberFieldMvpolyPoly54

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_2482

variable {g d c : ℕ} {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
  {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem aux_lem_16874 (hG : aux_sym_8606 G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (aux_sym_8910 : k + l ≤ n) : AuxNs5010 X.F J e n (G^[i + 3] b)
      (auxDef_11738 e la 1 ^ k * auxDef_11738 e la 2 ^ l * auxDef_11738 e la 0 ^ (n - k - l)) := by
  have aux_sym_8385 : ∀ j : Fin 3, AuxNs5010 X.F J e 1 c (auxDef_11738 e la j) := fun j =>
    AuxNs5010.aux_decl_186 (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((aux_sym_8385 1).pow k).mul ((aux_sym_8385 2).pow l)).mul ((aux_sym_8385 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.aux_sym_351 ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.aux_sym_351 ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.aux_sym_351 ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.aux_sym_266 (hG.aux_sym_266 h1 h2) (hG.up h3 (by omega))

theorem of_poly_lem_198 (hG : aux_sym_8606 G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (auxDef_6454 X.F J).aux_sym_3472.size q ≤ G^[i] b) :
    AuxNs5010 X.F J e n (G^[i + 10] b) (aux_decl_932 n q (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2)) := by
  unfold aux_decl_932
  have h_step_12338 : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      AuxNs5010 X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * auxDef_11738 e la 1 ^ k *
        auxDef_11738 e la 2 ^ l * auxDef_11738 e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := aux_lem_16874 (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (auxDef_6454 X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((auxDef_6454 X.F J).aux_le_lem_10105 hG ((auxDef_6454 X.F J).aux_decl_80.aux_le_lem_10105 hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.aux_sym_266 (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), AuxNs5010 X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * auxDef_11738 e la 1 ^ k *
        auxDef_11738 e la 2 ^ l * auxDef_11738 e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (AuxNs5010.aux_sym_39 (h_step_12338 l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.aux_sym_351 (hG.up ((Nat.sub_le _ _).trans (hG.aux_le_lem_105 hn)) (by omega)) (hG.aux_le_lem_105 le_rfl)
  refine (AuxNs5010.aux_sym_39 hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.aux_sym_351 (hG.up (hG.aux_le_lem_105 hn) (by omega)) (hG.aux_le_lem_105 le_rfl)

variable (hG : aux_sym_8606 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.AuxStruct J e)
  (hE : X.AuxNs6201 e la E)
include hG hg hgb hd hc he hE

theorem AuxNs6201.le_of_poly_lem_24 {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (h_step_45902 : AuxNs5989 (8 * g - 8) q)
    (h : AuxNs5010 X.F J e (8 * g - 8) (G^[i] b)
      (aux_decl_932 (8 * g - 8) q (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2))) :
    (auxDef_6454 X.F J).aux_sym_3472.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : auxDef_11738 e la 0 ≠ 0 := hE.aux_sym_356.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.aux_lem_490 (hG.aux_sym_351 (hG.aux_le_lem_107 (by norm_num)) (hG.up hgb (by omega)))
  have aux_sym_9871 : Nat.card (Fin (aux_sym_8316 g d)) ≤ G^[i + 6] b :=
    hG.card_le_lem_283 (hG.up (hG.aux_sym_351 (hG.up (hG.aux_le_lem_105 hd) (show i + 1 ≤ i + 3 by omega))
      (hG.aux_sym_351 (hG.aux_le_lem_107 (by norm_num)) (hG.up (hG.aux_lem_490 hgb) (by omega)))) (by omega))
  have hcard : Nat.card (AuxStruct7 (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.card_le_lem _ (hG.up (hG.card_le_lem_177 (hG.card_le_lem_283 (hG.aux_le_lem_105 hnl))
      (hG.card_le_lem_283 (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : AuxStruct7 (8 * g - 8), AuxNs5010 X.F J e (8 * g - 8) (G^[i + 6] b)
      (auxDef_11738 e la 1 ^ (p.1.1 : ℕ) * auxDef_11738 e la 2 ^ (p.1.2 : ℕ) *
        auxDef_11738 e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (aux_lem_16874 hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := submodule_mem_of_coeff_lem q (coeff_eq_zero_of_degree_lt hq) (auxDef_11738 e la)
  obtain ⟨cf, hcf, hsum⟩ := AuxNs5886.sum_le_of_submodule_card_lem hG he.fld_1590 aux_sym_9871 (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have h_step_2030 := sum_lem_264 cf (auxDef_11738 e la) hs0
  have hq' := h_step_45902.aux_lem_15212 hs0 (auxDef_11738 e la 1) (auxDef_11738 e la 2)
  have heq : q = polySumDef_8 cf := by
    rw [← sub_eq_zero]
    refine hE.aux_lem_11925.eq_zero_of_poly_lem_7 ?_ ?_
    · rw [hE.poly_eq_lem_2 hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (aux_lt_lem_1238 cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [auxDef_2065, auxDef_13601] at h_step_2030 ⊢
      rw [h_step_2030, ← hsum, hq']
  have h_step_36023 : ∀ k l, (auxDef_6454 X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, polySumDef_8, finsetSum_coeff, finsetSum_coeff]
    refine (auxDef_6454 X.F J).aux_lem_504 hG (hG.finset_card_le_lem_81 (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (auxDef_6454 X.F J).aux_le_lem_111 hG
    · rw [coeff_zero]
      exact (auxDef_6454 X.F J).aux_le_lem_111 hG
  exact hG.up ((auxDef_6454 X.F J).le_of_coeff_lem_10 hG h_step_45902 (hG.up hnl (by omega)) h_step_36023) (by omega)

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
