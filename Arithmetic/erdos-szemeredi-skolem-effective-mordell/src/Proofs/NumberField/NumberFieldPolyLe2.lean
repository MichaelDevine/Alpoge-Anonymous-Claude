module
public import Proofs.NumberField.NumberFieldPolyAlgHom2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_2482

variable {g d c : ℕ} {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
  {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : aux_sym_8606 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.AuxStruct J e)
  (hE : X.AuxNs6201 e la E)
include hG hg hgb hd hc he hE

theorem AuxNs6201.aux_le_lem_3743 : (auxDef_6454 X.F J).aux_sym_3472.size E ≤ G^[i + 30] b := by
  have hP := hE.aux_lem_11925
  have hs0 : auxDef_11738 e la 0 ≠ 0 := hE.aux_sym_356.1
  have aux_sym_1276 : E.natDegree = 8 * g - 8 := hE.poly_eq_lem_2 hg
  have h_step_25190 : AuxNs5989 (8 * g - 8) E := hE.aux_sym_7283 hg
  have h_step_21241 : 8 * g ≤ G^[i + 3] b := hG.aux_sym_351 (hG.aux_le_lem_107 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans h_step_21241) le_rfl
  have h_step_8192 : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have aux_sym_8921 : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, aux_sym_1276]
    rw [← aux_sym_8921]
    refine degree_sub_lt_left (by rw [aux_sym_8921, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have h_step_45902 : AuxNs5989 (8 * g - 8) (E - Y ^ (8 * g - 8)) := h_step_25190.aux_sym_60 (((poly_lem_158 (R := X.F)).pow _).mono (by simp))
  have heq : aux_decl_932 (8 * g - 8) (E - Y ^ (8 * g - 8)) (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2) =
      (-1 : X.F) • auxDef_11738 e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [auxDef_2065, auxDef_13601] at h0
    rw [h_step_45902.aux_lem_15212 hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have aux_sym_8385 : AuxNs5010 X.F J e 1 (G^[i] b) (auxDef_11738 e la 2) := by
    have := AuxNs5010.aux_decl_186 (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [auxDef_11738, sumDef_201] using this
  have aux_sym_5406 : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.aux_sym_351 hn (hG.up le_rfl (by omega))
  have aux_sym_3753 : (auxDef_6454 X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (auxDef_6454 X.F J).aux_sym_185 hG ((auxDef_6454 X.F J).aux_sym_95 hG)
  have aux_sym_4336 : AuxNs5010 X.F J e (8 * g - 8) (G^[i + 5] b)
      (aux_decl_932 (8 * g - 8) (E - Y ^ (8 * g - 8)) (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2)) := by
    rw [heq]
    exact ((aux_sym_8385.pow _).smul aux_sym_3753).mono (hG.aux_sym_266 le_rfl aux_sym_5406)
  have hq : (auxDef_6454 X.F J).aux_sym_3472.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    AuxNs6201.le_of_poly_lem_24 (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE h_step_8192 h_step_45902 aux_sym_4336
  have hY : (auxDef_6454 X.F J).aux_sym_3472.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (auxDef_6454 X.F J).aux_sym_3472.aux_sym_32 hG ((auxDef_6454 X.F J).aux_decl_80.aux_le_lem_6656 hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (auxDef_6454 X.F J).aux_sym_3472.aux_sym_266 hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
