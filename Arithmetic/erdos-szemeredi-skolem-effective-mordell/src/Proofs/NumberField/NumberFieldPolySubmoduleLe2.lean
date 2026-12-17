module
public import Proofs.NumberField.NumberFieldPolyLe2
public import Proofs.NumberField.NumberFieldPolyAlgHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_2482

variable {g d c : ℕ} {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
  {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem aux_le_lem_6328 (hG : aux_sym_8606 G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    aux_sym_8316 g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.aux_le_lem_105 hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.aux_sym_351 (hG.aux_le_lem_107 (i := i) (by norm_num)) (hG.aux_lem_490 (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.aux_sym_351 h₁ h₇

variable (hG : aux_sym_8606 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.AuxStruct J e)
  (hE : X.AuxNs6201 e la E)
include hG hg hgb hd hc he hE

theorem AuxNs6201.aux_lem_27664 (a : Fin (aux_sym_8316 g d)) :
    AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 70] b)
      (e a / auxDef_11738 e la 0) := by
  have hs0 : auxDef_11738 e la 0 ≠ 0 := hE.aux_sym_356.1
  have h_step_51153 : e a ∈ X.aux_sym_4787 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, aux_sym_1012, h_step_31185, hA⟩ := hE.aux_lem_4793 hg h_step_51153
  have h_step_25190 : AuxNs5989 (8 * g - 8) E := hE.aux_sym_7283 hg
  have aux_sym_1930 : 8 * g - 8 ≠ 0 := by omega
  have h_step_21241 : 8 * g ≤ G^[i + 3] b := hG.aux_sym_351 (hG.aux_le_lem_107 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.aux_lem_490 h_step_21241
  have h_step_47071 : (auxDef_6454 X.F J).aux_sym_3472.size E ≤ G^[i + 30] b := AuxNs6201.aux_le_lem_3743 hG hg hgb hd hc he hE
  have hD : (auxDef_6454 X.F J).aux_sym_3472.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (auxDef_6454 X.F J).aux_decl_80.aux_sym_3250 hG h_step_47071
  have aux_sym_4336 : AuxNs5010 X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (aux_decl_932 (8 * g - 8 - 1) (derivative E) (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2)) :=
    of_poly_lem_198 (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have aux_sym_8200 : AuxNs5010 X.F J e (8 * g - 8) (G^[i + 44] b)
      (aux_decl_932 (8 * g - 8) A (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2)) := by
    have hm := (AuxNs5010.aux_sym_7810 (F := X.F) (J := J) (e := e) (n := 0) a).mul aux_sym_4336
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [auxDef_2065, auxDef_13601] at hA
    rw [h_step_31185.aux_lem_15212 hs0, h_step_25190.aux_lem_224.aux_lem_15212 hs0, ← hA, ← pow_sub_one_mul aux_sym_1930]
    field_simp
  have hAs : (auxDef_6454 X.F J).aux_sym_3472.size A ≤ G^[i + 44 + 20] b :=
    AuxNs6201.le_of_poly_lem_24 (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE aux_sym_1012 h_step_31185 aux_sym_8200
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.aux_sym_356.2.1, hA⟩

theorem AuxNs6201.aux_lem_14464 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (aux_sym_8316 g d) → Fin (c' + 1)) :
    AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 74] b)
      (sumDef_201 e l / sumDef_201 e l') := by
  have hs0 : auxDef_11738 e la 0 ≠ 0 := hE.aux_sym_356.1
  have hcard : (Finset.univ : Finset (Fin (aux_sym_8316 g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (aux_le_lem_6328 hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (aux_sym_8316 g d) → Fin (c' + 1),
      AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 71 + 1] b)
        (sumDef_201 e l'' / auxDef_11738 e la 0) := by
    intro l''
    have hsum : sumDef_201 e l'' / auxDef_11738 e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / auxDef_11738 e la 0) := by
      simp only [sumDef_201, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine AuxNs4991.aux_sym_39 hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact AuxNs4991.mul hG (AuxNs4991.natCast hl)
      (AuxNs6201.aux_lem_27664 hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (sumDef_201 e l) (sumDef_201 e l')]
  exact AuxNs4991.up hG (AuxNs4991.aux_decl_448 hG (hw l) (hw l')) (by omega)

theorem AuxNs6201.aux_lem_25619 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c' + 1)) :
    AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 74] b)
      (auxDef_2065 (auxDef_11738 e la')) :=
  AuxNs6201.aux_lem_14464 hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem AuxNs6201.aux_lem_5648 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c' + 1)) :
    AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) (G^[i + 74] b)
      (auxDef_13601 (auxDef_11738 e la')) :=
  AuxNs6201.aux_lem_14464 hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end aux_sym_2482

end aux_sym_5167.aux_sym_3096
