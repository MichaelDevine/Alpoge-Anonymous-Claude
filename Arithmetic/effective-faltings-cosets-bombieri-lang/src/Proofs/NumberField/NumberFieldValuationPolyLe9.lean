module
public import Proofs.NumberField.NumberFieldMvpolyPoly91
public import Proofs.MvPolynomial.MvpolyPolyAlgHom42
public import Proofs.MvPolynomial.MvpolyRingHomEval3

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs5658

variable {F : Type} [Field F] [NumberField F]

private lemma eval_le_of_coeff_lem {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma eval_eq_of_poly_coeff_lem_3 {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (h_step_20222 : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) h_step_20222
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (eval_le_of_coeff_lem hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (eval_le_of_coeff_lem hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (eval_le_of_coeff_lem hw ha)))

private lemma aux_le_lem_3166 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.aux_le_lem_4309 g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.aux_sym_266 le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.aux_sym_351 (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.aux_sym_351 (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.aux_sym_351 h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem aux_lem_10978 : auxDef_7872 := by
  classical
  intro G G' hL h_step_54407 hNe h_step_46709 hDiv h_step_27139 h_step_17727 g F _ _ d f β i P Q hd hf hβ hi h_step_1237 hPQ hcop
  have hG := hL.1
  set T := aux_sym_8476 (f.mvpolyDef_230 β i) with h_step_51921
  set B := aux_sym_8476 (f.mvpolyDef_14 i 1) with h_step_32497
  obtain ⟨h_step_44532, h_step_16121⟩ := h_step_46709 g F d f β i hf hβ hi
  have hPb : AuxNs3725 (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) h_step_44532 h_step_1237 ⟨Q, hPQ⟩
  have hQb : AuxNs3725 (G (G (G g))) Q :=
    h_step_17727 (G (G g)) F P Q h_step_1237.ne_zero hPb (hPQ ▸ h_step_44532.mono (hG.aux_sym_582 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    h_step_27139 (G (G (G g))) F P Q (hPb.mono (hG.aux_sym_582 1 _)) hQb hcop
  obtain ⟨aux_sym_2424, w₂, hu₂, hw₂, hb₂⟩ := h_step_27139 (G g) F T B h_step_44532 h_step_16121 (aux_lem_17584 f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.aux_sym_3857 hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, aux_sym_2424, w₂]
  have hp : ∀ j, AuxNs3725 K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact h_step_16121.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun aux_sym_7353 => (p aux_sym_7353.1).coeff aux_sym_7353.2
  have h_step_27310 : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have h_step_24362 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, h_step_22142⟩ := h_step_54407 F Y K h_step_24362
  refine ⟨S, ?_, fun v aux_sym_6589 a ha hPa h_step_1924 => ?_⟩
  · calc aux_decl_841 S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast aux_le_lem_3166 hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (h_step_22142 v aux_sym_6589 _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    eval_eq_of_poly_coeff_lem_3 hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have h_step_31216 : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have h_step_37978 : v.valuation F (B.eval a) = 1 :=
    eval_eq_of_poly_coeff_lem_3 hb₂ (hint 4) (hint 5) (hint 1) ha (h_step_31216 ▸ hPa)
  have hx := aux_lem_27774 F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, h_step_32497, eval_eq_of_mvpoly_lem_47]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, h_step_51921, eval_eq_of_mvpoly_lem_47]
    simp [mvpolyDef_230]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at h_step_37978
  refine ⟨by rw [AuxNs3584, h₀, h₁, h_step_37978, h_step_31216]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, h_step_37978, div_one, h_step_31216]
  exact h_step_1924 y hy

end AuxNs3019.AuxNs1893
