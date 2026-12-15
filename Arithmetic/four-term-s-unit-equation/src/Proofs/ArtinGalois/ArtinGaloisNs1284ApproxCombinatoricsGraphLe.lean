import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisApproxNs

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem combinatorics_graph_le_lem_174 (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ norm_le_lem w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem core_arithmetic_iff_lem_402 (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨combinatorics_graph_le_lem_174 w b 0, combinatorics_graph_le_lem_174 w b 1⟩, combinatorics_graph_le_lem_174 w b 2, combinatorics_graph_le_lem_174 w b 3⟩

theorem core_arithmetic_ne_zero_lem_544 (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < norm_le_lem w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (combinatorics_graph_le_lem_174 w b 0)

theorem matrix_linear_prop_lem_2282 (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def artinGaloisDef_1522 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)

theorem artin_galois_eq_lem_1660 (w : Valuation F Γ) (b : Fin 4 → F) : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
  rw [core_arithmetic_iff_lem_402, core_arithmetic_iff_lem_402]; simp [core_arithmetic_prop_lem_170, max_comm]

theorem artin_galois_lt_lem_764 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : CombinatoricsGraphNs72 D w δ b) :
    (max (w (b 0)) (w (b 1)) < norm_le_lem w b ∧ w (b 2) = norm_le_lem w b ∧ w (b 3) = norm_le_lem w b) ∨
    ((∀ i, w (b i) = norm_le_lem w b) ∧ w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < artinGaloisDef_1522 D w b ∧ w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < artinGaloisDef_1522 D w b) := by
  have hN := core_arithmetic_ne_zero_lem_544 w b coeff_ne_zero_of_val_lem
  have h_le_hyp_6158 : (0 : Γ) < norm_le_lem w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold CombinatoricsGraphNs72 at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < norm_le_lem w b := by
      rwa [IsCoreArithmeticEqPred, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = norm_le_lem w b := by
      rw [core_arithmetic_iff_lem_402 w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < norm_le_lem w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, matrix_linear_prop_lem_2282 w h23 hs⟩
  · right
    obtain ⟨h_step_hyp_36472, hnb, hnn, -⟩ := h
    have h_step_hyp_58120 : max (w (b 0)) (w (b 1)) = norm_le_lem w b := by
      refine le_antisymm (max_le (combinatorics_graph_le_lem_174 w b 0) (combinatorics_graph_le_lem_174 w b 1)) ?_
      rw [IsCoreArithmeticEqPred, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have h_le_hyp_10670 : max (w (b 2)) (w (b 3)) = norm_le_lem w b := by
      rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_1660, div_eq_one_iff_eq (ne_of_gt hN)] at h_step_hyp_36472
      rw [← h_step_hyp_36472]; simp [core_arithmetic_prop_lem_170]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < norm_le_lem w b ^ 8 := by
      rwa [absDef, div_lt_one₀ h_le_hyp_6158] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < norm_le_lem w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := matrix_linear_prop_lem_2282 w h_step_hyp_58120 hs
    obtain ⟨h2, h3⟩ := matrix_linear_prop_lem_2282 w h_le_hyp_10670 hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < norm_le_lem w b ^ 2 := pow_pos hN 2
    rw [polynomial_rings_eq_lem_2, tensor_liouville_eq_lem, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_eq_lem_8912 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D a j i) = w (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (mvpoly_poly_coeff_ne_zero_lem D b x y) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ x) (σ y))) ∧
      norm_le_lem w b = norm_le_lem w a ∧ artinGaloisDef_1522 D w b = artinGaloisDef_1522 D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (mvpoly_poly_coeff_ne_zero_lem D b x y) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ x) (σ y)) := fun x y => by
    have : mvpoly_poly_coeff_ne_zero_lem D b x y = c x * c y * mvpoly_poly_coeff_ne_zero_lem D a (σ x) (σ y) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ combinatorics_graph_le_lem_174 w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ combinatorics_graph_le_lem_174 w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem artin_galois_lt_of_surj_lem (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : CombinatoricsGraphNs72 D w δ b) :
    (w (a (σ 0)) < norm_le_lem w a ∧ w (a (σ 1)) < norm_le_lem w a ∧ w (a (σ 2)) = norm_le_lem w a ∧
      w (a (σ 3)) = norm_le_lem w a) ∨
    ((∀ i, w (a i) = norm_le_lem w a) ∧ w (mvpoly_poly_coeff_ne_zero_lem D a (σ 0) (σ 1)) < artinGaloisDef_1522 D w a ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a (σ 1) (σ 0)) < artinGaloisDef_1522 D w a ∧ w (mvpoly_poly_coeff_ne_zero_lem D a (σ 2) (σ 3)) < artinGaloisDef_1522 D w a ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a (σ 3) (σ 2)) < artinGaloisDef_1522 D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases artin_galois_lt_lem_764 D w δ b coeff_ne_zero_of_val_lem heq h with ⟨hm, hb2, h_mem_hyp_4052⟩ | ⟨core_arithmetic_eq_lem_7230, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 h_mem_hyp_4052
    exact ⟨hm.1, hm.2, hb2, h_mem_hyp_4052⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [artin_galois_eq_lem_8912], hq, by rwa [artin_galois_eq_lem_8912]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, core_arithmetic_eq_lem_7230 x, h3]

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem tot_deg_eq_of_mvpoly_poly_lem_16 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h_dvd_hyp_98 : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 h_dvd_hyp_98 with h | h
  · norm_num at h
  · linear_combination h

theorem matrix_det_eq_lem_112 (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem artin_galois_lt_of_card_lem (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem artin_galois_lt_lem_922 (w : Valuation F Γ) {u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 p1 p2 core_arithmetic_ne_zero_lem_70 : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w core_arithmetic_eq_lem_20322 = N) (h3 : w wittMvpolyPolyDef_84 = N)
    (h : u1 ^ 7 * p1 + core_arithmetic_eq_lem_20322 ^ 7 * p2 + wittMvpolyPolyDef_84 ^ 7 * core_arithmetic_ne_zero_lem_70 = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w core_arithmetic_ne_zero_lem_70 < E :=
  (artin_galois_lt_of_card_lem w hN h3).1 (matrix_det_eq_lem_112 w h ((artin_galois_lt_of_card_lem w hN h1).2 hp1) ((artin_galois_lt_of_card_lem w hN h2).2 hp2))

theorem artin_galois_not_lem_48 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (mvpoly_poly_coeff_ne_zero_lem D a x y) < artinGaloisDef_1522 D w a) : False := by
  have hE : (0 : Γ) < artinGaloisDef_1522 D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : artinGaloisDef_1522 D w a < artinGaloisDef_1522 D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [mvpoly_poly_coeff_ne_zero_lem] using hE
    · rw [artin_galois_eq_lem_8912]; exact h y x hxy
  exact lt_irrefl _ this

theorem mvpoly_poly_exists_lem_6 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 + (a 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 0 + (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 = 0 ∧
    (a 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 + (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + (a 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 = 0 ∧
    (a 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 + (a 1) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 1 = 0 := by
  have hd := tot_deg_eq_of_mvpoly_poly_lem_16 D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mvpoly_poly_coeff_ne_zero_lem]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem artin_galois_not_lem_10 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (a i) = norm_le_lem w a) (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < artinGaloisDef_1522 D w a)
    (h23 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < artinGaloisDef_1522 D w a) (h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) < artinGaloisDef_1522 D w a)
    (h13 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) < artinGaloisDef_1522 D w a) : False := by
  have hN := core_arithmetic_ne_zero_lem_544 w a coeff_ne_zero_of_val_lem
  obtain ⟨abelianHeightsDef_526, r1, -⟩ := mvpoly_poly_exists_lem_6 D a heq
  have h_ne_zero_hyp_410 := artin_galois_lt_lem_922 w hN (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) abelianHeightsDef_526 (by rwa [artin_galois_eq_lem_8912]) (by rwa [artin_galois_eq_lem_8912])
  have h12 := artin_galois_lt_lem_922 w hN (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 3) (core_arithmetic_eq_lem_7230 2) r1 matrix_linear_le_lem_662 (by rwa [artin_galois_eq_lem_8912])
  refine artin_galois_not_lem_48 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem artin_galois_not_lem_62 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (a i) = norm_le_lem w a) (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < artinGaloisDef_1522 D w a)
    (h23 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < artinGaloisDef_1522 D w a) (h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) < artinGaloisDef_1522 D w a)
    (h12 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) < artinGaloisDef_1522 D w a) : False := by
  have hN := core_arithmetic_ne_zero_lem_544 w a coeff_ne_zero_of_val_lem
  obtain ⟨abelianHeightsDef_526, r1, -⟩ := mvpoly_poly_exists_lem_6 D a heq
  have submodule_mem_lem_106 : (a 1) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 + (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 + (a 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 0 = 0 := by
    linear_combination abelianHeightsDef_526
  have h_eq_hyp_404 : (a 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 + (a 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 + (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 = 0 := by
    linear_combination r1
  have h_ne_hyp_266 := artin_galois_lt_lem_922 w hN (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3) (core_arithmetic_eq_lem_7230 2) submodule_mem_lem_106 (by rwa [artin_galois_eq_lem_8912]) h_ne_zero_hyp_410
  have h13 := artin_galois_lt_lem_922 w hN (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) h_eq_hyp_404 matrix_linear_le_lem_662 h12
  rw [artin_galois_eq_lem_8912] at h_ne_hyp_266 h13
  refine artin_galois_not_lem_48 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem artin_galois_not_lem_22 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (core_arithmetic_eq_lem_7230 : ∀ i, w (a i) = norm_le_lem w a) (h_ne_hyp_266 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) < artinGaloisDef_1522 D w a)
    (h13 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) < artinGaloisDef_1522 D w a) (h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) < artinGaloisDef_1522 D w a)
    (h12 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) < artinGaloisDef_1522 D w a) : False := by
  have hN := core_arithmetic_ne_zero_lem_544 w a coeff_ne_zero_of_val_lem
  obtain ⟨-, r1, r2⟩ := mvpoly_poly_exists_lem_6 D a heq
  have h_eq_hyp_404 : (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 + (a 2) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 + (a 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 = 0 := by
    linear_combination r1
  have h_det_eq_hyp_4 : (a 0) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 + (a 1) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 1 + (a 3) ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 = 0 := by
    linear_combination r2
  have matrix_linear_le_lem_662 := artin_galois_lt_lem_922 w hN (core_arithmetic_eq_lem_7230 3) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 0) h_eq_hyp_404 (by rwa [artin_galois_eq_lem_8912]) h12
  have h23 := artin_galois_lt_lem_922 w hN (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3) h_det_eq_hyp_4 h_ne_hyp_266 (by rwa [artin_galois_eq_lem_8912])
  rw [artin_galois_eq_lem_8912] at h23
  refine artin_galois_not_lem_48 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def mvpoly_poly_exists_lem_2 (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem surj_eq_lem_72 (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem artin_galois_eq_lem_7100 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    complex_analytic_eq_lem_4 a ζ q x = mvpoly_poly_exists_lem_2 ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, sig, mvpoly_poly_exists_lem_2]

theorem artin_galois_eq_lem_7442 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem artin_galois_eq_zero_lem_494 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem artin_galois_eq_zero_lem_840 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (mvpoly_poly_exists_lem_2 ζ i x) = 0 := by
  have := artin_galois_eq_zero_lem_494 D hz
  unfold mvpoly_poly_exists_lem_2; split_ifs <;> fin_cases x <;> simp [this]

theorem artin_galois_eq_lem_3308 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (mvpoly_poly_exists_lem_2 ζ i x) = 1 := by
  have := artin_galois_eq_lem_7442 w hz
  unfold mvpoly_poly_exists_lem_2; split_ifs <;> fin_cases x <;> simp [this]

theorem core_arithmetic_ne_zero_lem_38 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : CoreArithmeticOneNs D a) (q : Fin 3 × Bool) : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := artin_galois_eq_zero_lem_494 D hz
  obtain ⟨heq, coeff_ne_zero_of_val_lem, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, h_cont_hyp_126⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [artin_galois_eq_lem_7100]; exact mul_ne_zero (by unfold mvpoly_poly_exists_lem_2; split_ifs <;> fin_cases x <;> simp [hζ]) (coeff_ne_zero_of_val_lem _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mul_pow, hz] at h <;>
      first
      | exact matrix_linear_le_lem_2040 (by linear_combination h) | exact matrix_linear_le_lem_2040 (by linear_combination -h)
      | exact matrix_linear_le_lem_2040 (by linear_combination h + heq) | exact matrix_linear_le_lem_2040 (by linear_combination h - heq)
      | exact matrix_linear_le_lem_2040 (by linear_combination -h + heq) | exact matrix_linear_le_lem_2040 (by linear_combination -h - heq)
      | exact polynomial_rings_le_lem_1078 (by linear_combination h) | exact polynomial_rings_le_lem_1078 (by linear_combination -h)
      | exact polynomial_rings_le_lem_1078 (by linear_combination h + heq) | exact polynomial_rings_le_lem_1078 (by linear_combination h - heq)
      | exact polynomial_rings_le_lem_1078 (by linear_combination -h + heq) | exact polynomial_rings_le_lem_1078 (by linear_combination -h - heq)
      | exact core_arithmetic_le_lem_1400 (by linear_combination h) | exact core_arithmetic_le_lem_1400 (by linear_combination -h)
      | exact core_arithmetic_le_lem_1400 (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (surj_eq_lem_72 q)
    have : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) x y = mvpoly_poly_exists_lem_2 ζ q.1 x * mvpoly_poly_exists_lem_2 ζ q.1 y * mvpoly_poly_coeff_ne_zero_lem D a (sig q x) (sig q y) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_7100, Derivation.leibniz, artin_galois_eq_zero_lem_840 D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (h_cont_hyp_126 _ _ fun h => hxy (hinj h)) <;>
      (unfold mvpoly_poly_exists_lem_2; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem artin_galois_lt_lem_16 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (q : Fin 3 × Bool) (h : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q)) :
    (w (a (sig q 0)) < norm_le_lem w a ∧ w (a (sig q 1)) < norm_le_lem w a ∧ w (a (sig q 2)) = norm_le_lem w a ∧
      w (a (sig q 3)) = norm_le_lem w a) ∨
    (w (a 0) = norm_le_lem w a ∧ w (a 1) = norm_le_lem w a ∧ w (a 2) = norm_le_lem w a ∧ w (a 3) = norm_le_lem w a ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a (sig q 0) (sig q 1)) < artinGaloisDef_1522 D w a ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a (sig q 1) (sig q 0)) < artinGaloisDef_1522 D w a ∧ w (mvpoly_poly_coeff_ne_zero_lem D a (sig q 2) (sig q 3)) < artinGaloisDef_1522 D w a ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a (sig q 3) (sig q 2)) < artinGaloisDef_1522 D w a) := by
  have hb := core_arithmetic_ne_zero_lem_38 D a hz hs q
  rcases artin_galois_lt_of_surj_lem D w δ a (complex_analytic_eq_lem_4 a ζ q) (sig q) (surj_eq_lem_72 q) (mvpoly_poly_exists_lem_2 ζ q.1) (artin_galois_eq_zero_lem_840 D hz q.1)
    (artin_galois_eq_lem_3308 w hz q.1) (artin_galois_eq_lem_7100 a ζ q) hb.ne hb.eq h with h | ⟨core_arithmetic_eq_lem_7230, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨core_arithmetic_eq_lem_7230 0, core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 2, core_arithmetic_eq_lem_7230 3, h⟩

set_option maxHeartbeats 800000 in
theorem convex_measure_mem_lem_14 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (q q' : Fin 3 × Bool) (h : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q))
    (h' : CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q')) : q'.1 = q.1 := by
  have core_arithmetic_le_lem_4728 := artin_galois_lt_lem_16 D w δ a hz hs q h
  have core_arithmetic_le_lem_2850 := artin_galois_lt_lem_16 D w δ a hz hs q' h'
  by_contra coeff_ne_zero_of_val_lem
  have heq := hs.eq
  have h_step_hyp_11710 := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at coeff_ne_zero_of_val_lem <;> cases s <;> cases s' <;>
    simp [sig] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 <;>
    rcases core_arithmetic_le_lem_4728 with ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ | ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382, core_arithmetic_le_lem_2118, core_arithmetic_le_lem_1870, core_arithmetic_le_lem_5120⟩ <;>
    rcases core_arithmetic_le_lem_2850 with ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ | ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96, h_eq_hyp_5448, h_step_hyp_39538, h_le_hyp_4206⟩ <;>
    first
    | order
    | exact artin_galois_not_lem_10 D w a heq h_step_hyp_11710 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact artin_galois_not_lem_62 D w a heq h_step_hyp_11710 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact artin_galois_not_lem_22 D w a heq h_step_hyp_11710 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
include hap

theorem matrix_eq_lem_1302 (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem matrix_eq_lem_1120 : w (δ 1) ≤ w 2 := by
  have h := matrix_eq_lem_1302 w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem artin_galois_le_lem_3082 (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact matrix_eq_lem_1302 w δ hap x y

theorem artin_galois_le_lem_1690 (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (artin_galois_le_lem_3082 w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem artin_galois_le_lem_2372 (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := artin_galois_le_lem_3082 w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (matrix_eq_lem_1120 w δ hap) l)

theorem artin_galois_le_lem_126 (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := artin_galois_le_lem_3082 w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := artin_galois_le_lem_1690 w δ hap h⁻¹ hk 7
  have matrix_linear_eq_lem_9940 := artin_galois_le_lem_2372 w δ hap h hh
  have artin_galois_ne_zero_lem_80 : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' artin_galois_ne_zero_lem_80 matrix_linear_eq_lem_9940
    _ = w 2 := one_mul _

end approx

theorem sumDef_500 (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_eq_lem_448 (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
  simp only [artinGaloisDef_44, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem artin_galois_eq_lem_3450 (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : artinGaloisDef_44 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ b - coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b) =
      -(artinGaloisDef_44 b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := coeff_ne_zero_of_val_lem 0; have h1 := coeff_ne_zero_of_val_lem 1; have h3 := coeff_ne_zero_of_val_lem 3
  have hg : artinGaloisDef_44 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := sumDef_500 D δ (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have matrix_linear_eq_lem_13958 : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b * -lam D b *
      symbol D δ ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : artinGaloisDef_44 b / b 1 ^ 8 = (artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have matrix_linear_eq_lem_9940 : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have matrix_linear_eq_lem_662 : lam D (core_arithmetic_prop_lem_170 b) = -lam D b := by
      simp only [lam, mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170]; simp; field_simp; ring
    rw [← e2, ← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, ← artin_galois_eq_lem_448 b heq]
    rfl
  have log_height_discr_finrank_exists_lem : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have coreArithmeticDef_2634 : D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (artinGaloisDef_44 b * b 1) := by
    have hb : artinGaloisDef_44 b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, mvpoly_poly_coeff_ne_zero_lem]
    have h_step_hyp_46502 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [matrix_linear_eq_lem_13958]
  unfold coreArithmeticDef_576
  rw [coreArithmeticDef_2634, log_height_discr_finrank_exists_lem] at s
  generalize δ ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (artinGaloisDef_44 b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_lt_lem_714 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : artinGaloisDef_44 b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (core_arithmetic_eq_lem_7230 : ∀ i, w (b i) = norm_le_lem w b) :
    w (coreArithmeticDef_576 D δ b - coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b)) ≤ max (absDef w b * tensor_liouville_eq_lem D w b ^ 2) (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) := by
  have hN := core_arithmetic_ne_zero_lem_544 w b coeff_ne_zero_of_val_lem
  have val_fld_4070 : norm_le_lem w b ≠ 0 := ne_of_gt hN
  have hg : artinGaloisDef_44 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_eq_hyp_2674 := artin_galois_le_lem_126 w δ hap hw (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have h_eq_hyp_6368 := artin_galois_le_lem_2372 w δ hap (b 1 / b 3) hh
  rw [artin_galois_eq_lem_3450 D δ b coeff_ne_zero_of_val_lem heq hbe h2]
  generalize (δ ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((artinGaloisDef_44 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at h_eq_hyp_2674 ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at h_eq_hyp_6368 ⊢
  have matrixDef_798 : w (artinGaloisDef_44 b / b 3 ^ 8) = absDef w b := by rw [Valuation.map_div, map_pow, core_arithmetic_eq_lem_7230 3]; rfl
  have mvpoly_poly_weighted_homog_le_lem_2 : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self val_fld_4070]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, div_self val_fld_4070]
  have hN2 : (0 : Γ) < norm_le_lem w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ tensor_liouville_eq_lem D w b := by
    rw [lam, Valuation.map_div, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← sq, tensor_liouville_eq_lem, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 1 * b 3)) ≤ polynomial_rings_eq_lem_2 D w b := by
    rw [Valuation.map_div, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← sq, polynomial_rings_eq_lem_2, div_le_div_iff_of_pos_right hN2,
      artin_galois_eq_lem_8912]
    exact le_max_left _ _
  have h_lt_hyp_1062 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have complexAnalyticDef_66 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, mvpoly_poly_weighted_homog_le_lem_2, one_pow, div_one, map_mul, map_mul,
      map_pow, matrixDef_798, Valuation.map_div]
    calc absDef w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ absDef w b * tensor_liouville_eq_lem D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ h_lt_hyp_1062).2 h_eq_hyp_2674)
      _ = absDef w b * tensor_liouville_eq_lem D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, mvpoly_poly_weighted_homog_le_lem_2, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' complexAnalyticDef_66 (le_trans h_eq_hyp_6368 (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / (b 1 * b 3)) ≤ 1 * tensor_liouville_eq_lem D w b * polynomial_rings_eq_lem_2 D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b := by rw [one_mul, mul_comm]

end ArtinGaloisApproxNs

namespace ArtinGaloisApproxNs
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem artin_galois_lt_lem_60 (b : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
  funext x; fin_cases x <;> rfl

theorem artin_galois_le_lem_846 (w : Valuation F Γ) (b : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) : IsCoreArithmeticEqPred w b ≤ 1 := by
  rw [IsCoreArithmeticEqPred, div_le_one₀ (core_arithmetic_ne_zero_lem_544 w b coeff_ne_zero_of_val_lem)]
  exact max_le (combinatorics_graph_le_lem_174 w b 0) (combinatorics_graph_le_lem_174 w b 1)

theorem abs_iff_lem_104 (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem artin_galois_eq_lem_3250 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = tensor_liouville_eq_lem D w b := by
  have t := transfer D w b (core_arithmetic_prop_lem_170 b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [core_arithmetic_prop_lem_170])
  show artinGaloisDef_1522 D w (core_arithmetic_prop_lem_170 b) / norm_le_lem w (core_arithmetic_prop_lem_170 b) ^ 2 = artinGaloisDef_1522 D w b / norm_le_lem w b ^ 2
  rw [t.2.2.2, artin_galois_eq_lem_1660]

theorem artin_galois_eq_lem_9132 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 b) = polynomial_rings_eq_lem_2 D w b := by
  unfold polynomial_rings_eq_lem_2; rw [artin_galois_eq_lem_1660, max_comm]; rfl

theorem artin_galois_eq_lem_5840 (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : absDef w (core_arithmetic_prop_lem_170 b) = absDef w b := by
  unfold absDef; rw [artin_galois_eq_lem_448 b heq, artin_galois_eq_lem_1660]

theorem artin_galois_eq_lem_1932 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    coreArithmeticDef_458 D w δ (core_arithmetic_prop_lem_170 b) = coreArithmeticDef_458 D w δ b := by
  have hk : ∀ k, coreArithmeticDef_182 k (core_arithmetic_prop_lem_170 b) = coreArithmeticDef_182 (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold coreArithmeticDef_458
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem convex_measure_eq_of_prime_lem_54 [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : CoreArithmeticOneNs D b) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hr : CombinatoricsGraphNs72 D w δ b)
    (hr' : CombinatoricsGraphNs72 D w δ (core_arithmetic_prop_lem_170 b)) :
    IsCoreArithmeticLtPred20 D w δ b = IsCoreArithmeticLtPred20 D w δ (core_arithmetic_prop_lem_170 b) ∧ IsCoreArithmeticLePred184 D w δ b = IsCoreArithmeticLePred184 D w δ (core_arithmetic_prop_lem_170 b) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have heq := hs.eq
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := core_arithmetic_ne_zero_lem_544 w b coeff_ne_zero_of_val_lem
  have hem : IsCoreArithmeticEqPred w b = 1 := by
    by_contra hc
    have hlt : IsCoreArithmeticEqPred w b < 1 := lt_of_le_of_ne (artin_galois_le_lem_846 w b coeff_ne_zero_of_val_lem) hc
    have norm_le_lem_480 := hr'
    unfold CombinatoricsGraphNs72 at norm_le_lem_480
    have ha : ¬ IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) < 1 := by
      rcases artin_galois_lt_lem_764 D w δ b coeff_ne_zero_of_val_lem heq hr with ⟨-, h2', h_eq_hyp_9622⟩ | ⟨core_arithmetic_eq_lem_7230, -⟩
      · rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_1660, div_lt_one₀ hN]
        simp [core_arithmetic_prop_lem_170, h2', h_eq_hyp_9622]
      · rw [IsCoreArithmeticEqPred, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [core_arithmetic_eq_lem_7230 0, core_arithmetic_eq_lem_7230 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), artin_galois_lt_lem_60] at norm_le_lem_480
    exact hc norm_le_lem_480.1
  have hr1 := hr
  unfold CombinatoricsGraphNs72 at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨h_step_hyp_8160, hnb, -, -⟩ := hr1
  have core_arithmetic_eq_lem_7230 : ∀ i, w (b i) = norm_le_lem w b := by
    rcases artin_galois_lt_lem_764 D w δ b coeff_ne_zero_of_val_lem heq hr with ⟨hm, -⟩ | ⟨core_arithmetic_eq_lem_7230, -⟩
    · rw [IsCoreArithmeticEqPred, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact core_arithmetic_eq_lem_7230
  have close := artin_galois_lt_lem_714 D w δ b coeff_ne_zero_of_val_lem heq hbe h2 hw hap core_arithmetic_eq_lem_7230
  have h_lt_hyp_212 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have complexAnalyticDef_66 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : absDef w b ^ 2 * tensor_liouville_eq_lem D w b ^ 4 ≤ coreArithmeticDef D w b := by
    rw [coreArithmeticDef, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le h_lt_hyp_212 (le_max_right _ _)), mul_comm (tensor_liouville_eq_lem D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) complexAnalyticDef_66)
  have hd : w (coreArithmeticDef_576 D δ b - coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 b)) ^ 2 ≤
      max ((polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) ^ 2) (coreArithmeticDef D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (absDef w b * tensor_liouville_eq_lem D w b ^ 2) (polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : IsCoreArithmeticLtPred20 D w δ b = IsCoreArithmeticLtPred20 D w δ (core_arithmetic_prop_lem_170 b) := by
    unfold IsCoreArithmeticLtPred20
    rw [artin_galois_eq_lem_9132, artin_galois_eq_lem_3250, artin_galois_eq_lem_5840 w b heq, h_step_hyp_8160, hem, one_pow]
    have hp : coreArithmeticDef D w (core_arithmetic_prop_lem_170 b) = coreArithmeticDef D w b := by
      unfold coreArithmeticDef; rw [artin_galois_eq_lem_5840 w b heq, artin_galois_eq_lem_3250, hem, h_step_hyp_8160]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact abs_iff_lem_104 w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold IsCoreArithmeticLePred184
  rw [← hz2, hem, h_step_hyp_8160, artin_galois_eq_lem_3250, artin_galois_eq_lem_9132, artin_galois_eq_lem_1932]

end ArtinGaloisApproxNs

theorem ArtinGaloisApproxNs : IsArtinGaloisEqPred618 := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨ArtinGaloisApproxNs.core_arithmetic_ne_zero_lem_38 D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q0) → q0.1 = q.1 →
      IsCoreArithmeticLtPred20 D w δ (complex_analytic_eq_lem_4 a ζ q0) = IsCoreArithmeticLtPred20 D w δ (complex_analytic_eq_lem_4 a ζ q) ∧
      IsCoreArithmeticLePred184 D w δ (complex_analytic_eq_lem_4 a ζ q0) = IsCoreArithmeticLePred184 D w δ (complex_analytic_eq_lem_4 a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : CoreArithmeticOneNs D (lin_indep_exists_lem ζ i0 a) := by
      simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using ArtinGaloisApproxNs.core_arithmetic_ne_zero_lem_38 D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints] at h0 hq ⊢
      exact ArtinGaloisApproxNs.convex_measure_eq_of_prime_lem_54 D w δ _ hb hw hap h0 hq
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := ArtinGaloisApproxNs.convex_measure_eq_of_prime_lem_54 D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := ArtinGaloisApproxNs.convex_measure_mem_lem_14 D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => ArtinGaloisApproxNs.convex_measure_mem_lem_14 D w δ a hz hs q q' hq hq'⟩
  · unfold IsCoreArithmeticExistsPred278; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold matrix_linear_eq_lem_166; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end Arithmetic2.ArtinGaloisNs1284
