import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs2196CoeffEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs1710CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsNs2136AbsLe2200

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46

open PolynomialRingsNs2196 CoreArithmeticNs1710 PolynomialRingsNs2136

variable {g : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem polynomial_rings_eq_lem_2776 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : CoreArithmeticNs2430 A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).combinatorics_graph_eq_of_finrank_lem co = ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co := rfl

private theorem abs_le_lem_2322 {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 k P) (hk : k ≤ k') :
    Bounded2 k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem mvpoly_poly_le_lem_90 {σ : Type} (k : ℕ) : Bounded2 k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem mvpoly_poly_iff_lem_8 {A : Type} [CommRing A] (C : CoreArithmeticNs2430 A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem core_arithmetic_le_lem_2530 (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem polynomial_rings_le_lem_668 (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem combinatorics_graph_le_lem_1892 (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem polynomial_rings_le_lem_1368 (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem card_le_lem_246 (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ IsPolynomialRingsEqPred900 g := by
  have h3 := core_arithmetic_le_lem_3034 hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact polynomial_rings_le_lem_668 hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (core_arithmetic_le_lem_2234 hK hE).trans (core_arithmetic_le_lem_2162 hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem polynomial_rings_eq_lem_4622 : IsCoreArithmeticEqPred1548 := by
  intro h_step_hyp_58270 val_fld_3094 val_fld_5762 val_fld_3016 val_fld_5004 val_fld_618 g N S co hg hS h_step_hyp_4160 hrange
  obtain ⟨R, _, t, C, ht, h_step_hyp_35444, hCS, hsurj, huniv, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := val_fld_5004 g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with h_step_hyp_26958
  set M := 12 * (4 * g ^ 2 - 1) + 1 with h_step_hyp_22732
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with h_step_hyp_44482
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [h_step_hyp_44482, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (core_arithmetic_le_lem_2530 hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let matrix_det_ne_zero_of_lin_indep_lem_4 : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let prop_fld_1236 : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.IsMvpolyPolyDerivExistsPred28 t₂ (matrix_det_ne_zero_of_lin_indep_lem_4 i) (prop_fld_1236 i) d := fun i => polynomial_rings_exists_lem_652 val_fld_3016 h_step_hyp_35444 hg hu ht₂ _ _
  choose d h_nat_deg_le_hyp_34 using hd
  obtain ⟨ν, h_le_hyp_8874, h_step_hyp_34864, hrep⟩ := val_fld_3094.1 R (Option (Fin N)) (fun o => o.elim t (C.combinatorics_graph_eq_of_finrank_lem co)) hsurj
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := core_arithmetic_le_lem_3034 hg
  have h_le_hyp_6972 : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := matrix_linear_eq_of_mvpoly_poly_lem_444.trans (combinatorics_graph_le_lem_1586 h_le_hyp_6972 g)
  have hf : ∀ j ≤ M, AbelianHeightsNs314 ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := supp_coeff_le_of_mvpoly_poly_lem_80 R (RingHom.id R) ν h_le_hyp_8874 (h_step_hyp_34864 none) (fun p => h_step_hyp_34864 (some p)) j
    rw [mvpoly_poly_iff_lem_8] at h
    exact ((val_fld_5762 R ν h_le_hyp_8874).2.1 _ _ h).1 _ (combinatorics_graph_le_lem_1586 (by omega) g)
  have h_step_hyp_47216 : small g ≤ ex^[5] g := core_arithmetic_le_lem_3744 g
  have h2 : 2 ≤ ex^[5] g := (polynomial_rings_le_lem_1368 hg).trans (matrix_linear_eq_of_mvpoly_poly_lem_444.trans (combinatorics_graph_le_lem_1586 (by norm_num) g))
  have h_le_hyp_1062 : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (abs_le_lem_2322 ν h_le_hyp_8874 _) (h_step_hyp_34864 none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact core_arithmetic_le_lem_6196 h2 h_step_hyp_47216)).trans (combinatorics_graph_le_lem_1586 (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((polynomial_rings_le_lem_668 hg).trans hn)
  have h_mem_hyp_3106 : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    polynomial_rings_prop_lem_1524 val_fld_3016 val_fld_5762 hg (h_nat_deg_le_hyp_34 i) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 h_step_hyp_35444 le_rfl)
      (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 h_step_hyp_35444 (by omega)) (polynomial_rings_prop_lem_1166 h_step_hyp_35444 (by omega) _) (polynomial_rings_prop_lem_1166 h_step_hyp_35444 (by omega) _)
      (fun F₁ hF₁ => deriv_prop_of_mvpoly_poly_lem_8 val_fld_3016 h_step_hyp_35444 hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => deriv_eq_of_mvpoly_poly_lem_128 val_fld_3016 h_step_hyp_35444 hg hu _ _ F₂ hF₂ hy)
      ν h_le_hyp_8874 n₀ hn hf h_le_hyp_1062 (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, Bounded2 (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.combinatorics_graph_eq_of_finrank_lem co)) P = d i :=
    fun i => hrep (d i) s (h_mem_hyp_3106 i)
  choose P hPb h_eq_hyp_4996 using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, Bounded2 ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => val_fld_3094.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ h_step_hyp_1034 h_step_hyp_15626 using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ IsPolynomialRingsEqPred900 g := by
    have det_eq_lem_132 : 2 ≤ s := h2.trans (combinatorics_graph_le_lem_1586 (by omega) g)
    have hss : small g ≤ s := h_step_hyp_47216.trans (combinatorics_graph_le_lem_1586 (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := core_arithmetic_le_lem_6196 det_eq_lem_132 le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := core_arithmetic_le_lem_6196 hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (core_arithmetic_le_lem_2162 hg (combinatorics_graph_le_lem_1892 hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ IsPolynomialRingsEqPred900 g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact card_le_lem_246 hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_1034 _) hsize
    · exact mvpoly_poly_le_lem_90 _
  intro R' _ D hu' h_step_hyp_43102 h_exists_hyp_264 h_mem_hyp_3828 L _ _ ρ
  set D' := D.map ρ with hD'
  have h_mem_hyp_2736 : D'.CoreArithmeticModelNs := BaseChange.artin_galois_prop_lem_444 ρ h_step_hyp_43102
  have h_step_hyp_31106 : D'.PolynomialRingsNs74 := BaseChange.coeff_eq_zero_lem_128 ρ h_exists_hyp_264
  have h_step_hyp_9502 : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', h_le_hyp_10960⟩ := huniv L D' h_step_hyp_9502 h_mem_hyp_2736 h_step_hyp_31106 (by rw [hD', ← h_mem_hyp_3828]; rfl)
  have h_eq_hyp_966 : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have zmodDef_48 : ∀ i, ρ (aeval (D.combinatorics_graph_eq_of_finrank_lem co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, ← polynomial_rings_eq_lem_2776, ← hD', ← h_le_hyp_10960, polynomial_rings_eq_lem_2776, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, h_step_hyp_15626 i R (C.combinatorics_graph_eq_of_finrank_lem co) t ht,
      map_mul, map_pow, map_natCast, h_eq_hyp_4996]
  have hiff : ∀ i, ρ (aeval (D.combinatorics_graph_eq_of_finrank_lem co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [zmodDef_48]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ h_step_hyp_9502) h⟩
  have h_eq_hyp_6406 : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [val_fld_618 L g D' (ρ' t₂) hg h_step_hyp_9502 h_eq_hyp_6406 h_mem_hyp_2736]
  have h_step_hyp_31010 : IsUnit (small g : L) := isUnit_iff_ne_zero.2 h_step_hyp_9502
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨matrix_det_ne_zero_of_lin_indep_lem_4 i, prop_fld_1236 i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← h_le_hyp_10960]
      exact polynomial_rings_prop_lem_494 val_fld_3016 h_step_hyp_35444 hg hu ht₂ (h_nat_deg_le_hyp_34 i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', h_le_hyp_7148⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have matrix_linear_eq_lem_7622 : matrix_det_ne_zero_of_lin_indep_lem_4 i = b := rfl
    have h_eq_hyp_3234 : prop_fld_1236 i = b' := rfl
    have mvpoly_poly_coeff_eq_lem_106 : D'.IsMvpolyPolyDerivExistsPred28 (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← h_le_hyp_10960, ← matrix_linear_eq_lem_7622, ← h_eq_hyp_3234]
      exact polynomial_rings_prop_lem_494 val_fld_3016 h_step_hyp_35444 hg hu ht₂ (h_nat_deg_le_hyp_34 i) ρ'
    have heq := polynomial_rings_eq_lem_2552 val_fld_3016 h_mem_hyp_2736 hg h_step_hyp_31010 h_eq_hyp_6406 hd' mvpoly_poly_coeff_eq_lem_106
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact h_le_hyp_7148

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
