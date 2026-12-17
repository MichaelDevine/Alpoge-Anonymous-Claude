import Proofs.General.AuxLemmas610
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq11

noncomputable section

open MvPolynomial aux_sym_5167.AuxNs5459.AuxNs365

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs365

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}

theorem of_mvpoly_poly_lem_38 {M : ℕ} {x : Fin (M + 1) → K} {C : Pair (M + 1) n}
    {u : AuxNs804 C Z} (h_step_35767 : mvpolyPolyLinIndepDef_3) (hL : mvpolyPolyComplexDef_17 x ξ t Δ u) {m : ℕ}
    (c : Fin m → ℂ) (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.aux_sym_8060,
      ‖∑ a, c a * auxDef_11006 p (F a)‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 u.num 1 p) ^ E ≤ B * (1 + aux_sym_1914 p.1) ^ j)
    (a : Fin m) : AuxNs6166 k x ξ E j (auxDef_7241 ξ t (F a)) := by
  obtain ⟨aux_sym_5944, hX⟩ := hL
  choose X h_step_49806 h_step_53184 using hX
  intro b
  have h_step_6291 := h_step_35767 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * mvpolyDef_126 l ^ j)) (B * ((n : ℝ) + 1) ^ j) aux_sym_5944 hc ?_ a
  · refine aux_lem_23938 (pow_ne_zero E (aeval_ne_zero_lem_13 aux_sym_5944)) ?_
    have hg : (fun l => auxDef_7241 ξ t (Polynomial.C (Δ ^ E * mvpolyDef_126 l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [poly_aeval_eq_of_mvpoly_lem_7, map_mul, map_pow, map_pow, aeval_eq_lem_16]
    have hf : auxDef_7241 ξ t (F a * X b ^ E) = auxDef_7241 ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← eq_of_mvpoly_poly_lem_56, map_mul, map_pow, eq_of_mvpoly_poly_lem_56, eq_of_mvpoly_poly_lem_56, h_step_53184 b]
      ring
    rw [hg, hf] at h_step_6291
    exact h_step_6291
  · intro p hp
    set D := eval p.1 Z.aux_sym_8326
    have hD : D ≠ 0 := hp.2
    have h_step_55233 : auxDef_11006 p (X b) = Z.aux_sym_177 u.num 1 p b * D := by
      rw [eq_of_mvpoly_poly_lem_27, ← h_step_49806 b]
      simp only [aux_sym_280.aux_sym_177, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * aux_sym_636 (aux_sym_4501 (F a * X b ^ E)) p =
        (∑ a, c a * auxDef_11006 p (F a)) * (Z.aux_sym_177 u.num 1 p b * D) ^ E := by
      simp only [← eq_of_mvpoly_poly_lem_27, map_mul, map_pow, h_step_55233, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => aux_sym_636 (aux_sym_4501 (Polynomial.C (Δ ^ E * mvpolyDef_126 l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← eq_of_mvpoly_poly_lem_27, poly_alg_hom_eq_of_mvpoly_lem_5, map_mul, map_pow, map_pow, ← aux_sym_5944.1, map_mul, map_pow,
        map_pow, alg_hom_complex_lem_17]
    rw [hsum, hG]
    set σ := ∑ a, c a * auxDef_11006 p (F a)
    set Y := Z.aux_sym_177 u.num 1 p
    have hn : aux_sym_1914 (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [aux_sym_1914, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have h_step_5484 : ‖Y b‖ ^ 2 ≤ aux_sym_1914 Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have hpos : 0 < (1 + aux_sym_1914 p.1) ^ j := by
      have : 0 ≤ aux_sym_1914 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + aux_sym_1914 p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * aux_sym_1914 Y ^ E := by
        have : 0 ≤ aux_sym_1914 Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith [hb p hp]
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * aux_sym_1914 Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_step_5484 E) (by positivity)
        _ ≤ B * (1 + aux_sym_1914 p.1) ^ j := hb p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (complex_norm_le_lem_142 p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs365

namespace aux_sym_5167.AuxNs5459.AuxNs376

open AuxNs365 in
theorem AuxNs3905 : AuxNs4548 := by
  intro h_step_35767 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, h_step_2522, hFc⟩ := aux_lem_13 k S
  have aux_sym_5944 := hL.1
  set d := Z.eqn.natDegree
  have aux_sym_8921 : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, auxDef_7241 ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact aux_sym_8921 i a
    by_contra aux_sym_8036
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt aux_sym_8036).2 (Polynomial.mem_degreeLT.1 hQ')
    exact aux_sym_8036 (eq_zero_of_mvpoly_poly_lem_13 aux_sym_5944 hlt h0)
  have h_step_26873 : ∀ i, S i ∈ Submodule.span ℂ (aux_sym_4501 '' A) := by
    intro i
    rw [h_step_2522 i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [mvpoly_poly_eq_of_complex_lem_2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨w, hw, h_step_3140⟩ := aux_sym_357 ξ t A (Set.finite_range _) hinj S hS h_step_26873
  refine ⟨w, hw, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hwa⟩ := h_step_3140 a
  rw [hwa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine of_mvpoly_poly_lem_38 h_step_35767 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [h_step_2522 i, mvpoly_poly_of_complex_lem_3] at this

end aux_sym_5167.AuxNs5459.AuxNs376
