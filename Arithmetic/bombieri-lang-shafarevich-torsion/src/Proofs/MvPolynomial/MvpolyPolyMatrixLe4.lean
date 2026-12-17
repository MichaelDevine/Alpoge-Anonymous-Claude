module
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs291
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs3913

section Degrees
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (aux_sym_3549 : γ → k)

omit [Fintype γ] in
theorem mvpoly_option_le_lem (b : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval₂Hom (Int.castRingHom (MvPolynomial (Option (Fin s)) k))
      (Sum.elim (fun g => C (aux_sym_3549 g)) (fun i => X (some i))) b).totalDegree ≤ b.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial (Option (Fin s)) k)) (b.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => totalDegree_pow _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  show _ ≤ d i
  calc d i * (Sum.elim (fun g => C (aux_sym_3549 g)) (fun i => (X (some i) : MvPolynomial (Option (Fin s)) k)) i).totalDegree
      ≤ d i * 1 := by
        gcongr
        rcases i with g | i
        · simp
        · simp [totalDegree_X]
    _ = d i := mul_one _

omit [Fintype γ] in
theorem mvpoly_le_lem_333 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (e : ℕ)
    (he : ∀ n, h.coeff n ≠ 0 → n + (h.coeff n).totalDegree ≤ e) : (subst aux_sym_3549 h).totalDegree ≤ e := by
  rw [subst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hn' := he n (Polynomial.mem_support_iff.mp hn)
  have := mvpoly_option_le_lem aux_sym_3549 (h.coeff n)
  have hX : ((X none : MvPolynomial (Option (Fin s)) k) ^ n).totalDegree ≤ n :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  omega

omit [Fintype γ] in
theorem mvpoly_le_of_poly_lem_2 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : AuxNs4315 g h) : (subst aux_sym_3549 h).totalDegree ≤ 2 * g := by
  refine mvpoly_le_lem_333 aux_sym_3549 h _ fun n hn => ?_
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn).trans hh.1
  have h2 := (hh.2 n).1
  omega

omit [Fintype γ] in
theorem mvpoly_poly_le_lem_61 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : AuxNs4315 g h) : (subst aux_sym_3549 (Polynomial.derivative h)).totalDegree ≤ 2 * g := by
  refine mvpoly_le_lem_333 aux_sym_3549 _ _ fun n hn => ?_
  rw [Polynomial.coeff_derivative] at hn ⊢
  have hn1 : h.coeff (n + 1) ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 : (h.coeff (n + 1) * ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1)).totalDegree ≤ g := by
    refine (totalDegree_mul _ _).trans ?_
    have : ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1).totalDegree = 0 := by
      rw [show ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1) = C ((n : ℤ) + 1) by simp, totalDegree_C]
    rw [this, add_zero]
    exact (hh.2 (n + 1)).1
  omega

theorem aux_sym_6705 {τ : Type} (m : τ) (b : MvPolynomial τ ℤ) :
    (pderiv m b).totalDegree ≤ b.totalDegree := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change Finsupp.degree (d - Finsupp.single m 1) ≤ Finsupp.degree d
  exact Finsupp.degree_mono tsub_le_self

omit [Fintype γ] in
theorem mvpoly_poly_eq_lem_64 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (m : γ ⊕ Fin s) (n : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (pderiv m b)).coeff n = pderiv m (h.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

omit [Fintype γ] in
theorem mvpoly_poly_le_lem_42 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : AuxNs4315 g h)
    (m : γ ⊕ Fin s) : (subst aux_sym_3549 (h.sum fun n b => Polynomial.monomial n (pderiv m b))).totalDegree ≤ 2 * g := by
  refine mvpoly_le_lem_333 aux_sym_3549 _ _ fun n hn => ?_
  rw [mvpoly_poly_eq_lem_64] at hn ⊢
  have hn1 : h.coeff n ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 := (aux_sym_6705 m (h.coeff n)).trans (hh.2 n).1
  omega

theorem mvpoly_le_of_poly_lem_6 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : AuxNs4315 g h)
    (ζ : γ ⊕ Fin s → k) : (mvpolyPolyOptionDef_7 aux_sym_3549 ζ h).totalDegree ≤ 2 * g := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact mvpoly_poly_le_lem_42 aux_sym_3549 hh m

omit [Fintype σ] [DecidableEq σ] in
theorem mvpoly_le_of_poly_lem_7 {g : ℕ} (hW : AuxNs4315 g 𝒮.W) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : AuxNs4315 g h) (ζ : γ ⊕ Fin s → k) : (mvpolyPolyDef_31 𝒮 aux_sym_3549 ζ h).totalDegree ≤ 4 * g := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := mvpoly_le_of_poly_lem_6 aux_sym_3549 hh ζ
    have := mvpoly_poly_le_lem_61 aux_sym_3549 hW
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := mvpoly_poly_le_lem_61 aux_sym_3549 hh
    have := mvpoly_le_of_poly_lem_6 aux_sym_3549 hW ζ
    omega

omit [Fintype γ] [DecidableEq σ] in
theorem mvpoly_card_le_lem_16 {g : ℕ} (hW : AuxNs4315 g 𝒮.W) (hB : AuxNs4315 g 𝒮.B)
    (hA : ∀ l, AuxNs4315 g (𝒮.A l)) : (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_mul (subst aux_sym_3549 (Polynomial.derivative 𝒮.W)) (subst aux_sym_3549 𝒮.B)
  have h2 := mvpoly_poly_le_lem_61 aux_sym_3549 hW
  have h3 := mvpoly_le_of_poly_lem_2 aux_sym_3549 hB
  have h4 : (∏ l, subst aux_sym_3549 (𝒮.A l)).totalDegree ≤ card (σ ⊕ Fin r) * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => mvpoly_le_of_poly_lem_2 aux_sym_3549 (hA l)).trans ?_
    simp
  nlinarith

theorem mvpoly_card_le_lem_21 {g : ℕ} (hW : AuxNs4315 g 𝒮.W) (hB : AuxNs4315 g 𝒮.B)
    (hA : ∀ l, AuxNs4315 g (𝒮.A l)) (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) :
    (mvpolyDef_26 𝒮 aux_sym_3549 ζ l).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  have hN : 1 ≤ card (σ ⊕ Fin r) := Fintype.card_pos_iff.mpr ⟨l⟩
  obtain ⟨N, hN'⟩ : ∃ N, card (σ ⊕ Fin r) = N + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (mvpolyPolyDef_31 𝒮 aux_sym_3549 ζ (𝒮.A l) * subst aux_sym_3549 𝒮.B - mvpolyPolyDef_31 𝒮 aux_sym_3549 ζ 𝒮.B * subst aux_sym_3549 (𝒮.A l)).totalDegree ≤
      6 * g := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := mvpoly_le_of_poly_lem_7 𝒮 aux_sym_3549 hW (hA l) ζ
      have := mvpoly_le_of_poly_lem_2 aux_sym_3549 hB
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := mvpoly_le_of_poly_lem_7 𝒮 aux_sym_3549 hW hB ζ
      have := mvpoly_le_of_poly_lem_2 aux_sym_3549 (hA l)
      omega
  have h2 : (∏ l' ∈ Finset.univ.erase l, subst aux_sym_3549 (𝒮.A l')).totalDegree ≤ N * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l' _ => mvpoly_le_of_poly_lem_2 aux_sym_3549 (hA l')).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hN', smul_eq_mul]
    simp
  rw [hN']
  nlinarith

theorem mvpoly_card_le_lem_22 {g : ℕ} (hW : AuxNs4315 g 𝒮.W) (hB : AuxNs4315 g 𝒮.B)
    (hA : ∀ l, AuxNs4315 g (𝒮.A l)) (I : Fin s → σ ⊕ Fin r) :
    (mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I).totalDegree ≤ s * ((card (σ ⊕ Fin r) + 2) * (2 * g)) := by
  rw [mvpolyMatrixDetDef_27, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin s)) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => mvpoly_card_le_lem_21 𝒮 aux_sym_3549 hW hB hA _ _).trans ?_
  simp

theorem aux_le_lem_3946 {a g s N : ℕ} (hs : s ≤ a) (hN : N ≤ a) :
    (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) ≤ aux_sym_6031 a g := by
  have h1 : (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) = (s + 1) * (N + 2) * (2 * g) := by ring
  have h2 : (s + 1) * (N + 2) * (2 * g) ≤ (a + 2) * (a + 2) * ((g + 2) * (g + 2)) := by
    gcongr
    · omega
    · omega
    · nlinarith
  have h3 : (a + 2) * (g + 2) ≤ (a + g + 2) ^ 2 := by nlinarith
  have h4 : (a + 2) * (a + 2) * ((g + 2) * (g + 2)) ≤ (a + g + 2) ^ 4 := by
    calc (a + 2) * (a + 2) * ((g + 2) * (g + 2)) = ((a + 2) * (g + 2)) ^ 2 := by ring
      _ ≤ ((a + g + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (a + g + 2) ^ 4 := by ring
  have h5 : (a + g + 2) ^ 4 ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [h1]
  exact h2.trans (h4.trans (h5.trans (le_of_eq rfl)))

theorem aux_le_lem_7956 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {a g : ℕ} (hg : 𝒮.AuxNs32 ρ g) (hs : s ≤ card σ)
    (ha : card σ + r ≤ a) (aux_sym_6987 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    (subst aux_sym_3549 𝒮.W).totalDegree ≤ aux_sym_6031 a g ∧ (mvpolyPolyOptionDef_5 𝒮 aux_sym_3549 * mvpolyMatrixDetDef_27 𝒮 aux_sym_3549 I).totalDegree ≤ aux_sym_6031 a g ∧
      (mvpolyOptionSumDef_4 𝒮 aux_sym_3549 aux_sym_6987 I l).totalDegree ≤ aux_sym_6031 a g := by
  obtain ⟨-, hW, hB, hA, -⟩ := hg
  have hN : card (σ ⊕ Fin r) ≤ a := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_step_19720 := aux_le_lem_3946 (g := g) (hs.trans (by omega)) hN
  have hD := mvpoly_card_le_lem_16 𝒮 aux_sym_3549 hW hB hA
  have hM := fun I => mvpoly_card_le_lem_22 𝒮 aux_sym_3549 hW hB hA I
  have hL := fun ζ l => mvpoly_card_le_lem_21 𝒮 aux_sym_3549 hW hB hA ζ l
  refine ⟨?_, ?_, ?_⟩
  · refine (mvpoly_le_of_poly_lem_2 aux_sym_3549 hW).trans (le_trans ?_ h_step_19720)
    nlinarith
  · exact (totalDegree_mul _ _).trans ((add_le_add hD (hM I)).trans h_step_19720)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hL _ l) (hM I)).trans h_step_19720)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_mul _ _).trans ((add_le_add (hL _ (I i)) (hM _)).trans h_step_19720)
end Degrees
end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs2066.AuxNs291
