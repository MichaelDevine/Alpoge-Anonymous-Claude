import Proofs.AbelianHeights.CoreArithmeticNs2522PolynomialRingsMvpoly
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs2522CardProdMemPart2
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois554

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Height Module NumberField

def artinGaloisDef_1374 (g d n c s m : ℕ) : ℕ := d * (coreArithmeticDef_2118 n * (m ^ 2 + (4 ^ g * d + d * (d * coreArithmeticDef_418 d) + d)) +
  s + (coreArithmeticDef_2118 n * d + 1) * (d * (c + (g + 1) * (3 * d * coreArithmeticDef_418 d) + (g + 1))))

def artinGaloisDef_784 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N c d : ℕ) : ℕ :=
  let n := artinGaloisDef_554 g k N d
  artinGaloisDef_1374 g d n c (∑ t ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1)), C m t)
    (IsMvpolyPolyNeZeroPred g (2 * k) (artinGaloisDef_1532 e N d n))

private theorem artin_galois_le_lem_590 {S d u v w x m h η l : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (hu : 0 ≤ u) (core_arithmetic_eq_lem_15176 : 0 ≤ v) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hη : 0 ≤ η) (hl : 0 ≤ l)
    (key : (S * d + 1) * (h - d * (u + x * l)) ≤ S * (η * m + d * h + (v + d * l) + d) + w * (1 + l)) :
    h ≤ (S * (m + (v + d)) + w + (S * d + 1) * (d * (u + x))) * (η + 1 + l) := by
  have r : 0 ≤ (S * d + 1) * d := by positivity
  have : 0 ≤ S * (m * (1 + l) + v * (η + l) + d * η) + w * η + (S * d + 1) * d * (u * (η + l) + x * (η + 1)) := by
    positivity
  linarith

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c d : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem ArtinGaloisNs2794.artin_galois_prop_of_mvpoly_poly_lem_154 (matrix_linear_dvd_of_ideal_prime_lem : WittSubspaceNs424.PolynomialRingsNs780 e C) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c) (N₀ : N ≠ 0)
    (even : Even N) (k₀ : k ≠ 0) (deg : finrank ℚ L ≤ d) (o : ArtinGaloisNs2794 g N L) {Ω i} (h_step_hyp_61992 : o.Ω = Ω) (hi : o.i = i)
    (D : PolynomialRingsNs1394 K L Ω (2 * k) N) {a : V (Fin g)}
    (hp : ∀ (j : ℕ) (s : L ≃ₐ[K] L), PolynomialRingsRepresentsNs i (s ∘ o.y j) fun b => D.form s b (j • a))
    (dense : ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
      (∀ j : ℕ, Q.eval (D.trace i δ · (j • a)) = 0) → ∀ x, Q.eval (D.trace i δ · x) = 0) {η : ℝ}
    (abelian_heights_le_lem_190 : o.AbelianHeightsNs536 η) :
    logHeight (o.y 0) ≤ artinGaloisDef_784 e C g k N c d * (η + 1 + Real.log |(discr K : ℝ)|) := by
  classical
  subst h_step_hyp_61992 hi
  obtain ⟨n, hn⟩ : ∃ n, n = artinGaloisDef_554 g k N d := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = IsMvpolyPolyNeZeroPred g (2 * k) (artinGaloisDef_1532 e N d n) := ⟨_, rfl⟩
  have d₀ : 0 < finrank K L := finrank_pos
  have tower := finrank_mul_finrank ℚ K L
  have d₁ : finrank K L ≤ d := (Nat.le_mul_of_pos_left _ finrank_pos).trans (tower.trans_le deg)
  have d₂ : finrank ℚ K ≤ d := (Nat.le_mul_of_pos_right _ d₀).trans (tower.trans_le deg)
  obtain ⟨δ, ω, frame⟩ := finrank_prop_lem_4 L
  have hF : coreArithmeticDef_418 (finrank ℚ L) ≤ coreArithmeticDef_418 d := by
    unfold coreArithmeticDef_418
    gcongr
  have ne (j : ℕ) (s) : ∃ l, D.form s l (j • a) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := o.core_arithmetic_prop_of_matrix_lem_110 j
    obtain ⟨κ', inf_place_fld_8, h'⟩ := hp j s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 o.absDef_314 even N₀ (j • o.a))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero inf_place_fld_8 fun z => hl ((congrFun h l).trans
      (mul_eq_zero_of_right κ (by simpa using z))))⟩
  choose J matrix_eq_zero_lem_168 using ne 0
  have hE := D.finrank_prod_eq_lem_12 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => matrix_eq_zero_lem_168 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.finrank_eq_lem_134 o.i δ
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[K] L) → MatrixLinearNs1568 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, log_height_exp_card_exists_lem, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, artinGaloisDef_554, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) d₁)).trans le_self_add
  set h := logHeight (o.y 0) / finrank K L
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h₁ : logHeight (o.y 0) ≤ d * h := by
    rw [← div_mul_cancel₀ (logHeight (o.y 0)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
    gcongr
  have h_eq_hyp_66 := abelian_heights_le_lem_190.tensor_liouville_le_lem_6
  have l₀ : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hl : Real.log |(discr K : ℝ)| = l at l₀
  have key := witt_subspace_prop_of_mvpoly_poly_lem_42 matrix_linear_dvd_of_ideal_prime_lem (o.i.comp (algebraMap K L)) (n := n) (r := coreArithmeticDef_2118 n * d + 1)
    (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l => D.trace o.i δ l x) (fun x => matrixDerivDef_6 (D.trace o.i δ) x)
    (AbelianHeightsNs520.abelian_heights_eq_lem_124 o.absDef_314 theta hE E₀ hS) (fun j Q hQ z x => deriv_sum_eq_zero_of_mvpoly_poly_lem_22 (fun l => (theta l).artin_galois_prop_lem_1672) hQ
      (AbelianHeightsNs520.mvpoly_poly_eq_zero_lem_22 o.absDef_314 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.artin_galois_ne_zero_lem_294 o.absDef_314 frame N₀ even x.2)
    (fun f => (AbelianHeightsNs520.mvpoly_poly_ne_zero_lem_38 o.absDef_314 theta (by positivity) (even_two_mul k) (by positivity) f).imp
      fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, artinGaloisDef_554]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold wittSubspaceDef_174
      gcongr) (hn ▸ le_add_self) (t := fun j : Fin m => ⟨j.1 • a, ne j⟩) (fun j => D.artin_galois_prop_lem_2316 δ (hp j))
    (fun j hj Q hQ z x => dense _ δ Q j hQ (fun i => by
      rcases eq_or_ne j 0 with rfl | j₀
      · have e (x) : Q.eval x = Q.eval 0 := by simpa using (mvpoly_poly_eq_lem_864 hQ 0 x).symm
        exact (e _).trans ((e _).symm.trans (z ⟨0, hm ▸ Nat.succ_pos _⟩))
      have le : j * (finrank K L * N ^ 2) ≤ artinGaloisDef_1532 e N d n := Nat.mul_le_mul hj (Nat.mul_le_mul_right _ d₁)
      exact (AbelianHeightsNs520.polynomial_rings_prop_of_mvpoly_poly_lem_26 theta hQ).polynomial_rings_eq_zero_lem_510 o.absDef_314 (even_two_mul k) (by positivity)
        (by positivity) (fun i hi => z ⟨i, hm ▸ Nat.lt_succ_of_lt (hi.trans_le (by gcongr))⟩) i) x)
    (η := h - d * ((c + (g + 1) * (3 * d * coreArithmeticDef_418 d) : ℕ) + (g + 1 : ℕ) * l))
    (μ := η * (m ^ 2 : ℕ) + d * h + ((4 ^ g * d + d * (d * coreArithmeticDef_418 d) : ℕ) + d * l)) (by positivity)
    (fun j => by
      have h₂ := hl ▸ frame.log_height_discr_le_of_galois_lem (K := K) (o.y j)
      have h₃ : (finrank ℚ K : ℝ) * (l + (finrank ℚ L * coreArithmeticDef_418 (finrank ℚ L) : ℕ)) ≤
          d * (l + (d * coreArithmeticDef_418 d : ℕ)) := by gcongr
      have h₄ := abelian_heights_le_lem_190.log_height_le_of_finrank_lem_8 N₀ even deg j
      push_cast at h₂ h₃ ⊢
      linarith)
    fun j π hπ => by
      refine le_trans ?_ (hl ▸ D.log_height_finrank_card_le_lem_6 o.absDef_314 frame N₀ even wittSubspaceDef_534 (o.abelian_heights_eq_zero_lem_126 ▸ o.core_arithmetic_prop_of_matrix_lem_110 0) (hp j) hπ)
      rw [Nat.cast_succ g]
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  rw [hl, Nat.cast_succ, Nat.cast_mul] at key
  rw [artinGaloisDef_784, ← hn, ← hm, artinGaloisDef_1374, Nat.cast_mul d, mul_assoc]
  have sum := Nat.cast_le (α := ℝ).2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun t => ∑ m ∈ Finset.range (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1)), C m t)
    (Finset.mem_range.2 (Nat.lt_succ_of_le d₂)))
  have := artin_galois_le_lem_590 (Nat.cast_nonneg _) d.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_eq_hyp_66 l₀ (key.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.2 d₂) _) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right sum (by positivity))))
  refine h₁.trans (mul_le_mul_of_nonneg_left (this.trans_eq ?_) d.cast_nonneg)
  push_cast
  ring

omit [NumberField K] [IsGalois K L] in
theorem ArtinGaloisNs2794.AbelianHeightsNs536.log_height_le_of_finrank_lem_4 {o : ArtinGaloisNs2794 g N L} {η : ℝ} (k : o.AbelianHeightsNs536 η) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ (c + (1 + c) * polynomialRingsDef_270 g N d (1 + c * 2 + 4 ^ g * d) ^ 2 : ℕ) * η := by
  obtain ⟨j, hj, high⟩ := o.log_height_exists_of_finrank_lem_2 g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  generalize polynomialRingsDef_270 g N d _ = m at hj
  have h_eq_hyp_66 := k.tensor_liouville_le_lem_6
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have := k.log_height_le_of_finrank_lem_8 N₀ hN hd ⟨j, hj⟩
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

end CoreArithmeticNs2522
