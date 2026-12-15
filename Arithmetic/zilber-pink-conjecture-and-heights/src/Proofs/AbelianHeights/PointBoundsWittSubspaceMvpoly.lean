import Proofs.WittSubspace.PointBoundsMvpolyPolyInf

noncomputable section
namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 IsMatrixDerivSumEqZeroPred height_2)
variable {F : Type} [Field F]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem polynomial_rings_le_lem_1326 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {g g' : ℕ}
    (h : 𝓛.PolynomialRingsNs10 g) (hg : g ≤ g') : 𝓛.PolynomialRingsNs10 g' :=
  ⟨h.1.trans hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 i) hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2 i) hg⟩

private theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem sum_le_lem_770 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ height_2 c₀ := by
  unfold height_2
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem mvpoly_poly_tot_deg_le_lem_182 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem abelian_heights_le_lem_12 {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem abelian_heights_eq_lem_1216 : IsWittSubspaceEqPred90 := by
  intro IsLogPrimeEqPred a G hG hNF h_step_hyp_47444 h_ne_zero_hyp_354 F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha h_step_hyp_17684 h_le_hyp_8720 hH h_eq_hyp_1620 hη hQ
  have hle := polynomial_rings_le_lem_54 hG
  have deriv_coeff_nat_deg_le_lem_6 : (card σ + r + 1) ^ (card σ + 1) ≤ a := abelian_heights_le_lem_12 hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans deriv_coeff_nat_deg_le_lem_6)
  have h_eq_hyp_7622 := sum_le_lem_770 c₀
  have e₀ : 1 ≤ finrankLogDef_14 F := (IsLogPrimeEqPred F).1 ▸ ((IsLogPrimeEqPred F).2 1).1
  have e₁ : finrankLogDef_14 F ≤ η := (IsLogPrimeEqPred F).1 ▸ (((IsLogPrimeEqPred F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have h_ne_zero_hyp_280 : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have val_fld_4290 : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A deriv_coeff_nat_deg_le_lem_6 (fun i => (hρ i).imp fun f hf => hf.1) h_step_hyp_17684 h_le_hyp_8720 with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨h_step_hyp_10992, c', A', hS', h_step_hyp_21344, hs', hh', h_le_hyp_10960⟩ :=
      h_ne_zero_hyp_354 F σ r (G g) 𝓛 c₀ x V A _ hcard (polynomial_rings_le_lem_1326 h_step_hyp_17684 (hle g)) h_le_hyp_8720 hR
    refine Or.inr ⟨h_step_hyp_10992, c', A', polynomial_rings_le_lem_1326 hS' val_fld_4290, h_step_hyp_21344, hs', h_le_hyp_10960, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have IsPolyCoeffNatDegLePred6 : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (mvpoly_poly_tot_deg_le_lem_182 _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := h_step_hyp_47444 F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK IsPolyCoeffNatDegLePred6 hy hl ha (polynomial_rings_le_lem_1326 h_step_hyp_17684 (hle g)) h_le_hyp_8720 hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum h_eq_hyp_1620
    obtain ⟨h_step_hyp_10992, c', A', hS', h_step_hyp_21344, hs', hh', h_le_hyp_10960⟩ :=
      h_ne_zero_hyp_354 F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (polynomial_rings_le_lem_1326 h_step_hyp_17684 ((hle g).trans (hle _))) h_le_hyp_8720 hR
    refine Or.inr ⟨h_step_hyp_10992, c', A', hS', h_step_hyp_21344, hs', h_le_hyp_10960, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end Arithmetic2.PointBounds
