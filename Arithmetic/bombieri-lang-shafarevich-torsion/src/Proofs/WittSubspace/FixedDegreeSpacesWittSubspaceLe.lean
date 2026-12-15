import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22
import Proofs.WittSubspace.WittSubspaceNs606SubmoduleLe70

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544 IsWittPrimeMonoMemPred)
open Arithmetic2.FixedDegree.WittSubspaceNs606

namespace WittSubspaceSpacesNs

theorem witt_subspace_le_lem_1302 {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) : x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem witt_subspace_le_lem_900 {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + wittSubspaceDef_514 m D n + wittSubspaceDef_168 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold wittSubspaceDef_168 wittSubspaceDef_514
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem witt_subspace_le_lem_906 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem witt_subspace_le_lem_564 {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (wittSubspaceDef_168 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold wittSubspaceDef_168 wittSubspaceDef_514
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith


theorem witt_subspace_le_lem_704 (m D n : ℕ) : 2 * m + 2 ≤ wittSubspaceDef_514 m D n := by
  unfold wittSubspaceDef_514
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem witt_subspace_le_lem_22 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem witt_subspace_le_lem_600 {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem witt_subspace_le_lem_288 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤ (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 := Nat.pow_le_pow_left (by have := witt_subspace_le_lem_906 hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have h_eq_hyp_8478 : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem witt_subspace_le_lem_458 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (witt_subspace_le_lem_906 hw) 11
  rwa [← pow_mul] at h

def mvpolyPolyAbsDef (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def wittPrimeDef {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ (WittVector p S)) (Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then wittPrimeDef_2 p m Γ T (a / L) (s - a % L) P z Q else {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem submodule_lt_of_witt_prime_lem {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type} [Field K]
    [CommRing S] [Algebra K S] {P : WittSubspaceNs422 s r φ} {z : CoreArithmeticNs64 s r φ (WittVector p S)} {Q : MatrixLinearNs166 K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (h_lt_hyp_4 : s < j + L) (ha : θ' * L + (s - j) < a) :
    wittPrimeDef_2 p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, wittPrimeDef p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have log_height_le_lem_26 : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have absDef_164 : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold wittPrimeDef
  simp only [hc, ↓reduceIte, log_height_le_lem_26, absDef_164, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem witt_subspace_le_of_witt_mvpoly_lem (h_step_hyp_16080 : MatrixLinearNs2252) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : CoreArithmeticNs64 s r φ (WittVector p S)) (h : k ≤ k') :
    submoduleWittMvpolyDef_6 p m k ρ z ≤ submoduleWittMvpolyDef_6 p m k' ρ z := by
  unfold submoduleWittMvpolyDef_6
  exact h_step_hyp_16080 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (primePrimeDef (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem submodule_le_of_witt_mvpoly_lem (hL : IsWittPrimeMonoMemPred) (h_step_hyp_16080 : MatrixLinearNs2252) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : CoreArithmeticNs64 s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k) (hk : k' ≤ k) :
    Submodule.span K {b} * wittSubmoduleWittDef_2 p K (m + 1) y c ⊔ (𝔄 ⊔ submoduleWittMvpolyDef_6 p m k' ρ z) * wittSubmoduleWittDef_2 p K (m + 1) w c ≤
      Submodule.span K {b} * wittSubmoduleWittDef_2 p K (m + 1) y k ⊔ (𝔄 ⊔ submoduleWittMvpolyDef_6 p m k ρ z) * wittSubmoduleWittDef_2 p K (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (submodule_le_lem_70 hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (witt_subspace_le_of_witt_mvpoly_lem h_step_hyp_16080 ρ z hk) _) (submodule_le_lem_70 hL w (by exact_mod_cast hc)))

theorem submodule_le_of_witt_lem (hL : IsWittPrimeMonoMemPred) {n h_step_hyp_20200 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S) (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : h_step_hyp_20200 + c₄ ≤ k) :
    Submodule.span K {b} * wittSubmoduleWittDef_2 p K n y c₄ ⊔ 𝔄 * wittSubmoduleWittDef_2 p K n w h_step_hyp_20200 * wittSubmoduleWittDef_2 p K n w c₄ ≤
      Submodule.span K {b} * wittSubmoduleWittDef_2 p K n y k ⊔ (𝔄 ⊔ 𝓡) * wittSubmoduleWittDef_2 p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (submodule_le_lem_70 hL _ (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact submodule_le_lem_70 hL w (show (h_step_hyp_20200 : ℝ) + c₄ ≤ k by exact_mod_cast hc) (witt_subspace_mem_lem_228 hL w hy hy')

end Spaces

end WittSubspaceSpacesNs


theorem witt_subspace_eq_lem_3352 : WittSubspaceSpacesNs := by
  intro h_step_hyp_44430 hL h_le_hyp_4372 h_step_hyp_146 h_step_hyp_16080 _ h_step_hyp_55878 h_step_hyp_6282 G h_step_hyp_52572 m D
  obtain ⟨e, he, hE⟩ := h_step_hyp_52572 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN h_step_hyp_27566 hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := wittSubspaceDef_514 m D (s + r)
  set Θ := wittSubspaceDef_168 m D (s + r)
  set L := s + 1 - P.j₁
  have h_le_hyp_4022 : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, WittSubspaceSpacesNs.witt_subspace_le_lem_564 (by omega) (by omega), WittSubspaceSpacesNs.mvpolyPolyAbsDef s L Θ, ?_, ?_⟩
  · intro a j h
    unfold WittSubspaceSpacesNs.mvpolyPolyAbsDef at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a h_le_hyp_4022
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ h_step_hyp_36448 h_step_hyp_11736 h_step_hyp_7896 h_step_hyp_14164 h_step_hyp_30178 h_exists_hyp_344 h_step_hyp_51450 k hk
  have hC : P.WittMvpolyStruct p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, h_step_hyp_27566, hB, by omega, hp, hρ, h_step_hyp_36448, h_step_hyp_11736, h_step_hyp_7896, h_step_hyp_14164, h_step_hyp_30178, h_exists_hyp_344, h_step_hyp_51450⟩
  have h_step_hyp_10822 : ∀ l, ArtinGaloisNs544 p K (m + 1) w g (z.x l) ∧ ∀ IsCoreArithmeticLePred110, ArtinGaloisNs544 p K (m + 1) w g (z.ν l IsCoreArithmeticLePred110) := h_step_hyp_51450.1
  obtain ⟨-, IsPolyCoeffNatDegLePred6, -⟩ := h_step_hyp_36448
  set kw := m + Γ + Θ + (g + 1) ^ 3 with h_le_hyp_5788
  have h_le_hyp_12300 : kw ≤ (g + 2) ^ 6 := WittSubspaceSpacesNs.witt_subspace_le_lem_900 (by omega) (by omega) (by omega)
  have h_le_hyp_9098 : 2 * m + 2 ≤ Γ := WittSubspaceSpacesNs.witt_subspace_le_lem_704 m D (s + r)
  set gen := WittSubspaceSpacesNs.wittPrimeDef p m Γ T Θ L e P z Q with hgen
  set IsMatrixLinearEqPred602 := wittSubmoduleWittDef_2 p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have h_le_hyp_4390 : ∀ a val_fld_6330, val_fld_6330 ≤ Θ → val_fld_6330 * L + (s - P.j₁) < a →
      AbelianHeightsNs112 p m Γ (val_fld_6330 + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * IsMatrixLinearEqPred602) := fun a val_fld_6330 hθ hlt =>
    h_step_hyp_6282 p m D W T θ B e t g Γ val_fld_6330 kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (WittSubspaceSpacesNs.submodule_lt_of_witt_prime_lem hθ hjs (by omega) hlt)
  have matrix_linear_le_lem_796 : (1 : S) ∈ wittSubmoduleWittDef_2 p K (m + 1) w k :=
    submodule_le_lem_70 hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := h_le_hyp_4372 p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, absDef_436 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => IsPolyCoeffNatDegLePred6 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l IsCoreArithmeticLePred110, ArtinGaloisNs544 p K (m + 1) w (2 * g : ℕ) (P.matrixDef_68 z j l IsCoreArithmeticLePred110) := by
    intro j l IsCoreArithmeticLePred110
    have hf : ArtinGaloisNs544 p K (m + 1) w g (P.matrixDef_10 z j l IsCoreArithmeticLePred110) := by
      unfold WittSubspaceNs422.matrixDef_10
      split_ifs
      · exact (h_step_hyp_10822 l).2 _
      · exact witt_eq_lem_146 hL w g
      · exact witt_sum_mem_lem hL w g
    rw [two_mul]
    exact witt_subspace_prop_of_witt_lem_40 hL w (h_step_hyp_10822 l).1 hf
  have h_subset_hyp_184 : ∀ θ' j, wittPrimeDef_2 p m Γ T θ' j P z Q ⊆ (wittSubmoduleWittDef_2 p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, ArtinGaloisNs544 p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (h_step_hyp_10822 l).1
    refine submodule_le_lem_70 hL w ?_ (h_step_hyp_146 p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x (P.matrixDef_68 z j) w Q I hQ hx
      fun l IsCoreArithmeticLePred110 => hcols j l IsCoreArithmeticLePred110)
    exact_mod_cast WittSubspaceSpacesNs.witt_subspace_le_lem_1302 (WittSubspaceSpacesNs.witt_subspace_le_lem_22 (by omega) (by omega)) (by norm_num) hk
  have deriv_coeff_nat_deg_le_lem_6 : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ wittSubmoduleWittDef_2 p K (m + 1) w k := by
    have h0 := witt_subspace_eq_of_witt_abs_lem hL w ((h_step_hyp_10822 P.l₁).1 0 (by omega)) (e * p ^ m)
    refine submodule_le_lem_70 hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast WittSubspaceSpacesNs.witt_subspace_le_lem_1302 (WittSubspaceSpacesNs.witt_subspace_le_lem_600 (by omega)) (by norm_num) hk
  have val_fld_6672 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    WittSubspaceSpacesNs.witt_subspace_le_lem_1302 (WittSubspaceSpacesNs.witt_subspace_le_lem_288 h_le_hyp_12300) (by norm_num) hk
  refine h_step_hyp_44430 K S φ (wittSubmoduleWittDef_2 p K (m + 1) w k) (submoduleWittMvpolyDef_6 p m k ρ z) _ _ gen matrix_linear_le_lem_796 ?_ ?_
  · intro a ha y hy
    by_cases h_lt_hyp_154 : a < (Θ + 1) * L
    · have hy' : y ∈ wittPrimeDef_2 p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, WittSubspaceSpacesNs.wittPrimeDef, h_lt_hyp_154, ↓reduceIte] using hy
      refine ⟨h_subset_hyp_184 _ _ hy', fun f => ?_⟩
      have absDef_164 := Nat.mod_lt a h_le_hyp_4022
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h_lt_hyp_154))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have sumDef_588 : WittSubspaceSpacesNs.mvpolyPolyAbsDef s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [WittSubspaceSpacesNs.mvpolyPolyAbsDef, h_lt_hyp_154]
      have h_step_hyp_50422 : AbelianHeightsNs112 p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * IsMatrixLinearEqPred602) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact h_le_hyp_4390 a q (by omega) (by omega)
      have hst := h_step_hyp_55878 p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC h_le_hyp_9098
        (by rw [h_le_hyp_5788]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) h_step_hyp_50422
        (by simp only; omega)
        (fun j' hj' h_step_hyp_34154 => by
          simp only at hj'
          exact WittSubspaceSpacesNs.submodule_lt_of_witt_prime_lem hθ h_step_hyp_34154 (by omega) (by omega)) hy'
      have h_le_hyp_11310 : (2 * g + kw + 2) ^ 11 ≤ k :=
        WittSubspaceSpacesNs.witt_subspace_le_lem_1302 (WittSubspaceSpacesNs.witt_subspace_le_lem_458 h_le_hyp_12300) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (WittSubspaceSpacesNs.mvpolyPolyAbsDef s L Θ a) f).coeff 0 ^ p ^ m} *
          wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z (WittSubspaceSpacesNs.mvpolyPolyAbsDef s L Θ a) f) k ⊔ _
      rw [sumDef_588]
      exact WittSubspaceSpacesNs.submodule_le_of_witt_mvpoly_lem hL h_step_hyp_16080 ρ z w _ _ _ h_le_hyp_11310
        (WittSubspaceSpacesNs.witt_subspace_le_lem_1302 h_le_hyp_12300 (by norm_num) hk) hst
    · have h_step_hyp_35994 : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, WittSubspaceSpacesNs.wittPrimeDef,  h_lt_hyp_154, ↓reduceIte, Set.mem_singleton_iff] using hy
      subst hy'
      refine ⟨deriv_coeff_nat_deg_le_lem_6, fun f => ?_⟩
      have sumDef_588 : WittSubspaceSpacesNs.mvpolyPolyAbsDef s      L Θ a = none := by simp [WittSubspaceSpacesNs.mvpolyPolyAbsDef, h_lt_hyp_154]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * IsMatrixLinearEqPred602) hC (by omega) le_rfl
        (h_le_hyp_4390 a Θ le_rfl (by rw [h_step_hyp_35994, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (WittSubspaceSpacesNs.mvpolyPolyAbsDef s L Θ a) f).coeff 0 ^ p ^ m} *
          wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z  (WittSubspaceSpacesNs.mvpolyPolyAbsDef s L Θ a) f) k ⊔ _
      rw [sumDef_588]
      exact WittSubspaceSpacesNs.submodule_le_of_witt_lem hL w _          _ _ _ val_fld_6672 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * IsMatrixLinearEqPred602) hC (by omega) le_rfl
      (h_le_hyp_4390 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_)) (submodule_le_lem_70 hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, WittSubspaceSpacesNs.wittPrimeDef, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast WittSubspaceSpacesNs.witt_subspace_le_lem_1302 le_rfl (by norm_num) hk

end Arithmetic2.FixedDegree
