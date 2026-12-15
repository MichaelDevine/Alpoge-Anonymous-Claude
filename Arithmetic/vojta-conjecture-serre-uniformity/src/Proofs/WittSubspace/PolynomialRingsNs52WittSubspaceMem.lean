module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Fintype (card)

private theorem witt_subspace_mem_lem_182 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) : Q ∈ IsSubmoduleAbsLePred p dep K ω y := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem witt_subspace_dvd_lem_38 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

private theorem tensor_liouville_le_lem_172 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans (hG.core_arithmetic_le_lem_134 b)

private theorem core_arithmetic_le_lem_6780 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b g ρ s m : ℕ} (hg : g ≤ G^[3] b) (hρ : ρ ≤ G^[3] b)
    (hs : s ≤ G^[3] b) (hm : m ≤ G^[3] b) :
    100 * m * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s ≤ G^[7] b := by
  have x₁ : 100 * m ≤ G^[4] b := hG.tensor_liouville_le_lem_8 (tensor_liouville_le_lem_172 hG (by norm_num)) hm
  have x₂ : (ρ + 1) * g ^ s ≤ G^[5] b :=
    hG.tensor_liouville_le_lem_8 (hG.log_le_lem_14 hρ (tensor_liouville_le_lem_172 hG (by norm_num))) (hG.artin_galois_le_of_nat_deg_lem hg hs)
  have x₃ : 2000 * g * s ^ 3 ≤ G^[5] b :=
    hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (tensor_liouville_le_lem_172 hG (by norm_num)) hg) (hG.artin_galois_le_of_nat_deg_lem hs (tensor_liouville_le_lem_172 hG (by norm_num)))
  exact hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.up x₁ (by norm_num)) x₂) (hG.artin_galois_le_of_nat_deg_lem x₃ (hG.up hs (by norm_num)))

private theorem core_arithmetic_le_lem_66 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b g s c : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) : 27 * g * s ^ 2 * (4 * c) ≤ G^[10] b :=
  hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)) (hG.up hg (by norm_num)))
    (hG.artin_galois_le_of_nat_deg_lem (hG.up hs (by norm_num)) (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num))))
    (hG.up (hG.tensor_liouville_le_lem_8 (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)) hc) (by norm_num))

private theorem discr_log_abs_le_lem_54 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b g s c l : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) (hl : l ≤ G^[3] b) :
    2 ^ l + 1 + (2 ^ l * s * (l + 4 * c) + 4 * c) + max (s * (l + 4 * c + 1))
      (max (27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c)) (2 * 2 ^ l)) ≤ G^[14] b := by
  have e : 2 ^ l ≤ G^[4] b := hG.core_arithmetic_le_lem_770 hl
  have h_computable_hyp_50 : 4 * c ≤ G^[8] b := hG.tensor_liouville_le_lem_8 (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)) hc
  have n : 2 ^ l + 1 ≤ G^[5] b := hG.log_le_lem_14 e (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num))
  have lc : l + 4 * c ≤ G^[9] b := hG.log_le_lem_14 (hG.up hl (by norm_num)) h_computable_hyp_50
  have w : 2 ^ l * s * (l + 4 * c) + 4 * c ≤ G^[11] b :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (hG.up (hG.tensor_liouville_le_lem_8 e (hG.up hs (by norm_num))) (by norm_num)) lc) (hG.up h_computable_hyp_50 (by norm_num))
  have k₁ : s * (l + 4 * c + 1) ≤ G^[11] b :=
    hG.tensor_liouville_le_lem_8 (hG.up hs (by norm_num)) (hG.log_le_lem_14 lc (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)))
  have k₂ : 27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c) ≤ G^[13] b :=
    hG.log_le_lem_14 (hG.up (core_arithmetic_le_lem_66 hG hg hs hc) (by norm_num))
      (hG.tensor_liouville_le_lem_8 (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)) w)
  have k₃ : 2 * 2 ^ l ≤ G^[5] b := hG.tensor_liouville_le_lem_8 (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)) e
  exact hG.log_le_lem_14 (hG.up (hG.log_le_lem_14 (hG.up n (by norm_num)) w) (by norm_num))
    (max_le (hG.up k₁ (by norm_num)) (max_le k₂ (hG.up k₃ (by norm_num))))

theorem witt_subspace_eq_lem_758 : IsPrimeEqPred104 := by
  intro hom loc G G' hL univ γ Φ B _ _ _ s 𝓜 g₀ hs hB
  classical
  have hG := hL.1
  obtain ⟨g, ρ, h_le_hyp_3138, hU⟩ := univ γ Φ B s 𝓜 g₀ hB
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s := ⟨_, rfl⟩
  have norm_le_lem_26 : 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' := by
    rw [hc']; exact Nat.lt_two_pow_self
  have hsB : s + card B ≤ g₀ := by have := hB.1; omega
  have atoms : ∀ b, g₀ ≤ b → g ≤ G^[3] b ∧ s ≤ G^[3] b ∧ c' ≤ G^[7] b := by
    intro b hb
    have h_eq_hyp_696 : G^[1] g₀ ≤ G^[3] b := hG.core_arithmetic_le_lem_2330 (by norm_num) hb
    have hg : g ≤ G^[3] b := (le_trans (Nat.le_add_right _ _) h_le_hyp_3138).trans h_eq_hyp_696
    have hs' : s ≤ G^[3] b := (by omega : s ≤ b).trans (hG.core_arithmetic_le_lem_262 3 b)
    refine ⟨hg, hs', ?_⟩
    rw [hc']
    exact core_arithmetic_le_lem_6780 hG hg ((le_trans (Nat.le_add_left _ _) h_le_hyp_3138).trans h_eq_hyp_696) hs'
      ((by omega : card B ≤ b).trans (hG.core_arithmetic_le_lem_262 3 b))
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', ?_, fun l => ?_⟩
  · obtain ⟨hg, hs', hc⟩ := atoms g₀ le_rfl
    exact hL.le (hG.log_le_lem_14 (core_arithmetic_le_lem_66 hG hg hs' hc)
      (hG.up (hG.tensor_liouville_le_lem_8 (hG.up (tensor_liouville_le_lem_172 hG (by norm_num)) (by norm_num)) hc) (by norm_num))) (by norm_num)
  obtain ⟨hg, hs', hc⟩ := atoms (g₀ + l) (Nat.le_add_right _ _)
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    hL.le (discr_log_abs_le_lem_54 hG hg hs' hc ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 3 _))) (by norm_num),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_eq_hyp_6110 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_step_hyp_55374, h_step_hyp_27138, M, hM⟩ := hU I hI (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) c hc
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_19510, hQ⟩ :=
    loc p (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 norm_le_lem_26
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_ne_zero_hyp_604, witt_subspace_mem_lem_182 h_step_hyp_19510 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_step_hyp_33862, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, witt_subspace_mem_lem_182 h_step_hyp_33862 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := witt_subspace_dvd_lem_38 hi (lt_of_le_of_lt (hA i) h_eq_hyp_6110)
    obtain ⟨R, h_step_hyp_33862, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, witt_subspace_mem_lem_182 h_step_hyp_33862 hR, hF⟩
  · obtain ⟨R, h_step_hyp_33862, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, witt_subspace_mem_lem_182 h_step_hyp_33862 hR, hF⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
