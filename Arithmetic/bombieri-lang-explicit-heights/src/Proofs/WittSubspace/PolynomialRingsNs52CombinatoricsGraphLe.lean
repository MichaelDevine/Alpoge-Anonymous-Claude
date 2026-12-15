module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174

variable {G : ℕ → ℕ}

private theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => combinatorics_graph_le_lem_1332 hG b) hij b).trans (hG.1.iterate j hb)

private theorem abelian_heights_le_lem_4 (hG : CoreArithmeticNs3170 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (combinatorics_graph_le_lem_1586 hG hij hb)

private theorem witt_subspace_le_lem_748 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem artin_galois_le_lem_3310 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := abelian_heights_le_lem_4 hG hx (le_max_left i j) le_rfl
  have hy' := abelian_heights_le_lem_4 hG hy (le_max_right i j) le_rfl
  have := witt_subspace_le_lem_748 hG (max i j) b
  nlinarith

private theorem artin_galois_le_lem_1806 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := abelian_heights_le_lem_4 hG hx (le_max_left i j) le_rfl
  have hy' := abelian_heights_le_lem_4 hG hy (le_max_right i j) le_rfl
  have := witt_subspace_le_lem_748 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem matrix_linear_le_lem_1186 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := abelian_heights_le_lem_4 hG hx (le_max_left i j) le_rfl
  have hy' := abelian_heights_le_lem_4 hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem witt_subspace_le_lem_1262 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (abelian_heights_le_lem_4 hG hx (le_max_left i j) le_rfl)
    (abelian_heights_le_lem_4 hG hy (le_max_right i j) le_rfl)

private theorem witt_subspace_le_lem_470 (hG : CoreArithmeticNs3170 G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem witt_subspace_mem_lem_182 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) : Q ∈ IsSubmoduleAbsLePred p dep K ω y := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem witt_subspace_dvd_lem_38 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem witt_subspace_eq_lem_758 : IsPrimeEqPred104 := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs h_step_hyp_62824
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, h_le_hyp_3138, hU⟩ := univ γ Φ B s 𝓜 g h_step_hyp_62824
  have hsg : s ≤ G^[0] g := by have := h_step_hyp_62824.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := h_step_hyp_62824.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans h_le_hyp_3138
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans h_le_hyp_3138
  have hE := artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG
    (witt_subspace_le_lem_470 hG (k := 100) (by norm_num) g) hBg) (artin_galois_le_lem_1806 hG (artin_galois_le_lem_3310 hG hρ
      (witt_subspace_le_lem_470 hG (k := 1) (by norm_num) g)) (matrix_linear_le_lem_1186 hG hg₁ hsg)))
    (matrix_linear_le_lem_1186 hG (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG
      (witt_subspace_le_lem_470 hG (k := 2000) (by norm_num) g) hg₁)
      (matrix_linear_le_lem_1186 hG hsg (witt_subspace_le_lem_470 hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (abelian_heights_le_lem_4 hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize h_step_hyp_33144 : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG
    (witt_subspace_le_lem_470 hG (k := 27) (by norm_num) b) (abelian_heights_le_lem_4 hG hg₁ le_rfl hb))
    (matrix_linear_le_lem_1186 hG (abelian_heights_le_lem_4 hG hsg le_rfl hb) (witt_subspace_le_lem_470 hG (k := 2)
      (by norm_num) b)))
    (artin_galois_le_lem_1806 hG (witt_subspace_le_lem_470 hG (k := 4) (by norm_num) b)
      (abelian_heights_le_lem_4 hG h_step_hyp_33144.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have h_step_hyp_3686 := artin_galois_le_lem_3310 hG (hD le_rfl) (artin_galois_le_lem_1806 hG
      (witt_subspace_le_lem_470 hG (k := 4) (by norm_num) g) h_step_hyp_33144.ge)
    exact (abelian_heights_le_lem_4 hG h_step_hyp_3686 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have polynomial_rings_eq_lem_5442 := abelian_heights_le_lem_4 hG hsg le_rfl hl
  have h_step_hyp_9172 := abelian_heights_le_lem_4 hG h_step_hyp_33144.ge le_rfl hl
  have h1 := witt_subspace_le_lem_470 hG (k := 1) (by norm_num) (g + l)
  have h2 := witt_subspace_le_lem_470 hG (k := 2) (by norm_num) (g + l)
  have h_eq_hyp_8728 := artin_galois_le_lem_1806 hG (witt_subspace_le_lem_470 hG (k := 4) (by norm_num) (g + l)) h_step_hyp_9172
  have h_ne_zero_hyp_236 := matrix_linear_le_lem_1186 hG h2 hll
  have hW := artin_galois_le_lem_3310 hG (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG h_ne_zero_hyp_236 polynomial_rings_eq_lem_5442)
    (artin_galois_le_lem_3310 hG hll h_eq_hyp_8728)) h_eq_hyp_8728
  have hK := witt_subspace_le_lem_1262 hG (artin_galois_le_lem_1806 hG polynomial_rings_eq_lem_5442 (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG hll h_eq_hyp_8728)
    h1)) (witt_subspace_le_lem_1262 hG (artin_galois_le_lem_3310 hG (hD hl) (artin_galois_le_lem_1806 hG
      (witt_subspace_le_lem_470 hG (k := 4) (by norm_num) (g + l)) hW)) (artin_galois_le_lem_1806 hG h2 h_ne_zero_hyp_236))
  have h_eq_hyp_7320 := artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG h_ne_zero_hyp_236 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (abelian_heights_le_lem_4 hG h_eq_hyp_7320 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_eq_hyp_6110 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_step_hyp_55374, h_step_hyp_27138, M, hM⟩ := hU I hI (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) c hc
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_19510, hQ⟩ :=
    loc p (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_ne_zero_hyp_604, witt_subspace_mem_lem_182 h_step_hyp_19510 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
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
