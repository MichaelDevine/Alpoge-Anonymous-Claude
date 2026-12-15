import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94Part2
import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184Part2

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville NumberField Module AbcStatement Height Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

private theorem witt_subspace_le_lem_1284 {a : ℕ} {G : ℕ → ℕ} (h : WittSubspaceNs1180 a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold coreArithmeticDef_1626
  have h_norm_lt_hyp_22 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h_norm_lt_hyp_22

private theorem witt_subspace_le_lem_284 {a : ℕ} {G : ℕ → ℕ} (h : WittSubspaceNs1180 a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem combinatorics_graph_le_lem_1586 {a : ℕ} {G : ℕ → ℕ} (h : WittSubspaceNs1180 a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (witt_subspace_le_lem_284 h _))

private theorem witt_subspace_le_lem_80 {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (matrix_linear_le_lem_796 : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, matrix_linear_le_lem_796]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem witt_subspace_le_lem_108 {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (matrix_eq_zero_lem_168 : Y * z ≤ J) : z ≤ ρ * J := by
  have h_lt_hyp_894 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY h_lt_hyp_894) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 h_lt_hyp_894

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abelian_heights_le_lem_870 {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement.ht (x - y) ≤ Real.log 2 + AbcStatement.ht x + AbcStatement.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem witt_subspace_prop_lem_1018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ArtinGaloisNs80 γ s Φ B} {g g₁ : ℕ} (h : PolynomialRingsNs1628 g 𝓜) (hg : g ≤ g₁) : PolynomialRingsNs1628 g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, PolynomialRingsNs1488 g q → PolynomialRingsNs1488 g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem witt_subspace_prop_lem_346 {γ ι ζ φ : Type} {𝒜 : Arithmetic2.V.CombinatoricsGraphNs30 γ ι ζ φ} {g g₁ : ℕ}
    (h : PolynomialRingsNs1084 g 𝒜) (hg : g ≤ g₁) : PolynomialRingsNs1084 g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, PolynomialRingsNs1488 g q → PolynomialRingsNs1488 g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem witt_subspace_prop_lem_616 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.PolynomialRingsNs10 g) (hg : g ≤ g₁) : 𝒞.PolynomialRingsNs10 g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem witt_subspace_eq_lem_1936 : Arithmetic2.RelativeForm.IsWittSubspaceEqPred558 := by
  intro IsLogPrimeEqPred sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ matrix_eq_zero_lem_168 h_step_hyp_17692 hI matrix_linear_exists_lem_288 core_arithmetic_eq_lem_15176 hu hinf hfin horder
  have h_le_hyp_5482 := step.1
  set d := finrank ℚ F with h_abs_hyp_130
  obtain ⟨D, h_le_hyp_8456, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with h_step_hyp_47810
  obtain ⟨h_step_hyp_41814, -⟩ := hvalid.2.2
  have h_step_hyp_40406 := hsize.1
  set N := G g with hN
  have h_le_hyp_7400 : g ≤ N := (by omega : g ≤ a + g + 2).trans (witt_subspace_le_lem_284 h_le_hyp_5482 g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (witt_subspace_le_lem_284 h_le_hyp_5482 g)
  have h_le_hyp_9180 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_5800 : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [h_step_hyp_47810]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := witt_subspace_le_lem_1284 h_le_hyp_5482 N
    omega
  set M := G (G N) with hM
  have h_log_le_hyp_542 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (witt_subspace_le_lem_284 h_le_hyp_5482 _)
  set E := G (g + b) with hE
  have h_step_hyp_51080 : E ≤ M := h_le_hyp_5482.1 (by omega)
  have h_le_hyp_1368 : g < E := (by omega : g < a + (g + b) + 2).trans_le (witt_subspace_le_lem_284 h_le_hyp_5482 _)
  set g' := G M with hg'
  have h_le_hyp_8288 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (witt_subspace_le_lem_284 h_le_hyp_5482 _)
  have h_eq_hyp_192 := witt_subspace_le_lem_1284 h_le_hyp_5482 M
  have h_le_hyp_6800 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_hyp_12020 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have log_height_finrank_log_le_lem_8 : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have h_le_hyp_706 : G g' ≤ G' g := by
    have h_lt_hyp_1430 := combinatorics_graph_le_lem_1586 h_le_hyp_5482 (by norm_num : 5 ≤ 9) g
    exact h_lt_hyp_1430.trans (step.2 g)
  have h_le_hyp_8450 : E ≤ G' g := by
    have h_eq_hyp_7130 : G^[3] g ≤ G^[9] g := combinatorics_graph_le_lem_1586 h_le_hyp_5482 (by norm_num) g
    exact h_step_hyp_51080.trans (h_eq_hyp_7130.trans (step.2 g))
  obtain ⟨𝒜, hcov, h_step_hyp_35400, h_step_hyp_11722, h_mem_hyp_2430⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (witt_subspace_prop_lem_1018 hvalid.2.2 (by omega)) (witt_subspace_prop_lem_616 hsize (by omega)) (by omega)
  have hcov' : PolynomialRingsNs1084 g' 𝒜 := witt_subspace_prop_lem_346 hcov ((h_le_hyp_5482.1 hg₁).trans (by omega))
  have h_step_hyp_10676 : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', MatrixLinearNs402 I c' → IsWittPrimePropPred2 𝒜 p n E E c' :=
    fun p _ hp c' hc' => h_step_hyp_11722 p n E c' (hD b p hp c' hc' (hgen p (h_le_hyp_1368.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with h_step_hyp_20810
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [h_step_hyp_20810]; exact_mod_cast this
  have h_step_hyp_9322 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, h_eq_hyp_8450⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (h_step_hyp_35400 I hvalid.1) h_step_hyp_10676 log_height_finrank_log_le_lem_8 hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ h_step_hyp_9322.ne').symm)
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := hvalid.1 F c t ϑ v hI matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have val_fld_2606 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2).1
  have abs_sum_le_lem_246 : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_hyp_11244 : ∀ f, 𝒞.wittSubspaceDef_534 v u f ≠ 0 := fun f => mul_ne_zero (abs_sum_le_lem_246 _) (Units.ne_zero _)
  obtain ⟨hD0, h_prod_ne_zero_hyp_6, hz, hβ⟩ := h_mem_hyp_2430 F c t ϑ v u matrix_linear_exists_lem_288
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, h_step_hyp_22378⟩ := IsLogPrimeEqPred F
  have val_fld_5668 : 1 ≤ mvpolyPolyIdealDef_30 (G' g) F := (h_step_hyp_22378 (G' g)).1
  have h_step_hyp_57192 : mvpolyPolyIdealDef_30 (G g') F ≤ mvpolyPolyIdealDef_30 (G' g) F := (h_step_hyp_22378 (G g')).2.2 _ h_le_hyp_706
  have h_le_hyp_5894 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have h_le_hyp_11368 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ h_le_hyp_5894
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le h_le_hyp_11368 val_fld_5668
    linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_step_hyp_61424 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ h_le_hyp_5894 h_le_hyp_706
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by rw [h_abs_hyp_130]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_hyp_36114 : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [h_step_hyp_20810]; linarith) h_lt_hyp_1466
  have h_le_hyp_4666 : 1 * (d : ℝ) * J ≤
      infPlaceFinPlaceDef_2 (fun f => mvpolyPolyDef_1352 c x ϑ (𝒜.β f) / abelianHeightsDef_36 c x 𝒜.D) a' b' := by
    have h_eq_hyp_9734 : (fun f => mvpolyPolyDef_1352 c x ϑ (𝒜.β f) / abelianHeightsDef_36 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.wittSubspaceDef_534 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [h_eq_hyp_9734, CoreArithmeticNs174.witt_subspace_eq_of_inf_place_fin_place_lem_10 (fun f : ψ × Φ => 𝒞.wittSubspaceDef_534 v u f.1) (fun f => v f.2)
      (fun f => h_step_hyp_11244 _) (fun f => abs_sum_le_lem_246 _) b D a' b']
    have hS : infPlaceFinPlaceDef_2 (fun f : ψ × Φ => 𝒞.wittSubspaceDef_534 v u f.1) a' b' = infPlaceFinPlaceDef_2 (𝒞.wittSubspaceDef_534 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ infPlaceFinPlaceDef_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := CoreArithmeticNs174.fin_place_log_height_le_of_inf_place_lem_4 sizes v abs_sum_le_lem_246 y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := core_arithmetic_eq_lem_15176 f
        rw [AbcStatement.ht, ← h_abs_hyp_130, div_le_iff₀ core_arithmetic_exists_lem_828] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have h_step_hyp_29220 : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [h_step_hyp_47810]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * infPlaceFinPlaceDef_2 (𝒞.wittSubspaceDef_534 v u) f₀ f₁ := by
      rw [h_step_hyp_29220]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * infPlaceFinPlaceDef_2 (𝒞.wittSubspaceDef_534 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * infPlaceFinPlaceDef_2 (𝒞.wittSubspaceDef_534 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * infPlaceFinPlaceDef_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : mvpolyPolyIdealDef_30 (G g') F ≤ ρ * J :=
    witt_subspace_le_lem_108 h_step_hyp_61424 hXY hρ (by linarith [(h_step_hyp_22378 (G g')).1])
      ((mul_le_mul_of_nonneg_left h_step_hyp_57192 (by positivity)).trans matrix_eq_zero_lem_168)
  have h_norm_le_hyp_98 : ∀ j, AbcStatement.ht (c j) ≤ ρ * J :=
    fun j => witt_subspace_le_lem_108 h_step_hyp_61424 hXY hρ (log_height_le_lem_88 _) (h_step_hyp_17692 j)
  have hxC : ∀ l, AbcStatement.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcStatement.ht (t i) ≤ C * J
      rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i]
      exact (core_arithmetic_eq_lem_15176 _).trans h_step_hyp_36114
    · exact (hu j).trans h_step_hyp_36114
  have h_le_hyp_8422 : AbcStatement.ht ϑ ≤ C * J := by
    rw [← val_fld_2606]
    have h1 := abelian_heights_le_lem_870 (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := core_arithmetic_eq_lem_15176 a₁
    have h4 := core_arithmetic_eq_lem_15176 a₂
    rw [h_step_hyp_20810]
    linarith
  have h_ne_zero_hyp_1696 : ∀ f, mvpolyPolyDef_1352 c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_step_hyp_11244 f.1)) (pow_ne_zero _ (abs_sum_le_lem_246 f.2)) h1.symm
  have h_prod_hyp_16 : ∀ (w : FinitePlace F) i, w (mvpolyPolyDef_1352 c x ϑ (𝒜.z (b' w) i) / abelianHeightsDef_36 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact witt_subspace_le_lem_80 (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have h_step_hyp_57044 :
      ∀ (w : InfinitePlace F) i, w (mvpolyPolyDef_1352 c x ϑ (𝒜.z (a' w) i) / abelianHeightsDef_36 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact witt_subspace_le_lem_80 (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, h_ne_zero_hyp_280, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ :=
    h_eq_hyp_8450 F J c x ϑ a' b' hdisc hI h_norm_le_hyp_98 hxC h_le_hyp_8422 hD0 h_prod_ne_zero_hyp_6 h_ne_zero_hyp_1696 h_prod_hyp_16 h_step_hyp_57044 h_le_hyp_4666
  exact ⟨H, h_ne_zero_hyp_280, IsPolyCoeffNatDegLePred6.trans h_le_hyp_8450, fun α => (h_step_hyp_40776 α).trans_eq (inv_mul_eq_div _ _), matrix_linear_eq_of_mvpoly_poly_lem_12⟩

end Arithmetic2.RelativeForm
