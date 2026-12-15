import Proofs.CoreArithmetic.CoreArithmeticNs2522SchemesCurves950
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart23
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois1416

namespace CoreArithmeticNs2522

open Matrix NumberField Module ArtinGaloisNs2628 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

def IsMatrixComputableExistsPred4 (b n h : ℕ) : Prop := IsDiscrFinrankLePred b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  MatrixLinearNs2824 Λ Ω ∧ AbelianHeightsNs294 h Ω ∧ MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j ∧ CoreArithmeticNs2872 j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem computable_le_lem_2 : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, IsWittSubspaceNeZeroPred26 M C → (∀ g, polynomialRingsDef_776 g ∣ M g) →
    ∀ b m D n, IsFinrankNeZeroPred (coreArithmeticDef_1242 b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → IsMatrixComputableExistsPred4 b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := wittPrimeDef
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      towerConst D * (IsDiscrFinrankMatrixExistsPred8 b n * (IsDiscrFinrankMatrixExistsPred8 b n).factorial + IsDiscrFinrankMatrixExistsPred8 b n + 1) := by
    have matrix_linear_le_lem_368 := computable_eq_lem_782
    have cp : Computable coreArithmeticDef_1242 := by
      unfold coreArithmeticDef_1242
      fun_prop
    obtain ⟨P, mvpoly_poly_eq_lem_1628, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, IsDiscrFinrankMatrixExistsPred8 b n = P (n, b) := by
      unfold IsDiscrFinrankMatrixExistsPred8
      generalize towerConst = τ, coreArithmeticDef_1242 = d at matrix_linear_le_lem_368 cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize towerConst = τ at matrix_linear_le_lem_368 ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * SchemesCurvesGaloisNs4.dim A ≤ 32 * b := by omega
  have g₄ : 8 * SchemesCurvesGaloisNs4.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := abelian_heights_exists_of_discr_finrank_lem_2 b n K A σ U t u hb hA hK good x
  obtain ⟨j, convex_measure_exists_lem_240, pr⟩ := matrix_linear_exists_of_matrix_lem_58 factor.1
  refine ⟨Ω, j, factor, ?_, convex_measure_exists_lem_240, ?_⟩
  · obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A)
    obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := own _ (coreArithmeticDef_1242 b + m) M₀ h_dvd_hyp_98
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg matrix_linear_eq_lem_10600
    have le : n ≤ IsDiscrFinrankMatrixExistsPred8 b n := le_add_right le_add_self
    exact (z.witt_subspace_prop_of_log_height_finrank_lem M₀ h_dvd_hyp_98 (le_add_left deg) (θ.log_height_le_of_discr_finrank_lem z (hc _ g₁ _ deg)
      (matrix_linear_eq_lem_10600.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * SchemesCurvesGaloisNs4.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (discr_finrank_matrix_iff_lem (b := coreArithmeticDef_1242 b + m) M₀ h_dvd_hyp_98 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (convex_measure_exists_lem_240.power_2.core_arithmetic_prop_of_finrank_lem
    (H := 3 ^ (n * (1 + Y) + D)) M₀ h_dvd_hyp_98 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ => ?_)).mono le_self_add
  · rw [IsFinrankExistsPred2, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [polynomial_rings_ne_zero_of_matrix_abs_lem, ← matrix_linear_eq_of_matrix_lem_554, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg matrix_linear_eq_lem_10600
  rw [← y] at matrix_linear_eq_lem_10600
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    log_height_finrank_ne_zero_lem_10 (θ.log_height_le_of_discr_finrank_lem z (hc _ g₄ _ deg) matrix_linear_eq_lem_10600)⟩

theorem matrix_linear_eq_lem_11928 : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ CoreArithmeticNs1858 β ∧ ∀ M C, IsWittSubspaceNeZeroPred26 M C →
    (∀ g, polynomialRingsDef_776 g ∣ M g) → ∀ b n, b ≤ n → artinGaloisDef_1416 M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := computable_le_lem_2
  obtain ⟨G, hG, le⟩ := computable_le_lem (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNatNs8.map (LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNatNs8.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (IsMatrixComputableExistsPred4 · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (IsMatrixComputableExistsPred4 · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (sum_le_lem_488 (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem core_arithmetic_eq_lem_5066 : IsDiscrFinrankComputableExistsPred8 := by
  intro _ field
  obtain ⟨β, hβ, s, abs_le_lem_2164⟩ := matrix_linear_eq_lem_11928
  obtain ⟨H, hH, complete⟩ := s.core_arithmetic_prop_of_discr_finrank_lem hβ
  obtain ⟨R, hR, search⟩ := core_arithmetic_eq_lem_4278 field
  have n : Computable fun x : (ℕ × ℕ) × SchemesCurvesGaloisNs4.AlgebraicNumbers × ℕ => x.2.2 := LinearRecurrenceNatNs8.snd .snd
  have := hH.comp (n.pair (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.add n (LinearRecurrenceNatNs8.computable_eq_lem_10 .fst)) (LinearRecurrenceNatNs8.snd .fst)))
  refine ⟨_, ArtinGaloisNs50.computable_eq_lem_644 (LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.computable_eq_lem_10 .fst) (.const 1)))
    (hR.comp ((LinearRecurrenceNatNs8.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C matrix_linear_dvd_of_ideal_prime_lem p deg matrix_linear_eq_lem_10600 A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, polynomialRingsDef_824⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, h_step_hyp_35862⟩ := matrix_linear_eq_lem_11752 core_arithmetic_eq_lem_18782 g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩
  · have l := abs_le_lem_2164 _ _ (core_arithmetic_eq_lem_20786 matrix_linear_dvd_of_ideal_prime_lem) (core_arithmetic_dvd_lem_66 e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, h_step_hyp_35862⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) matrix_linear_eq_lem_10600 ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, polynomialRingsDef_824⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩

end CoreArithmeticNs2522
