import Mathlib
import Proofs.ArtinGalois.CNatDegAbs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

namespace AbelianHeightsNs78

theorem artin_galois_prop_lem_248 (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsArtinGaloisExistsPred210 x i k) :
    ∃ N : ℕ, MatrixLinearNs100 N x i k := by
  unfold IsArtinGaloisExistsPred210 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (matrix_eq_zero_lem_168 _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem artin_galois_subset_of_mvpoly_poly_lem_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    mvpolyPolyDef_448 p i k i' k' X ⊆ mvpolyPolyDef_448 p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_94 (hG : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvpolyPolyDef_1024 p, (fun a => σ (x a)) ∈ mvpolyPolyDef_1024 p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ mvpolyPolyDef_448 p i k i' k' X) :
    (fun a => σ (x a)) ∈ mvpolyPolyDef_448 p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_228 (val_fld_5610 : SchemesCurvesNs34) (hG : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvpolyPolyDef_1024 p, (fun a => σ (x a)) ∈ mvpolyPolyDef_1024 p) {X : ℝ}
    (hfin : (mvpolyPolyDef_448 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ mvpolyPolyDef_448 p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra matrix_linear_mem_lem_1702
  choose σ h_step_hyp_40506 using fun m : ℤ => val_fld_5610 L (x a) matrix_linear_mem_lem_1702 m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => artin_galois_mem_of_mvpoly_poly_lem_94 hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [h_step_hyp_40506] at h1
  exact_mod_cast add_left_cancel h1

theorem card_le_of_matrix_lem_2 (h_ne_zero_hyp_1506 : MatrixLinearNs1222) (hG : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvpolyPolyDef_1024 p, (fun a => σ (x a)) ∈ mvpolyPolyDef_1024 p) {X : ℝ}
    (hfin : (mvpolyPolyDef_448 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ mvpolyPolyDef_448 p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (mvpolyPolyDef_448 p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → mvpolyPolyDef_448 p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, h_step_hyp_37268⟩ := h_ne_zero_hyp_1506.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← h_step_hyp_37268]
        rfl
      rw [he]
      exact artin_galois_mem_of_mvpoly_poly_lem_94 hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem convex_measure_le_lem_1108 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (F : IntermediateField K0 ℂ) [FiniteDimensional K0 F] (y : ℂ) (hy : y ∈ F) :
    IsAlgebraic E y ∧ (minpoly E y).natDegree ≤ Module.finrank E K0 * Module.finrank K0 F := by
  haveI : IsScalarTower E F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional E F := Module.Finite.trans K0 F
  have h1 : (minpoly E (⟨y, hy⟩ : F)).natDegree ≤ Module.finrank E F := minpoly.natDegree_le _
  have h2 : minpoly E (⟨y, hy⟩ : F) = minpoly E y :=
    (minpoly.algebraMap_eq (algebraMap F ℂ).injective _).symm
  rw [Module.finrank_mul_finrank E K0 F]
  refine ⟨?_, h2 ▸ h1⟩
  have hi : IsIntegral E (⟨y, hy⟩ : F) := IsIntegral.of_finite E _
  exact (hi.map (IsScalarTower.toAlgHom E F ℂ)).isAlgebraic

theorem combinatorics_graph_le_lem_2180 {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (MatrixLinearNs972 t) x → IsAlgebraic (MatrixLinearNs972 t) y →
      (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m → (minpoly (MatrixLinearNs972 t) y).natDegree ≤ m →
        ¬ IsCM x → IsPolynomialRingsExistsPred266 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (MatrixLinearNs972 t) x → (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m → IsCM x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ IsPolynomialRingsExistsPred266 N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (IsPolyCoeffNatDegLePred6 : ∀ a, IsAlgebraic (MatrixLinearNs972 t) (x a) ∧ (minpoly (MatrixLinearNs972 t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : IsArtinGaloisExistsPred210 x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ MatrixLinearNs100 N x i k := by
  unfold IsArtinGaloisExistsPred210 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, h_abs_le_hyp_192, hm⟩ := h2 _ (IsPolyCoeffNatDegLePred6 i).1 (IsPolyCoeffNatDegLePred6 i).2 h
    exact ⟨N, h_abs_le_hyp_192, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (IsPolyCoeffNatDegLePred6 i).1 (IsPolyCoeffNatDegLePred6 k).1 (IsPolyCoeffNatDegLePred6 i).2 (IsPolyCoeffNatDegLePred6 k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem abelian_heights_le_of_abs_lem {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have h_le_hyp_5262 : 0 < κ := by linarith
  have e1 : (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ)) =
      c ^ (1 / (4 * κ)) * (c0 ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * κ * (1 / (4 * κ)) = (1 / 2 : ℝ) by field_simp; ring,
      Real.mul_rpow (by linarith) (by linarith)]
  rw [e1] at h
  have hs : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h' : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [hs]
    calc d ≤ _ := h
      _ = _ := by ring
  have h3 : d ^ (1 / 2 : ℝ) ≤ C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ) := by nlinarith
  rw [← hs]
  exact pow_le_pow_left₀ hs0.le h3 2

end AbelianHeightsNs78

open AbelianHeightsNs78 in
theorem artin_galois_prop_lem_1918 (val_fld_5610 : SchemesCurvesNs34) (h_ne_zero_hyp_1506 : MatrixLinearNs1222) (hG : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) (h_step_hyp_24008 : MvpolyPolyIdealStruct166)
    (hL : IsNatDegExistsPred24) (hT : MvpolyPolyIdealStruct18) : IsPolynomialRingsLePred174 := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' coeff_ne_zero_of_val_lem h_le_hyp_12420
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, h_step_hyp_36432⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := h_step_hyp_36432 A hA hU
  have h_le_hyp_5262 : 0 < κ := by linarith
  obtain ⟨C0, val_fld_5594⟩ := h_step_hyp_24008 K n p hp hdim i k i' k' coeff_ne_zero_of_val_lem h_le_hyp_12420 (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (MatrixLinearNs972 t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (val_fld_5594 (max 1 (c * ((Module.finrank (MatrixLinearNs972 t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (MatrixLinearNs972 t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := artin_galois_prop_lem_248 matrix_eq_zero_lem_168 h1
  obtain ⟨N', r2⟩ := artin_galois_prop_lem_248 matrix_eq_zero_lem_168 h2
  have hx0 : x ∈ mvpolyPolyDef_448 p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    artin_galois_prop_of_mvpoly_poly_lem_228 val_fld_5610 hG hσ (val_fld_5594 _ (le_max_left _ _)).1 hx0
  haveI h_diff_hyp_104 : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have IsPolyCoeffNatDegLePred6 := fun a => convex_measure_le_lem_1108 K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨val_fld_5668, hL2⟩ := hLc r t ht (Module.finrank (MatrixLinearNs972 t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := combinatorics_graph_le_lem_2180 val_fld_5668 hL2 IsPolyCoeffNatDegLePred6 h1
  obtain ⟨M', hM', s2⟩ := combinatorics_graph_le_lem_2180 val_fld_5668 hL2 IsPolyCoeffNatDegLePred6 h2
  set c0 := Module.finrank (MatrixLinearNs972 t) K0 with h_step_hyp_19716
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with h_step_hyp_16406
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have h_le_hyp_2196 : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ mvpolyPolyDef_448 p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := card_le_of_matrix_lem_2 h_ne_zero_hyp_1506 hG hσ (val_fld_5594 _ h_le_hyp_2196).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (val_fld_5594 _ h_le_hyp_2196).2
    rwa [Nat.cast_mul] at h3
  have h_le_hyp_12744 := abelian_heights_le_of_abs_lem hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine artin_galois_subset_of_mvpoly_poly_lem_2 p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem artin_galois_eq_lem_3498 : IsArtinGaloisEqPred1746 := fun val_fld_5610 h_ne_zero_hyp_1506 hG matrix_eq_zero_lem_168 h_step_hyp_24008 hL hT =>
  artin_galois_prop_lem_1918 val_fld_5610 h_ne_zero_hyp_1506 hG matrix_eq_zero_lem_168 h_step_hyp_24008 hL hT

end PolynomialRingsNs360.C
