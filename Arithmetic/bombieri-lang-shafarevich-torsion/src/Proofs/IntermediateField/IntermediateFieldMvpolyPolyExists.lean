import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

namespace AuxNs975

theorem exists_of_complex_lem_3 (aux_sym_5952 : aux_sym_1422.J.complexDef_616) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : complexDef_255 x i k) :
    ∃ N : ℕ, AuxNs297 N x i k := by
  unfold complexDef_255 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (aux_sym_5952 _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem subset_of_mvpoly_ideal_lem_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    mvpolyIdealComplexDef_21 p i k i' k' X ⊆ mvpolyIdealComplexDef_21 p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem mem_of_mvpoly_ideal_lem_30 (hG : aux_sym_1422.G.auxDef_12186) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvpolyIdealComplexDef_50 p, (fun a => σ (x a)) ∈ mvpolyIdealComplexDef_50 p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ mvpolyIdealComplexDef_21 p i k i' k' X) :
    (fun a => σ (x a)) ∈ mvpolyIdealComplexDef_21 p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem of_mvpoly_ideal_lem_27 (aux_sym_9197 : AuxNs335) (hG : aux_sym_1422.G.auxDef_12186) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvpolyIdealComplexDef_50 p, (fun a => σ (x a)) ∈ mvpolyIdealComplexDef_50 p) {X : ℝ}
    (hfin : (mvpolyIdealComplexDef_21 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ mvpolyIdealComplexDef_21 p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra aux_sym_6778
  choose σ h_step_35766 using fun m : ℤ => aux_sym_9197 L (x a) aux_sym_6778 m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => mem_of_mvpoly_ideal_lem_30 hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [h_step_35766] at h1
  exact_mod_cast add_left_cancel h1

theorem aux_lem_451 (h_step_41509 : aux_sym_4746) (hG : aux_sym_1422.G.auxDef_12186) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvpolyIdealComplexDef_50 p, (fun a => σ (x a)) ∈ mvpolyIdealComplexDef_50 p) {X : ℝ}
    (hfin : (mvpolyIdealComplexDef_21 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ mvpolyIdealComplexDef_21 p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (mvpolyIdealComplexDef_21 p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → mvpolyIdealComplexDef_21 p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, h_step_32905⟩ := h_step_41509.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← h_step_32905]
        rfl
      rw [he]
      exact mem_of_mvpoly_ideal_lem_30 hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem aux_sym_2988 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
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

theorem aux_sym_7796 {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (aux_sym_3604 t) x → IsAlgebraic (aux_sym_3604 t) y →
      (minpoly (aux_sym_3604 t) x).natDegree ≤ m → (minpoly (aux_sym_3604 t) y).natDegree ≤ m →
        ¬ complexDef_637 x → complexDef_349 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (aux_sym_3604 t) x → (minpoly (aux_sym_3604 t) x).natDegree ≤ m → complexDef_637 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ complexDef_349 N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (aux_sym_8921 : ∀ a, IsAlgebraic (aux_sym_3604 t) (x a) ∧ (minpoly (aux_sym_3604 t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : complexDef_255 x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ AuxNs297 N x i k := by
  unfold complexDef_255 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, h_step_41110, hm⟩ := h2 _ (aux_sym_8921 i).1 (aux_sym_8921 i).2 h
    exact ⟨N, h_step_41110, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (aux_sym_8921 i).1 (aux_sym_8921 k).1 (aux_sym_8921 i).2 (aux_sym_8921 k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem aux_lem_358 {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have h_step_18868 : 0 < κ := by linarith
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

end AuxNs975

open AuxNs975 in
theorem aux_lem_20372 (aux_sym_9197 : AuxNs335) (h_step_41509 : aux_sym_4746) (hG : aux_sym_1422.G.auxDef_12186) (aux_sym_5952 : aux_sym_1422.J.complexDef_616) (h_step_21278 : auxDef_12337)
    (hL : polyComplexDef_21) (hT : intermediateFieldMvpolyIdealDef_2) : auxDef_11668 := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' aux_sym_8036 h_step_44574
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, h_step_32148⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := h_step_32148 A hA hU
  have h_step_18868 : 0 < κ := by linarith
  obtain ⟨C0, aux_sym_9176⟩ := h_step_21278 K n p hp hdim i k i' k' aux_sym_8036 h_step_44574 (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (aux_sym_3604 t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (aux_sym_9176 (max 1 (c * ((Module.finrank (aux_sym_3604 t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (aux_sym_3604 t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := exists_of_complex_lem_3 aux_sym_5952 h1
  obtain ⟨N', r2⟩ := exists_of_complex_lem_3 aux_sym_5952 h2
  have hx0 : x ∈ mvpolyIdealComplexDef_21 p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    of_mvpoly_ideal_lem_27 aux_sym_9197 hG hσ (aux_sym_9176 _ (le_max_left _ _)).1 hx0
  haveI h_step_55963 : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have aux_sym_8921 := fun a => aux_sym_2988 K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨aux_sym_9303, hL2⟩ := hLc r t ht (Module.finrank (aux_sym_3604 t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := aux_sym_7796 aux_sym_9303 hL2 aux_sym_8921 h1
  obtain ⟨M', hM', s2⟩ := aux_sym_7796 aux_sym_9303 hL2 aux_sym_8921 h2
  set c0 := Module.finrank (aux_sym_3604 t) K0 with h_step_17458
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with h_step_14440
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have h_step_8057 : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ mvpolyIdealComplexDef_21 p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := aux_lem_451 h_step_41509 hG hσ (aux_sym_9176 _ h_step_8057).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (aux_sym_9176 _ h_step_8057).2
    rwa [Nat.cast_mul] at h3
  have h_step_45764 := aux_lem_358 hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine subset_of_mvpoly_ideal_lem_2 p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem aux_lem_11391 : auxDef_11210 := fun aux_sym_9197 h_step_41509 hG aux_sym_5952 h_step_21278 hL hT =>
  aux_lem_20372 aux_sym_9197 h_step_41509 hG aux_sym_5952 h_step_21278 hL hT

end aux_sym_1422.C
