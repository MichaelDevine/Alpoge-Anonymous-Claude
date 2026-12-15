import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace MatrixLinearNs174

open IsLocalRing Module

lemma matrix_linear_eq_zero_lem_902 {O : Type} (F : Type) {E : Type} [CommRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E] [IsScalarTower O F E]
    {a : O} (ha : a ≠ 0) {e : E} (h : a • e = 0) : e = 0 := by
  rw [← algebraMap_smul F a e] at h
  exact (smul_eq_zero.mp h).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr ha)

section

variable {O F E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E]
  [IsScalarTower O F E]

lemma ideal_submodule_iff_of_irred_lem {π : O} (hπ : Irreducible π) {n : ℕ} {x y : O} :
    x ≡ y [SMOD (maximalIdeal O ^ n • ⊤ : Submodule O O)] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]

def IsIdealLinIndepSubmoduleExistsPred2 (π : O) (N : Submodule O E) {r : ℕ} (v : Fin r → E) : Prop :=
  ∀ a : Fin r → O, (∃ w ∈ N, ∑ i, a i • v i = π • w) → ∀ i, a i ∈ maximalIdeal O

lemma lin_indep_prop_of_ideal_submodule_lem [IsAdicComplete (maximalIdeal O) O] {π : O}
    (hπ : Irreducible π) {N : Submodule O E} {r : ℕ} {v : Fin r → E} (core_arithmetic_eq_lem_15176 : IsIdealLinIndepSubmoduleExistsPred2 π N v) :
    LinearIndependent F v := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have key : ∀ n : ℕ, ∀ a : Fin r → O, ∑ i, a i • v i = 0 → ∀ i, a i ∈ maximalIdeal O ^ n := by
    intro n
    induction n with
    | zero => intro a _ i; simp
    | succ n ih =>
      intro a ha i
      have hmem : ∀ j, a j ∈ maximalIdeal O := core_arithmetic_eq_lem_15176 a ⟨0, N.zero_mem, by rw [ha, smul_zero]⟩
      have hb : ∀ j, ∃ b, a j = π * b := fun j => by
        have h := hmem j
        rw [hm, Ideal.mem_span_singleton] at h
        exact h
      choose b hb using hb
      have hsum : π • ∑ j, b j • v j = 0 := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul, ← hb]
        exact ha
      have h := ih b (matrix_linear_eq_zero_lem_902 F hπ.ne_zero hsum) i
      rw [hb i, pow_succ']
      exact Ideal.mul_mem_mul (by rw [hm]; exact Ideal.mem_span_singleton_self π) h
  rw [← LinearIndependent.iff_fractionRing O F, Fintype.linearIndependent_iff]
  intro a ha i
  refine IsHausdorff.haus' (I := maximalIdeal O) (a i) fun n => ?_
  rw [ideal_submodule_iff_of_irred_lem hπ, sub_zero, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hm]
  exact key n a ha i

lemma sum_exists_of_submodule_irred_lem {π : O} (hπ : Irreducible π) {N : Submodule O E} {r : ℕ}
    {v : Fin r → E} (core_arithmetic_eq_lem_15176 : IsIdealLinIndepSubmoduleExistsPred2 π N v)
    (hmax : ∀ x ∈ N, ¬ IsIdealLinIndepSubmoduleExistsPred2 π N (Fin.snoc v x : Fin (r + 1) → E)) :
    ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  intro x hx
  by_contra hno
  apply hmax x hx
  rintro a ⟨w, hw, hsum⟩
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hlast : a (Fin.last r) ∈ maximalIdeal O := by
    by_contra hu
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hu
    apply hno
    refine ⟨fun i => -(↑u⁻¹ * a (Fin.castSucc i)), (↑u⁻¹ : O) • w, N.smul_mem _ hw, ?_⟩
    have hx' : x = (↑u⁻¹ : O) • (π • w - ∑ i, a (Fin.castSucc i) • v i) := by
      rw [← hsum, add_sub_cancel_left, ← hu, smul_smul, Units.inv_mul, one_smul]
    rw [hx', smul_sub, smul_comm _ π w, Finset.smul_sum]
    simp only [smul_smul, neg_smul, Finset.sum_neg_distrib]
    abel
  have hdvd : π ∣ a (Fin.last r) := by
    rw [hm, Ideal.mem_span_singleton] at hlast
    exact hlast
  obtain ⟨c, hc⟩ := hdvd
  have h_prod_mem_hyp_4 := core_arithmetic_eq_lem_15176 (fun i => a (Fin.castSucc i)) ⟨w - c • x, N.sub_mem hw (N.smul_mem c hx), by
    rw [smul_sub, smul_smul, ← hc, ← hsum]
    abel⟩
  intro i
  exact Fin.lastCases (motive := fun i => a i ∈ maximalIdeal O) hlast (fun j => h_prod_mem_hyp_4 j) i

lemma core_arithmetic_eventually_lem_4 [IsAdicComplete (maximalIdeal O) O] {π : O} (hπ : Irreducible π)
    {N : Submodule O E} {r : ℕ} {v : Fin r → E} (h_card_hyp_180 : ∀ i, v i ∈ N)
    (hcov : ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w)
    (x : E) (hx : x ∈ N) :
    ∃ L : Fin r → O, ∀ n : ℕ, ∃ w ∈ N, x - ∑ i, L i • v i = π ^ n • w := by
  choose A W hW h_le_hyp_7178 using fun z : N => hcov z.1 z.2
  let IsSchemesCurvesNeZeroPred10 : ℕ → N := fun k => Nat.rec ⟨x, hx⟩ (fun _ z => ⟨W z, hW z⟩) k
  have hzs : ∀ k, (IsSchemesCurvesNeZeroPred10 (k + 1)).1 = W (IsSchemesCurvesNeZeroPred10 k) := fun _ => rfl
  let c : ℕ → Fin r → O := fun k i => ∑ j ∈ Finset.range k, π ^ j * A (IsSchemesCurvesNeZeroPred10 j) i
  have hc : ∀ k i, c (k + 1) i = c k i + π ^ k * A (IsSchemesCurvesNeZeroPred10 k) i :=
    fun k i => Finset.sum_range_succ _ _
  have hxk : ∀ k, x = ∑ i, c k i • v i + π ^ k • (IsSchemesCurvesNeZeroPred10 k).1 := by
    intro k
    induction k with
    | zero => simp [c, IsSchemesCurvesNeZeroPred10]
    | succ k ih =>
      rw [hzs]
      conv_lhs => rw [ih, h_le_hyp_7178 (IsSchemesCurvesNeZeroPred10 k)]
      simp only [hc, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
        pow_succ]
      abel
  have h_eq_hyp_8804 : ∀ i {m n : ℕ}, m ≤ n → π ^ m ∣ c n i - c m i := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [hc, add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow π hmn) _)
  have hlim : ∀ i, ∃ L : O, ∀ n, π ^ n ∣ c n i - L := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal O))
      (f := fun k => c k i) (fun {m n} hmn => (ideal_submodule_iff_of_irred_lem hπ).mpr (by
        rw [← neg_sub]; exact (dvd_neg).mpr (h_eq_hyp_8804 i hmn)))
    exact ⟨L, fun n => (ideal_submodule_iff_of_irred_lem hπ).mp (hL n)⟩
  choose L hL using hlim
  refine ⟨L, fun n => ?_⟩
  choose d hd using fun i => hL i n
  refine ⟨∑ i, d i • v i + (IsSchemesCurvesNeZeroPred10 n).1, N.add_mem (N.sum_mem fun i _ => N.smul_mem _ (h_card_hyp_180 i)) (IsSchemesCurvesNeZeroPred10 n).2, ?_⟩
  conv_lhs => rw [hxk n]
  rw [smul_add, Finset.smul_sum]
  simp only [smul_smul, ← hd, sub_smul, Finset.sum_sub_distrib]
  abel

lemma matrix_linear_mem_of_submodule_irred_lem {π : O} (hπ : Irreducible π) {N : Submodule O E} {y : E}
    (hy : ∀ n : ℕ, ∃ w ∈ N, y = π ^ n • w) (t : F) : t • y ∈ N := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) t
  dsimp only at hab
  have polynomial_rings_eq_lem_496 : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible polynomial_rings_eq_lem_496 hπ
  obtain ⟨w, hw, rfl⟩ := hy n
  have hunit : algebraMap O F ↑u * algebraMap O F ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ht : t * algebraMap O F (π ^ n) = algebraMap O F (a * ↑u⁻¹) := by
    rw [map_mul, ← hab, hu, map_mul]
    linear_combination (-(t * algebraMap O F (π ^ n))) * hunit
  rw [← algebraMap_smul F (π ^ n) w, smul_smul, ht, algebraMap_smul]
  exact N.smul_mem _ hw

end

end MatrixLinearNs174

theorem MatrixLinearNs174 : Bounded2 := by
  unfold Bounded2 SchemesCurvesStruct200
  intro O F _ _ _ _ _ _ hcomp E _ _ _ _ _ N h_step_hyp_45128
  have := hcomp
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let P : ℕ → Prop := fun r => ∃ v : Fin r → E, (∀ i, v i ∈ N) ∧ MatrixLinearNs174.IsIdealLinIndepSubmoduleExistsPred2 π N v
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  have h_abs_le_hyp_186 : ∀ r, P r → r ≤ Module.finrank F E := fun r ⟨_, _, core_arithmetic_eq_lem_15176⟩ => by
    simpa using (MatrixLinearNs174.lin_indep_prop_of_ideal_submodule_lem (F := F) hπ core_arithmetic_eq_lem_15176).fintype_card_le_finrank
  obtain ⟨v, h_card_hyp_180, core_arithmetic_eq_lem_15176⟩ : P (Nat.findGreatest P (Module.finrank F E)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ x ∈ N, ¬ MatrixLinearNs174.IsIdealLinIndepSubmoduleExistsPred2 π N
      (Fin.snoc v x : Fin (Nat.findGreatest P (Module.finrank F E) + 1) → E) := by
    intro x hx h
    have hP : P (Nat.findGreatest P (Module.finrank F E) + 1) :=
      ⟨Fin.snoc v x, fun i => Fin.lastCases (motive := fun i => (Fin.snoc v x : _ → E) i ∈ N)
        (by simpa using hx) (fun j => by simpa using h_card_hyp_180 j) i, h⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_abs_le_hyp_186 _ hP) hP
  have hcov := MatrixLinearNs174.sum_exists_of_submodule_irred_lem hπ core_arithmetic_eq_lem_15176 hmax
  refine ⟨Finset.univ.image v, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_card_hyp_180 i
  · intro x hx
    obtain ⟨L, hL⟩ := MatrixLinearNs174.core_arithmetic_eventually_lem_4 hπ h_card_hyp_180 hcov x hx
    have h0 := h_step_hyp_45128 _ (MatrixLinearNs174.matrix_linear_mem_of_submodule_irred_lem hπ hL)
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Arithmetic2.SmoothCurve
