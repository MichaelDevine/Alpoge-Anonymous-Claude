import Proofs.CoreArithmetic.CoreArithmeticInjNsInjAbsDvd10

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372.ComplexAnalyticNs108
variable {g : ℕ}

section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {h : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F}

lemma abs_ne_zero_lem_220 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
lemma core_arithmetic_eq_lem_18904 {ω : F} {n : ℕ} (hn : n ≠ 0) (e : ω ^ n = 1) : v ω = 1 := by
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' hn).1 this
lemma core_arithmetic_ne_zero_lem_2 (S : WittSubspaceNs1120 h ζ u) (n : ℤ) : ζ n ^ (8 * h.natAbs ^ 2) = 1 := by
  rw [← abs_eq_lem_578 S, ← matrix_linear_eq_lem_7680 S n]; congr 1; push_cast; rw [sq_abs]
lemma core_arithmetic_eq_lem_13824 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (n : ℤ) : v (ζ n) = 1 :=
  core_arithmetic_eq_lem_18904 v (by have := Int.natAbs_pos.2 h0; positivity) (core_arithmetic_ne_zero_lem_2 S n)
lemma core_arithmetic_ne_zero_lem_206 {ω : F} {n : ℕ} (hn : v (n : F) = 1) (e : ω ^ n = 1) (h1 : v (ω - 1) < 1) : ω = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have h_eq_hyp_3316 := core_arithmetic_eq_lem_18904 v n0 e
  have a : ∀ i : ℕ, v (ω ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have : ω ^ (i + 1) - 1 = ω * (ω ^ i - 1) + (ω - 1) := by ring
      rw [this]
      exact v.map_add_lt (by rwa [map_mul, h_eq_hyp_3316, one_mul]) h1
  have s : ∑ i ∈ Finset.range n, ω ^ i = 0 := by
    have := geom_sum_mul ω n
    rw [e, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  have t : v (∑ i ∈ Finset.range n, (ω ^ i - 1)) < 1 := v.map_sum_lt one_ne_zero fun i _ => a i
  rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg] at t
  simp [hn] at t
lemma core_arithmetic_exists_lem_1088 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (a n : ArtinGaloisFramesNs g) : v (u (a + (2 * h) • n)) = v (u a) := by
  rw [S.convex_measure_exists_lem_240, map_mul, core_arithmetic_eq_lem_13824 v S h0, one_mul]
lemma core_arithmetic_le_lem_6686 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (a b c d y : ArtinGaloisFramesNs g) (e : a + b + c + d + (2 : ℤ) • y = 0) :
    ∃ m : ArtinGaloisFramesNs g, v 2 ^ g * (v (u a) * v (u b) * v (u c) * v (u d)) ≤
      v (u (a + y + h • m)) * v (u (b + y + h • m)) * v (u (c + y + h • m)) * v (u (d + y + h • m)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun m : artinGaloisDef_1040 g → Fin 2 =>
    v (u (a + y + h • coreArithmeticDef_20 m)) * v (u (b + y + h • coreArithmeticDef_20 m)) * v (u (c + y + h • coreArithmeticDef_20 m)) * v (u (d + y + h • coreArithmeticDef_20 m))
  refine ⟨coreArithmeticDef_20 m, ?_⟩
  have := congrArg v (S.core_arithmetic_prop_of_sum_lem_62.choose_spec a b c d y e)
  simp only [map_mul, map_pow] at this
  rw [this]
  refine v.map_sum_le fun i _ => ?_
  simp only [map_mul, core_arithmetic_eq_lem_13824 v S h0, one_mul]
  exact hm i
lemma val_exists_lem_144 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (a : ArtinGaloisFramesNs g) : ∃ m, ∀ m', v (u (a + h • m')) ≤ v (u (a + h • m)) :=
  combinatorics_graph_exists_lem_178 (fun m => v (u (a + h • m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • (m + (2 : ℤ) • n) = a + h • m + (2 * h) • n := by module
    rw [this, core_arithmetic_exists_lem_1088 v S h0]
lemma core_arithmetic_exists_lem_114 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, MatrixLinearRingNs2 h (fun a => v (u a)) ψ := by
  choose m hm using val_exists_lem_144 v S h0
  refine ⟨fun a => v (u (a + h • m a)), fun a => by rw [S.even], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩⟩
  simpa [h2] using core_arithmetic_le_lem_6686 v S h0 a b c d y e
lemma core_arithmetic_ne_zero_lem_418 (H : PolynomialRingsNs300 h u) {ψ : ArtinGaloisFramesNs g → Γ} (T : MatrixLinearRingNs2 h (fun a => v (u a)) ψ) (a : ArtinGaloisFramesNs g) : ψ a ≠ 0 := by
  obtain ⟨m, hm⟩ := H a
  intro e
  have := T.le a m
  rw [e, le_zero_iff] at this
  exact hm (by simpa using this)
lemma core_arithmetic_eq_lem_21742 {ψ : ArtinGaloisFramesNs g → Γ} (T : MatrixLinearRingNs2 h (fun a => v (u a)) ψ) {a : ArtinGaloisFramesNs g} (ha : Top v h u a) : ψ a = v (u a) := by
  obtain ⟨m, hm⟩ := T.ex a
  exact le_antisymm (hm ▸ ha m) (T.witt_subspace_le_of_fin_place_ideal_lem_2 a a 0 (by simp))

lemma core_arithmetic_le_of_exp_lem_10 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) {B : Γ} (hB : ∀ m, v (u (h • m)) ≤ B) (a : ArtinGaloisFramesNs g) :
    v (2 ^ g * u a) ≤ B := by
  obtain ⟨b, hb⟩ := combinatorics_graph_exists_lem_178 (fun a => v (u a)) (N := 2 * h) (by omega) (core_arithmetic_exists_lem_1088 v S h0)
  rw [map_mul, map_pow]
  refine (mul_le_mul' le_rfl (hb a)).trans ?_
  by_cases z : v (u b) = 0
  · simp [z]
  obtain ⟨m, hm⟩ := core_arithmetic_le_lem_6686 v S h0 b b b (-b) (-b) (by module)
  rw [add_neg_cancel, zero_add, S.even] at hm
  have h1 : v 2 ^ g * v (u b) ^ 3 * v (u b) ≤ B ^ 3 * v (u b) := by
    refine le_trans (le_of_eq ?_) (hm.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (hB m) (hB m)) (hB m)) (hb _)).trans
      (le_of_eq ?_)))
    · rw [pow_three]; ac_rfl
    · rw [pow_three]; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (zero_lt_iff.2 z)
  have h3 : v 2 ^ g ≤ 1 := pow_le_one' (by simpa using abs_ne_zero_lem_220 v 2) g
  refine (pow_le_pow_iff_left₀ zero_le' zero_le' (n := 3) (by norm_num)).1 (le_trans ?_ h2)
  rw [mul_pow]
  refine mul_le_mul' ?_ le_rfl
  rw [pow_three]
  exact mul_le_of_le_one_right' (mul_le_one' h3 h3)
lemma core_arithmetic_le_lem_1856 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) (hB : ∀ m, v (u (h • m)) ≤ 1) (a : ArtinGaloisFramesNs g) :
    v (u a) ≤ 1 := by simpa [h2] using core_arithmetic_le_of_exp_lem_10 v S h0 hB a
lemma witt_subspace_eq_lem_48 (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) (R : Subring F) (hR : ∀ m, u (h • m) ∈ R) (a : ArtinGaloisFramesNs g) :
    IsIntegral R (2 ^ g * u a) := by
  have := iInf_valuationSubring_superset (s := (R : Set F))
  rw [Subring.closure_eq] at this
  have m : 2 ^ g * u a ∈ (integralClosure R F).toSubring := by
    rw [← this, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact (V.valuation_le_one_iff _).1
      (core_arithmetic_le_of_exp_lem_10 V.valuation S h0 (fun m => (V.valuation_le_one_iff _).2 (hV (hR m))) a)
  exact m

variable {l : ℤ}
lemma submodule_abs_le_of_matrix_lem (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) (hl : Odd l) (h2 : v 2 = 1) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, u (l • c) ≠ 0 → ∃ n : ℤ, v (u (l • c)) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, Top v (2 * l) u a → u a ≠ 0 ∧ ∃ k : ℤ, v (u a) ^ (D * e) = t ^ k := by
  have h0 : 2 * l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
  obtain ⟨ψ, T⟩ := core_arithmetic_exists_lem_114 v S h0 h2
  have hψ := core_arithmetic_ne_zero_lem_418 v H T
  obtain ⟨D, hD, hp⟩ := T.submodule_abs_le_of_matrix_lem hl hψ ht e fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]
    refine hc _ fun z => hψ (l • c) ?_
    rw [← hm, z, map_zero]
  refine ⟨D, hD, fun a ha => ?_⟩
  have := core_arithmetic_eq_lem_21742 v T ha
  refine ⟨fun z => hψ a (by rw [this, z, map_zero]), ?_⟩
  rw [← this]; exact hp a
lemma abelian_heights_prop_of_norm_lem (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) (hl : l ≠ 0) (h2 : v 2 = 1) (G : CoreArithmeticNs3170 v l u) (a : ArtinGaloisFramesNs g) :
    v (u a) ≤ 1 ∧ ∃ m, v (u (a + (2 * l) • m)) = 1 := by
  obtain ⟨ψ, T⟩ := core_arithmetic_exists_lem_114 v S (by omega) h2
  have := T.IsMatrixLinearPropPred hl (core_arithmetic_ne_zero_lem_418 v H T) (fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    obtain ⟨m', hm'⟩ := (G c).2
    refine le_antisymm ?_ (hm' ▸ T.le _ m')
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]; exact (G _).1) a
  exact ⟨this ▸ T.witt_subspace_le_of_fin_place_ideal_lem_2 a a 0 (by simp), this ▸ T.ex a⟩

lemma core_arithmetic_eventually_lem_10 (x : v.valuationSubring) : IsLocalRing.residue v.valuationSubring x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

lemma polynomial_rings_prop_lem_1586 (L : ℕ) (hL : Odd L) (S : WittSubspaceNs1120 (2 * L) ζ u) (H : PolynomialRingsNs300 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : MatrixLinearNs120 L ζ) (G : CoreArithmeticNs3170 v L u) {A B : AbelianHeightsNs14 g ℤ} (hA : TensorLiouvilleNs68 32 A 1) (hB : TensorLiouvilleNs68 32 B 1) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : TensorLiouvilleNs68 L A B := by
  have h_eq_hyp_7516 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  have ga := abelian_heights_prop_of_norm_lem v S H h_eq_hyp_7516 h2 G
  let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (core_arithmetic_eq_lem_13824 v S (by omega) n).le⟩
  let u' : ArtinGaloisFramesNs g → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
  have S' : WittSubspaceNs1120 (2 * L) ζ' u' := matrix_linear_prop_of_inj_lem_34 v.valuationSubring.subtype Subtype.val_injective S
  let r := IsLocalRing.residue v.valuationSubring
  refine core_arithmetic_prop_lem_2996 L hL (matrix_linear_eq_lem_11118 S' r) (fun a => ?_) ?_ (fun n hn => hP n ?_) hA hB (κ := r ⟨κ, hκ⟩) fun a => ?_
  · obtain ⟨m, hm⟩ := (ga a).2
    exact ⟨m, fun z => ((core_arithmetic_eventually_lem_10 v _).1 z).ne hm⟩
  · intro z
    have : r 2 = 0 := by rw [map_ofNat]; exact z
    exact ((core_arithmetic_eventually_lem_10 v _).1 this).ne h2
  · refine core_arithmetic_ne_zero_lem_206 v hl ?_ ((core_arithmetic_eventually_lem_10 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
    rw [← abs_eq_lem_578 S, ← matrix_linear_eq_lem_7680 S n]; congr 1; ring
  · rw [← sub_eq_zero, ← map_mul, ← map_sub]
    exact (core_arithmetic_eventually_lem_10 v _).2 (e a)
lemma matrix_eq_lem_980 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} (H : TensorLiouvilleNs68 N A (-B)) : TensorLiouvilleNs68 N (-A) B := fun i j => by
  have := (H i j).neg_right
  simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
  convert this using 1; ring
lemma core_arithmetic_eq_lem_7502 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} (H : TensorLiouvilleNs68 N (-A) B) : TensorLiouvilleNs68 N A (-B) := by
  simpa using matrix_eq_lem_980 (A := -A) (B := -B) (by simpa using H)
lemma ncard_supp_eq_zero_of_lin_indep_lem (L : ℕ) (hL : Odd L) (S : WittSubspaceNs1120 (2 * L) ζ u) (H : PolynomialRingsNs300 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : MatrixLinearNs120 L ζ) (G : CoreArithmeticNs3170 v L u) {A B : AbelianHeightsNs14 g ℤ} (hA : TensorLiouvilleNs68 32 A 1 ∨ TensorLiouvilleNs68 32 A (-1))
    (hB : TensorLiouvilleNs68 32 B 1 ∨ TensorLiouvilleNs68 32 B (-1)) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : TensorLiouvilleNs68 L A B ∨ TensorLiouvilleNs68 L A (-B) := by
  have n : ∀ (A : AbelianHeightsNs14 g ℤ) a, u (-A *ᵥ a) = u (A *ᵥ a) := fun A a => by rw [neg_mulVec, S.even]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact .inl (polynomial_rings_prop_lem_1586 v L hL S H h2 hl hP G hA hB hκ e)
  · exact .inr (polynomial_rings_prop_lem_1586 v L hL S H h2 hl hP G hA (matrix_eq_lem_980 hB) hκ fun a => by rw [n]; exact e a)
  · exact .inr (core_arithmetic_eq_lem_7502 (polynomial_rings_prop_lem_1586 v L hL S H h2 hl hP G (matrix_eq_lem_980 hA) hB hκ fun a => by rw [n]; exact e a))
  · have := core_arithmetic_eq_lem_7502 (polynomial_rings_prop_lem_1586 v L hL S H h2 hl hP G (matrix_eq_lem_980 hA) (matrix_eq_lem_980 hB) hκ fun a => by rw [n, n]; exact e a)
    exact .inl (by simpa using this)
end val

lemma artin_galois_le_lem_16 {h : ℤ} {ζ : ℤ → ℂ} {u : ArtinGaloisFramesNs g → ℂ} (S : WittSubspaceNs1120 h ζ u) (h0 : h ≠ 0) {B : ℝ}
    (hB : ∀ m, ‖u (h • m)‖ ≤ B) (a : ArtinGaloisFramesNs g) : ‖u a‖ ≤ 2 ^ g * B := by
  have nz : ∀ n, ‖ζ n‖ = 1 := fun n =>
    Complex.norm_eq_one_of_pow_eq_one (core_arithmetic_ne_zero_lem_2 S n) (by have := Int.natAbs_pos.2 h0; positivity)
  obtain ⟨b, hb⟩ := combinatorics_graph_exists_lem_178 (fun a => ‖u a‖) (N := 2 * h) (by omega) fun a n => by rw [S.convex_measure_exists_lem_240, norm_mul, nz, one_mul]
  refine (hb a).trans ?_
  have constantZero : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases (norm_nonneg (u b)).eq_or_lt with z | z
  · rw [← z]; positivity
  have R := congrArg norm (S.core_arithmetic_prop_of_sum_lem_62.choose_spec b b b (-b) (-b) (by module))
  simp only [add_neg_cancel, zero_add, S.even, norm_mul, norm_pow, Complex.norm_ofNat] at R
  have h1 : 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) ≤ (2 ^ g * 2 ^ g) * (B * B * B * ‖u b‖) := by
    rw [R]
    refine (norm_sum_le_of_le (n := fun _ => B * B * B * ‖u b‖) _ fun m _ => ?_).trans (le_of_eq ?_)
    · simp only [norm_mul, nz, one_mul]
      have := hB (coreArithmeticDef_20 m)
      have := hb (-b + -b + h • coreArithmeticDef_20 m)
      gcongr
    · simp [pow_add]
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h2 : ‖u b‖ ^ 3 ≤ 2 ^ g * B ^ 3 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (zero_lt_one.trans_le p) z)
    calc _ = 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ z.le (by positivity) (n := 3) (by norm_num)).1 (h2.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ p (by norm_num)) (by positivity)

end MatrixLinearNs2372.CoreArithmeticInjNs
