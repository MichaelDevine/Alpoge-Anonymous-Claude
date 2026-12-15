import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section

namespace Arithmetic2.ArtinGaloisNs304

open Classical Arithmetic2.CoreArithmeticNs2070 Polynomial IntermediateField Module

namespace MatrixLinearNs2762

def submoduleDef_18 (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (P : ValuationSubring L) (π : L)
    (n : ℕ) : Submodule k L where
  carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
    f * (if O = P then π ^ n else 1) ∈ O}
  add_mem' := by
    intro a b ha hb O hO
    simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
  zero_mem' := by
    intro O _
    simp
  smul_mem' := by
    intro c f hf O hO
    simp only [Algebra.smul_def, mul_assoc]
    exact O.mul_mem _ _ (hO c) (hf O hO)

def MatrixLinearNs1134 {L : Type} [Field L] (P : ValuationSubring L) (π : L) : Prop :=
  π ≠ 0 ∧ P.valuation π < 1 ∧ ∀ f : L, f ≠ 0 → ∃ n : ℤ, P.valuation (f * π ^ n) = 1

theorem matrix_linear_eq_lem_3658 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : MatrixLinearNs232 k L) (f : L)
    (hf : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → f ∈ O) :
    ∃ c : k, algebraMap k L c = f := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hnot : f ∉ (integralClosure k L).toSubring := by
    intro hmem
    have hint : IsIntegral k f := hmem
    obtain ⟨c, hc⟩ := hC.2 f hint.isAlgebraic
    exact coeff_ne_zero_of_val_lem c hc
  obtain ⟨V, h_subset_hyp_124, h_cont_hyp_40⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  refine h_cont_hyp_40 (hf V fun c => h_subset_hyp_124 ?_)
  show algebraMap k L c ∈ (integralClosure k L).toSubring
  exact isIntegral_algebraMap

theorem matrix_linear_mem_lem_1268 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

theorem val_eq_lem_404 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem val_eq_of_coeff_lem {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (matrix_linear_mem_lem_1268 P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [val_eq_lem_404 P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, val_eq_lem_404 P hk hp]

theorem val_eq_lem_98 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have polynomial_rings_eq_lem_1442 : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [val_eq_of_coeff_lem P hk ht q polynomial_rings_eq_lem_1442, mul_one]

theorem val_eq_lem_312 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := val_eq_lem_98 P hk ht s hs
  obtain ⟨n, hn⟩ := val_eq_lem_98 P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]

theorem sum_ne_zero_of_val_lem {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact matrix_linear_eq_zero_lem_1390 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)

theorem val_eq_of_finrank_lem {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with core_arithmetic_eq_lem_15176
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    apply sum_ne_zero_of_val_lem P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi h_step_hyp_59288 heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have h_ne_zero_hyp_298 : (g j : L) ≠ 0 := left_ne_zero_of_mul h_step_hyp_59288
      obtain ⟨polynomial_rings_eq_lem, core_arithmetic_eq_lem_18448, hi⟩ := val_eq_lem_312 P hk ht _ (g i).2 hgi
      obtain ⟨matrix_linear_mem_of_norm_lem_8, IsAbsExistsPred342, hj⟩ := val_eq_lem_312 P hk ht _ (g j).2 h_ne_zero_hyp_298
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (core_arithmetic_eq_lem_18448 + matrix_linear_mem_of_norm_lem_8) (IsAbsExistsPred342 + polynomial_rings_eq_lem)
      calc v (x i) * v t ^ (core_arithmetic_eq_lem_18448 + matrix_linear_mem_of_norm_lem_8)
          = v (x i) * (v (g i : L) * v t ^ polynomial_rings_eq_lem) * v t ^ matrix_linear_mem_of_norm_lem_8 := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ polynomial_rings_eq_lem * v t ^ matrix_linear_mem_of_norm_lem_8) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ polynomial_rings_eq_lem * v t ^ matrix_linear_mem_of_norm_lem_8) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ matrix_linear_mem_of_norm_lem_8) * v t ^ polynomial_rings_eq_lem := by ac_rfl
        _ = v (x j) * v t ^ (IsAbsExistsPred342 + polynomial_rings_eq_lem) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem matrix_linear_lt_lem_142 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (h_coeff_hyp_50 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' h_coeff_hyp_50 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)

theorem matrix_linear_eq_lem_6818 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (polynomial_rings_lt_lem_106 : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have h_coeff_hyp_50 : γ ≤ 1 := ha.trans polynomial_rings_lt_lem_106.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (matrix_linear_lt_lem_142 hγ h_coeff_hyp_50 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (matrix_linear_lt_lem_142 hγ h_coeff_hyp_50 hb polynomial_rings_lt_lem_106 hmn))

theorem matrix_linear_le_lem_1680 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (h_coeff_hyp_50 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' h_coeff_hyp_50 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)

theorem val_le_lem_148 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (matrix_linear_exists_lem_1318 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (core_arithmetic_eq_zero_lem_46 : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    val_eq_of_finrank_lem P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ core_arithmetic_eq_zero_lem_46)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 core_arithmetic_eq_zero_lem_46)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact matrix_linear_le_lem_1680 hγ ht.le hc hf hlt h
  · exact matrix_linear_le_lem_1680 hγ ht.le hc hf hlt h.symm

theorem val_abs_exists_lem_2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (matrix_linear_exists_lem_1318 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have mvpoly_poly_submodule_exists_lem_6 : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using mvpoly_poly_submodule_exists_lem_6
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318)
  have coeff_ne_zero_of_val_lem : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    val_eq_of_finrank_lem P hk ht (fun i => f (i : ℕ)) (fun i => coeff_ne_zero_of_val_lem i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact matrix_linear_eq_lem_6818 hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h

theorem val_le_of_abs_lem_2 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (nat_deg_lt_fld_2 : 0 < P.valuation π) (h_step_hyp_15080 : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ nat_deg_lt_fld_2 h_step_hyp_15080
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this

theorem val_eq_lem_330 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (h_ne_zero_hyp_1270 : P.valuation t ≤ P.valuation π) (nat_deg_lt_fld_2 : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (h_ne_zero_hyp_1270.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have h_step_hyp_26132 : π ≠ 0 := (Valuation.ne_zero_iff _).1 nat_deg_lt_fld_2.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ nat_deg_lt_fld_2, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ nat_deg_lt_fld_2]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f h_step_hyp_26132).symm
      rw [e, map_mul, hn, pow_succ]

theorem val_ne_zero_lem_60 {k L : Type} [Field k] [Field L] [Algebra k L]
    (hC : MatrixLinearNs232 k L) (P : ValuationSubring L) (hP : P ∈ points_2 k L) :
    ∃ t : L, t ≠ 0 ∧ P.valuation t < 1 ∧ FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨s, hs, hfin⟩, -⟩ := hC
  obtain ⟨hk, hres⟩ := hP
  by_cases hsP : s ∈ P
  · obtain ⟨c, hc⟩ := hres s hsP
    refine ⟨s - algebraMap k L c, ?_, hc, ?_⟩
    · intro h
      apply hs
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    · have e : k⟮s - algebraMap k L c⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2
            (sub_mem (mem_adjoin_simple_self k s) (IntermediateField.algebraMap_mem _ c))
        · apply adjoin_simple_le_iff.2
          have := add_mem (mem_adjoin_simple_self k (s - algebraMap k L c))
            (IntermediateField.algebraMap_mem k⟮s - algebraMap k L c⟯ c)
          simpa using this
      rw [e]
      exact hfin
  · have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.zero_mem)
    refine ⟨s⁻¹, inv_ne_zero hs0, ?_, ?_⟩
    · have : 1 < P.valuation s := by
        rw [← not_le, P.valuation_le_one_iff]
        exact hsP
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ this
    · have e : k⟮s⁻¹⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k s))
        · apply adjoin_simple_le_iff.2
          simpa using inv_mem (mem_adjoin_simple_self k s⁻¹)
      rw [e]
      exact hfin

theorem matrix_linear_prop_lem_1284 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : MatrixLinearNs232 k L) (P : ValuationSubring L) (hP : P ∈ points_2 k L) : ∃ π : L, MatrixLinearNs1134 P π := by
  obtain ⟨t, matrix_linear_exists_lem_1318, ht, hfin⟩ := val_ne_zero_lem_60 hC P hP
  have hk : ∀ c : k, algebraMap k L c ∈ P := hP.1
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318)
  obtain ⟨a, ⟨π, h_step_hyp_18484, h_ne_zero_hyp_1270, h_step_hyp_15080⟩, hmax⟩ := Set.exists_max_image _ id
    (val_abs_exists_lem_2 P hk matrix_linear_exists_lem_1318 ht) ⟨P.valuation t, t, rfl, le_rfl, ht⟩
  subst h_step_hyp_18484
  have nat_deg_lt_fld_2 : 0 < P.valuation π := hγ.trans_le h_ne_zero_hyp_1270
  have h_log_hyp_54 : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := val_le_of_abs_lem_2 P (val_abs_exists_lem_2 P hk matrix_linear_exists_lem_1318 ht) nat_deg_lt_fld_2 h_step_hyp_15080
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ f : L, f ≠ 0 → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
    intro f core_arithmetic_eq_zero_lem_46 hf1
    obtain ⟨N, hN⟩ := val_le_lem_148 P hk matrix_linear_exists_lem_1318 ht f core_arithmetic_eq_zero_lem_46 hf1
    apply val_eq_lem_330 P h_ne_zero_hyp_1270 nat_deg_lt_fld_2 h_log_hyp_54 (M * N) f _ hf1
    calc P.valuation π ^ (M * N) = (P.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ P.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ P.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 nat_deg_lt_fld_2.ne', h_step_hyp_15080, ?_⟩
  intro f core_arithmetic_eq_zero_lem_46
  rcases lt_trichotomy (P.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 f core_arithmetic_eq_zero_lem_46 h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ nat_deg_lt_fld_2.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : P.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 f⁻¹ (inv_ne_zero core_arithmetic_eq_zero_lem_46) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 core_arithmetic_eq_zero_lem_46)]

theorem matrix_linear_finite_lem_22 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : MatrixLinearNs232 k L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨t0, matrix_linear_exists_lem_1318, hfin⟩, -⟩ := hC
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton matrix_linear_exists_lem_1318 ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let h_eq_hyp_8752 := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let h_eq_hyp_2944 := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ h_eq_hyp_8752 := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ h_eq_hyp_8752 := Algebra.toModule
  let : SMul k⟮t⟯ h_eq_hyp_8752 := Algebra.toSMul
  let : Algebra k⟮t0⟯ h_eq_hyp_2944 := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ h_eq_hyp_2944 := Algebra.toModule
  let : SMul k⟮t0⟯ h_eq_hyp_2944 := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ h_eq_hyp_8752 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional h_eq_hyp_8752 L := by
    unfold h_eq_hyp_8752
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ h_eq_hyp_2944 L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ h_eq_hyp_2944 L
  have : IsScalarTower k⟮t⟯ h_eq_hyp_8752 L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ h_eq_hyp_8752 L

theorem matrix_linear_iff_lem_738 {k L : Type} [Field k] [Field L] [Algebra k L] (t f : L) :
    (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → t ∈ O → f ∈ O) ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := by
  have h := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap k L) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : f ∈ (integralClosure (Algebra.adjoin k {t}).toSubring L).toSubring ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := Iff.rfl
  rw [← key, ← h, Subring.mem_iInf]
  constructor
  · rintro hf ⟨V, hV⟩
    exact hf V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  · intro hf O hk ht
    refine hf ⟨O, ?_⟩
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · rw [Set.mem_singleton_iff.mp hx]
      exact ht

theorem matrix_linear_eq_lem_3058 {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) {ι : Type}
    [Fintype ι] (g : ι → k⟮t⟯) :
    ∃ D : k[X], aeval t D ≠ 0 ∧ ∀ l, ∃ P : k[X], aeval t P = (g l : L) * aeval t D := by
  classical
  have h1 : ∀ l, ∃ P Q : k[X], aeval t Q ≠ 0 ∧ (g l : L) = aeval t P / aeval t Q := by
    intro l
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g l : L)).1 (g l).2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs]
      simp
    · exact ⟨r, s, hs, hrs⟩
  choose P Q hQ hPQ using h1
  refine ⟨∏ l, Q l, ?_, fun l => ⟨P l * ∏ l' ∈ Finset.univ.erase l, Q l', ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hQ l
  · rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ l), hPQ l]
    simp only [map_mul, map_prod]
    field_simp [hQ l]

theorem finrank_le_of_sum_lem_4 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : MatrixLinearNs232 k L) (t : L) (ht : Transcendental k t) (n m : ℕ) (s : Fin m → L)
    (hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {t}) L)
    (hind : ∀ c : Fin m → k,
      (∑ i, c i • s i) * (t ^ n)⁻¹ ∈ integralClosure (Algebra.adjoin k {t}) L → c = 0) :
    m ≤ n * finrank k⟮t⟯ L := by
  classical
  set S := integralClosure (Algebra.adjoin k {t}) L with hS
  have matrix_linear_exists_lem_1318 : t ≠ 0 := ht.ne_zero
  have hinj : Function.Injective (aeval (R := k) t) := transcendental_iff_injective.mp ht
  letI : Algebra k[X] L := (aeval (R := k) t).toRingHom.toAlgebra
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (p : k[X]) (x : L), p • x = aeval t p * x := fun p x => Algebra.smul_def p x
  have : Module.IsTorsionFree k[X] L := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h
    rcases mul_eq_zero.mp h with h | h
    · left
      exact hinj (by simpa using h)
    · right
      exact h
  have hA : ∀ p : k[X], aeval t p ∈ S := fun p =>
    (mem_integralClosure_iff _ _).2
      (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := L)
        (x := ⟨aeval t p, Polynomial.aeval_mem_adjoin_singleton k t⟩))
  set M : Submodule k[X] L := Submodule.span k[X] (Set.range s) with hM
  have val_fld_1746 : ∀ x ∈ M, x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hs i
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
      exact S.mul_mem (hA a) hx
  have : Module.Finite k[X] M := Module.Finite.span_of_finite _ (Set.finite_range s)
  have : Module.Free k[X] M := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis k[X] M with hb
  have : FiniteDimensional k⟮t⟯ L := matrix_linear_finite_lem_22 hC t ht
  have hr : Fintype.card (Module.Free.ChooseBasisIndex k[X] M) ≤ finrank k⟮t⟯ L := by
    apply LinearIndependent.fintype_card_le_finrank (b := fun l => ((b l : M) : L))
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    obtain ⟨D, hD, hP⟩ := matrix_linear_eq_lem_3058 t g
    choose P hP using hP
    have h0 : ∑ l, P l • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, polynomial_rings_eq_of_mvpoly_poly_lem_560, hP, ZeroMemClass.coe_zero]
      have := congrArg (fun z => aeval t D * z) hg
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Algebra.smul_def]
      change (g l' : L) * aeval t D * (b l' : L) = aeval t D * ((g l' : L) * (b l' : L))
      ring
    have hPl := Fintype.linearIndependent_iff.mp b.linearIndependent P h0 l
    have := hP l
    rw [hPl, map_zero] at this
    exact Subtype.ext ((mul_eq_zero.mp this.symm).resolve_right hD)
  have hmem : ∀ i, s i ∈ M := fun i => Submodule.subset_span ⟨i, rfl⟩
  let v : Fin m → (Module.Free.ChooseBasisIndex k[X] M × Fin n → k) := fun i matrix_det_prod_eq_lem_42 =>
    (b.repr ⟨s i, hmem i⟩ matrix_det_prod_eq_lem_42.1).coeff matrix_det_prod_eq_lem_42.2
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      apply hind c
      set x : M := ∑ i, (C (c i)) • (⟨s i, hmem i⟩ : M) with hx
      have hxL : (x : L) = ∑ i, c i • s i := by
        simp only [hx, Submodule.coe_sum, Submodule.coe_smul, polynomial_rings_eq_of_mvpoly_poly_lem_560, aeval_C, Algebra.smul_def]
      have matrix_linear_eq_lem_10524 : ∀ l, ∀ j < n, (b.repr x l).coeff j = 0 := by
        intro l j hj
        have := congrFun hc (l, ⟨j, hj⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
        rw [← this, hx, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul, finsetSum_coeff, coeff_C_mul]
      have h_step_hyp_42908 : ∀ l, X ^ n ∣ b.repr x l := fun l => X_pow_dvd_iff.2 (matrix_linear_eq_lem_10524 l)
      choose q hq using h_step_hyp_42908
      have hxy : x = (X ^ n : k[X]) • ∑ l, q l • b l := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hq l, mul_smul]
      rw [← hxL, hxy, Submodule.coe_smul, polynomial_rings_eq_of_mvpoly_poly_lem_560, map_pow, aeval_X, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n matrix_linear_exists_lem_1318), one_mul]
      exact val_fld_1746 _ (Submodule.coe_mem _)
    intro i
    rw [hc0]
    rfl
  have hm := core_arithmetic_eq_lem_15176.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hm
  calc m ≤ Fintype.card (Module.Free.ChooseBasisIndex k[X] M) * n := hm
    _ ≤ finrank k⟮t⟯ L * n := Nat.mul_le_mul_right n hr
    _ = n * finrank k⟮t⟯ L := Nat.mul_comm _ _

theorem ideal_prime_val_iff_lem {L S : Type} [Field L] [CommRing S] [Algebra S L]
    (O : ValuationSubring L) (hO : ∀ s : S, algebraMap S L s ∈ O) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1 := by
  let φ : S →+* O := (algebraMap S L).codRestrict O hO
  refine ⟨Ideal.comap φ (IsLocalRing.maximalIdeal O), inferInstance, fun s => ?_⟩
  rw [Ideal.mem_comap]
  exact ValuationSubring.valuation_lt_one_iff O (φ s)

theorem matrix_linear_exists_of_ideal_lem_4 {S : Type} [CommRing S] [IsDedekindDomain S] (Q : Ideal S)
    [hQ : Q.IsMaximal] (c d : S) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ z, z ∉ Q ∧ ∃ s, z * c = d * s ∨ (z * d = c * s ∧ s ∈ Q) := by
  have hc' : Ideal.span {c} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hc
  have hd' : Ideal.span {d} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hd
  obtain ⟨CoreArithmeticNs684, h_mem_hyp_1720, norm_le_lem_26⟩ := Ideal.eq_prime_pow_mul_coprime hc' Q
  obtain ⟨absDef_316, h_disjoint_hyp_26, has_deriv_eq_lem_62⟩ := Ideal.eq_prime_pow_mul_coprime hd' Q
  generalize Multiset.count Q _ = γ at norm_le_lem_26
  generalize Multiset.count Q _ = δ at has_deriv_eq_lem_62
  have norm_le_lem_1184 : ∀ J : Ideal S, Q ⊔ J = ⊤ → ¬ J ≤ Q := fun J matrix_eq_zero_lem_168 hle =>
    hQ.ne_top (by rw [← matrix_eq_zero_lem_168, sup_eq_left.mpr hle])
  rcases le_or_gt δ γ with h | h
  · obtain ⟨z, hzJ, h_step_hyp_31988⟩ := SetLike.not_le_iff_exists.mp (norm_le_lem_1184 absDef_316 h_disjoint_hyp_26)
    have h_mem_hyp_1790 : c ∈ Q ^ δ := by
      have : c ∈ Ideal.span {c} := Ideal.mem_span_singleton_self c
      rw [norm_le_lem_26] at this
      have h1 : c ∈ Q ^ γ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have deriv_card_coeff_prop_lem : z * c ∈ Ideal.span {d} := by
      rw [has_deriv_eq_lem_62, mul_comm (Q ^ δ)]
      exact Ideal.mul_mem_mul hzJ h_mem_hyp_1790
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp deriv_card_coeff_prop_lem
    exact ⟨z, h_step_hyp_31988, s, Or.inl (by rw [← hs]; ring)⟩
  · obtain ⟨z, hzJ, h_step_hyp_31988⟩ := SetLike.not_le_iff_exists.mp (norm_le_lem_1184 CoreArithmeticNs684 h_mem_hyp_1720)
    have hdmem : d ∈ Q ^ (γ + 1) := by
      have : d ∈ Ideal.span {d} := Ideal.mem_span_singleton_self d
      rw [has_deriv_eq_lem_62] at this
      have h1 : d ∈ Q ^ δ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have h_diff_hyp_86 : z * d ∈ Ideal.span {c} * Q := by
      have e : Ideal.span {c} * Q = CoreArithmeticNs684 * Q ^ (γ + 1) := by rw [norm_le_lem_26]; ring
      rw [e]
      exact Ideal.mul_mem_mul hzJ hdmem
    obtain ⟨s, h_le_hyp_532, hs⟩ := Ideal.mem_span_singleton_mul.mp h_diff_hyp_86
    exact ⟨z, h_step_hyp_31988, s, Or.inr ⟨hs.symm, h_le_hyp_532⟩⟩

theorem matrix_linear_le_of_ideal_val_lem {L S : Type} [Field L] [CommRing S] [IsDedekindDomain S]
    [Algebra S L] [IsFractionRing S L] (O P : ValuationSubring L) (Q : Ideal S) [Q.IsMaximal]
    (hO : ∀ s : S, algebraMap S L s ∈ O) (hP : ∀ s : S, algebraMap S L s ∈ P)
    (h_step_hyp_61046 : ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1)
    (hQP : ∀ s, s ∈ Q ↔ P.valuation (algebraMap S L s) < 1) : O ≤ P := by
  intro x hx
  by_contra hxP
  have hx0 : x ≠ 0 := fun h => hxP (h ▸ P.zero_mem)
  have h_step_hyp_56252 : P.valuation x⁻¹ < 1 := by
    have hle : P.valuation x⁻¹ ≤ 1 :=
      (P.valuation_le_one_iff _).mpr ((P.mem_or_inv_mem x).resolve_left hxP)
    refine lt_of_le_of_ne hle fun h => hxP ((P.valuation_le_one_iff x).mp ?_)
    rw [map_inv₀, inv_eq_one] at h
    exact h.le
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective S x⁻¹
  have core_arithmetic_exists_lem_828 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have h_le_hyp_5720 : algebraMap S L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have h_le_hyp_10988 : algebraMap S L c ≠ 0 := by
    intro h
    rw [h, zero_div] at hcd
    exact hx0 (inv_eq_zero.mp hcd.symm)
  have hc0 : c ≠ 0 := fun h => h_le_hyp_10988 (by rw [h, map_zero])
  obtain ⟨z, h_step_hyp_31988, s, hs⟩ := matrix_linear_exists_of_ideal_lem_4 Q c d hc0 core_arithmetic_exists_lem_828
  have h_mem_hyp_2126 : O.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (hO z)) (not_lt.mp fun h => h_step_hyp_31988 ((h_step_hyp_61046 z).mpr h))
  have h_step_hyp_8818 : P.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((P.valuation_le_one_iff _).mpr (hP z)) (not_lt.mp fun h => h_step_hyp_31988 ((hQP z).mpr h))
  have h_log_hyp_186 : algebraMap S L z ≠ 0 := fun h => by rw [h, map_zero] at h_mem_hyp_2126; exact zero_ne_one h_mem_hyp_2126
  rcases hs with hs | ⟨hs, h_le_hyp_532⟩
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hs' : algebraMap S L s = algebraMap S L z * x⁻¹ := by
      rw [← hcd, mul_div_assoc', eq_div_iff h_le_hyp_5720]
      linear_combination -hm
    have hsP : P.valuation (algebraMap S L s) < 1 := by
      rw [hs', map_mul, h_step_hyp_8818, one_mul]
      exact h_step_hyp_56252
    have h_eq_hyp_2826 := (h_step_hyp_61046 s).mp ((hQP s).mpr hsP)
    have h_mem_hyp_2612 : O.valuation x⁻¹ < 1 := by
      have e : x⁻¹ = algebraMap S L s * (algebraMap S L z)⁻¹ := by
        rw [hs']
        field_simp
      rw [e, map_mul, map_inv₀, h_mem_hyp_2126, inv_one, mul_one]
      exact h_eq_hyp_2826
    have h_eq_hyp_5250 : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
    have hlt : O.valuation x * O.valuation x⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h_eq_hyp_5250) h_mem_hyp_2612
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at hlt
    exact lt_irrefl _ hlt
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hx' : x = algebraMap S L s * (algebraMap S L z)⁻¹ := by
      have e : x = algebraMap S L d / algebraMap S L c := by rw [← inv_div, hcd, inv_inv]
      rw [e, ← div_eq_mul_inv, div_eq_div_iff h_le_hyp_10988 h_log_hyp_186]
      linear_combination hm
    have h_val_lt_hyp_32 : P.valuation x < 1 := by
      rw [hx', map_mul, map_inv₀, h_step_hyp_8818, inv_one, mul_one]
      exact (hQP s).mp h_le_hyp_532
    exact hxP ((P.valuation_le_one_iff x).mp h_val_lt_hyp_32.le)

theorem matrix_linear_ne_of_val_lem {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : MatrixLinearNs232 k L) (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L) (hπ : MatrixLinearNs1134 P π)
    (n : ℕ) : ∃ u ∈ integralClosure (Algebra.adjoin k {π}) L, P.valuation u = 1 ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → π ∈ O →
        u * (π ^ n)⁻¹ ∈ O := by
  have h_mem_hyp_1110 := hP.1
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hD : ∀ f, f ∈ integralClosure (Algebra.adjoin k {π}) L → ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf O hk val_fld_6744 => (matrix_linear_iff_lem_738 π f).mpr hf O hk val_fld_6744
  have h_ne_zero_hyp_1270 : Transcendental k π := by
    intro halg
    have hmem : π⁻¹ ∈ integralClosure (Algebra.adjoin k {π}) L :=
      halg.inv.isIntegral.tower_top
    have h1 := (P.valuation_le_one_iff _).mpr (hD _ hmem P h_mem_hyp_1110 h_ideal_norm_ideal_eq_hyp_4)
    have h2 : P.valuation π * P.valuation π⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one] at h2
    exact lt_irrefl _ h2
  have : FiniteDimensional k⟮π⟯ L := matrix_linear_finite_lem_22 hC π h_ne_zero_hyp_1270
  have : IsPrincipalIdealRing (Algebra.adjoin k {π}) := by
    have hinj : Function.Injective (Polynomial.aeval (R := k) π) :=
      transcendental_iff_injective.mp h_ne_zero_hyp_1270
    let e := (AlgEquiv.ofInjective (Polynomial.aeval (R := k) π) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k π).symm)
    exact IsPrincipalIdealRing.of_surjective (e : k[X] →+* Algebra.adjoin k {π}) e.surjective
  have : IsDedekindDomain (Algebra.adjoin k {π}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable k⟮π⟯ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k
    ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
    k ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1
    k ({π} : Set L) L
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {π}) L) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {π}) k⟮π⟯ L
  have : IsFractionRing (integralClosure (Algebra.adjoin k {π}) L) L :=
    integralClosure.isFractionRing_of_finite_extension k⟮π⟯ L
  have h_mem_hyp_3486 : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      ∀ s : integralClosure (Algebra.adjoin k {π}) L,
        algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s ∈ O :=
    fun O hk h s => hD s s.2 O hk h
  have h_step_hyp_5392 : π ∈ integralClosure (Algebra.adjoin k {π}) L :=
    (matrix_linear_iff_lem_738 π π).mp (fun O _ h => h)
  let π' : integralClosure (Algebra.adjoin k {π}) L := ⟨π, h_step_hyp_5392⟩
  obtain ⟨IsSumExistsPred156, h_step_hyp_43576, hQP⟩ := ideal_prime_val_iff_lem P (h_mem_hyp_3486 P h_mem_hyp_1110 h_ideal_norm_ideal_eq_hyp_4)
  have h_mem_hyp_2190 : π' ∈ IsSumExistsPred156 := (hQP π').mpr hπ.2.1
  have h_ne_zero_hyp_2018 : π' ≠ 0 := fun h => hπ.1 (congrArg Subtype.val h)
  have h_step_hyp_41344 : IsSumExistsPred156.IsMaximal := h_step_hyp_43576.isMaximal (fun h => h_ne_zero_hyp_2018 (by
    rw [h] at h_mem_hyp_2190
    exact (Submodule.mem_bot _).mp h_mem_hyp_2190))
  have hI : Ideal.span {π' ^ n} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ h_ne_zero_hyp_2018
  obtain ⟨J, matrix_eq_zero_lem_168, hIJ⟩ := Ideal.eq_prime_pow_mul_coprime hI IsSumExistsPred156
  generalize Multiset.count IsSumExistsPred156 _ = a at hIJ
  have h_le_hyp_6572 : ¬ J ≤ IsSumExistsPred156 := fun hle => h_step_hyp_41344.ne_top (by rw [← matrix_eq_zero_lem_168, sup_eq_left.mpr hle])
  obtain ⟨u, h_mem_hyp_2420, h_step_hyp_36160⟩ := SetLike.not_le_iff_exists.mp h_le_hyp_6572
  refine ⟨(u : L), u.2, ?_, ?_⟩
  · exact le_antisymm ((P.valuation_le_one_iff _).mpr (h_mem_hyp_3486 P h_mem_hyp_1110 h_ideal_norm_ideal_eq_hyp_4 u))
      (not_lt.mp fun h => h_step_hyp_36160 ((hQP u).mpr h))
  · intro O h_step_hyp_2238 h_scheme_hyp_26 val_fld_6744
    obtain ⟨h_le_hyp_14432, h_step_hyp_20694, h_step_hyp_61046⟩ := ideal_prime_val_iff_lem O (h_mem_hyp_3486 O h_step_hyp_2238 val_fld_6744)
    have coeff_ne_zero_of_val_lem : ¬ IsSumExistsPred156 ^ a ≤ h_le_hyp_14432 := by
      intro hle
      have h1 : IsSumExistsPred156 ≤ h_le_hyp_14432 := h_step_hyp_20694.le_of_pow_le hle
      have h2 : h_le_hyp_14432 ≠ ⊤ := fun h => by
        have h_eq_hyp_8490 := (h_step_hyp_61046 1).mp (h ▸ Submodule.mem_top)
        rw [map_one, map_one] at h_eq_hyp_8490
        exact lt_irrefl _ h_eq_hyp_8490
      have h3 : IsSumExistsPred156 = h_le_hyp_14432 := h_step_hyp_41344.eq_of_le h2 h1
      have h_iff_hyp : ∀ s, s ∈ IsSumExistsPred156 ↔
          O.valuation (algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s) < 1 := by
        rw [h3]
        exact h_step_hyp_61046
      exact h_scheme_hyp_26 (le_antisymm
        (matrix_linear_le_of_ideal_val_lem O P IsSumExistsPred156 (h_mem_hyp_3486 O h_step_hyp_2238 val_fld_6744) (h_mem_hyp_3486 P h_mem_hyp_1110 h_ideal_norm_ideal_eq_hyp_4) h_iff_hyp hQP)
        (matrix_linear_le_of_ideal_val_lem P O IsSumExistsPred156 (h_mem_hyp_3486 P h_mem_hyp_1110 h_ideal_norm_ideal_eq_hyp_4) (h_mem_hyp_3486 O h_step_hyp_2238 val_fld_6744) hQP h_iff_hyp))
    obtain ⟨q, hqa, h_step_hyp_4534⟩ := SetLike.not_le_iff_exists.mp coeff_ne_zero_of_val_lem
    have h_mem_hyp_3092 : u * q ∈ Ideal.span {π' ^ n} := by
      rw [hIJ, mul_comm]
      exact Ideal.mul_mem_mul h_mem_hyp_2420 hqa
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h_mem_hyp_3092
    have polynomial_rings_eq_lem_774 : O.valuation (q : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (h_mem_hyp_3486 O h_step_hyp_2238 val_fld_6744 q))
        (not_lt.mp fun h => h_step_hyp_4534 ((h_step_hyp_61046 q).mpr h))
    have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := fun h => by rw [h, map_zero] at polynomial_rings_eq_lem_774; exact zero_ne_one polynomial_rings_eq_lem_774
    have hs' : (s : L) * π ^ n = (u : L) * (q : L) := by
      have h := congrArg Subtype.val hs
      simpa using h
    have heq : (u : L) * (π ^ n)⁻¹ = (s : L) * (q : L)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hπ.1) polynomial_rings_eq_lem_1442]
      linear_combination -hs'
    rw [heq]
    apply (O.valuation_le_one_iff _).mp
    rw [map_mul, map_inv₀, polynomial_rings_eq_lem_774, inv_one, mul_one]
    exact (O.valuation_le_one_iff _).mpr (h_mem_hyp_3486 O h_step_hyp_2238 val_fld_6744 s)

theorem matrix_linear_mem_of_val_lem_2 {L : Type} [Field L] {P : ValuationSubring L} {π : L}
    (hπ : MatrixLinearNs1134 P π) {x : L} (hx : P.valuation x < 1) : x * π⁻¹ ∈ P := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨m, hm⟩ := hπ.2.2 x hx0
  rcases m with j | j
  · exfalso
    have h1 : P.valuation (π ^ j) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' hπ.2.1.le j
    have h2 : P.valuation (x * π ^ (Int.ofNat j)) < 1 := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hx
    rw [hm] at h2
    exact lt_irrefl _ h2
  · have nat_deg_lt_fld_2 : π ≠ 0 := hπ.1
    have e : x * π⁻¹ = (x * π ^ Int.negSucc j) * π ^ j := by
      rw [zpow_negSucc]
      field_simp
      ring
    rw [e]
    refine P.mul_mem _ _ ?_ (P.pow_mem ?_ j)
    · exact (P.valuation_le_one_iff _).mp hm.le
    · exact (P.valuation_le_one_iff _).mp hπ.2.1.le

theorem matrix_linear_iff_lem_520 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} (hP : ∀ c : k, algebraMap k L c ∈ P) (π : L) (n : ℕ) (f : L) :
    f ∈ submoduleDef_18 k P π n ↔ (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P →
      f ∈ O) ∧ f * π ^ n ∈ P := by
  constructor
  · intro hf
    refine ⟨fun O hO h_scheme_hyp_26 => ?_, ?_⟩
    · have := hf O hO
      rwa [ite_eq_right h_scheme_hyp_26, mul_one] at this
    · have := hf P hP
      rwa [ite_eq_left rfl] at this
  · rintro ⟨h1, h2⟩ O hO
    by_cases h_scheme_hyp_26 : O = P
    · subst h_scheme_hyp_26
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right h_scheme_hyp_26, mul_one]
      exact h1 O hO h_scheme_hyp_26

theorem matrix_linear_le_lem_432 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : MatrixLinearNs232 k L)
    (P : ValuationSubring L) (π : L) : submoduleDef_18 k P π 0 ≤ k ∙ (1 : L) := by
  intro f hf
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3658 hC f (fun O hO => by
    have := hf O hO
    simpa using this)
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

theorem matrix_linear_le_lem_858 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L) (hπ : MatrixLinearNs1134 P π) (n : ℕ) :
    ∃ f₀ : L, submoduleDef_18 k P π (n + 1) ≤ submoduleDef_18 k P π n ⊔ k ∙ f₀ := by
  by_cases h : ∃ f₀ ∈ submoduleDef_18 k P π (n + 1), f₀ ∉ submoduleDef_18 k P π n
  swap
  · push Not at h
    exact ⟨0, fun g hg => Submodule.mem_sup_left (h g hg)⟩
  obtain ⟨f₀, hf₀, hf₀'⟩ := h
  refine ⟨f₀, fun g hg => ?_⟩
  have nat_deg_lt_fld_2 : π ≠ 0 := hπ.1
  rw [matrix_linear_iff_lem_520 hP.1] at hf₀ hf₀' hg
  have hn : f₀ * π ^ n ∉ P := fun h => hf₀' ⟨hf₀.1, h⟩
  set u := f₀ * π ^ (n + 1) with hu
  have hvu : P.valuation u = 1 := by
    rcases lt_or_eq_of_le ((P.valuation_le_one_iff _).mpr hf₀.2) with hlt | heq
    · exfalso
      apply hn
      have := matrix_linear_mem_of_val_lem_2 hπ hlt
      convert this using 1
      rw [hu]
      field_simp
      ring
    · exact heq
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact zero_ne_one hvu
  have core_arithmetic_eq_zero_lem_46 : f₀ ≠ 0 := by
    intro h0
    apply hu0
    rw [hu, h0, zero_mul]
  have hy : g * π ^ (n + 1) * u⁻¹ ∈ P := by
    rw [← P.valuation_le_one_iff, map_mul, map_inv₀, hvu, inv_one, mul_one,
      P.valuation_le_one_iff]
    exact hg.2
  obtain ⟨c, hc⟩ := hP.2 _ hy
  have hmem : g - c • f₀ ∈ submoduleDef_18 k P π n := by
    rw [matrix_linear_iff_lem_520 hP.1]
    refine ⟨fun O hO h_scheme_hyp_26 => ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact O.sub_mem (hg.1 O hO h_scheme_hyp_26) (O.mul_mem _ _ (hO c) (hf₀.1 O hO h_scheme_hyp_26))
    · have e1 : (g - c • f₀) * π ^ (n + 1) =
          (g * π ^ (n + 1) * u⁻¹ - algebraMap k L c) * u := by
        rw [Algebra.smul_def]
        field_simp
        ring
      have hlt : P.valuation ((g - c • f₀) * π ^ (n + 1)) < 1 := by
        rw [e1, map_mul, hvu, mul_one]
        exact hc
      have := matrix_linear_mem_of_val_lem_2 hπ hlt
      convert this using 1
      field_simp
      ring
  have : g = (g - c • f₀) + c • f₀ := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f₀))

theorem finrank_le_lem_292 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : MatrixLinearNs232 k L)
    (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L) (hπ : MatrixLinearNs1134 P π) :
    finrank k (submoduleDef_18 k P π 0) ≤ 1 ∧ ∀ n : ℕ, FiniteDimensional k (submoduleDef_18 k P π n) ∧
      finrank k (submoduleDef_18 k P π (n + 1)) ≤ finrank k (submoduleDef_18 k P π n) + 1 := by
  have hfin : ∀ n : ℕ, FiniteDimensional k (submoduleDef_18 k P π n) := by
    intro n
    induction n with
    | zero => exact Submodule.finiteDimensional_of_le (matrix_linear_le_lem_432 hC P π)
    | succ n ih =>
      obtain ⟨f₀, hf₀⟩ := matrix_linear_le_lem_858 P hP π hπ n
      have := Submodule.finiteDimensional_sup (submoduleDef_18 k P π n) (k ∙ f₀)
      exact Submodule.finiteDimensional_of_le hf₀
  refine ⟨?_, fun n => ⟨hfin n, ?_⟩⟩
  · calc finrank k (submoduleDef_18 k P π 0) ≤ finrank k (k ∙ (1 : L)) :=
          Submodule.finrank_mono (matrix_linear_le_lem_432 hC P π)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := k) ({(1 : L)} : Set L)
          simpa using this
  · obtain ⟨f₀, hf₀⟩ := matrix_linear_le_lem_858 P hP π hπ n
    have := hfin n
    have := Submodule.finiteDimensional_sup (submoduleDef_18 k P π n) (k ∙ f₀)
    calc finrank k (submoduleDef_18 k P π (n + 1)) ≤ finrank k ↥(submoduleDef_18 k P π n ⊔ k ∙ f₀) :=
          Submodule.finrank_mono hf₀
      _ ≤ finrank k (submoduleDef_18 k P π n) + finrank k (k ∙ f₀) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank k (submoduleDef_18 k P π n) + 1 := by
          have := finrank_span_le_card (R := k) ({f₀} : Set L)
          simp at this
          omega

theorem matrix_linear_prop_lem_2068 {L : Type} [Field L] (P : ValuationSubring L) (π : L)
    (hπ : MatrixLinearNs1134 P π) : π⁻¹ ∉ P := by
  intro h
  have h1 : P.valuation π⁻¹ ≤ 1 := (P.valuation_le_one_iff _).mpr h
  have h2 : P.valuation π * P.valuation π⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one]
  have h3 : P.valuation π * P.valuation π⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
  exact (ne_of_lt h3) h2

theorem sum_eq_zero_lem_88 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) (π : L) (h_ideal_norm_ideal_eq_hyp_4 : π ∈ P)
    (hπi : π⁻¹ ∉ P) : ∀ (m : ℕ) (b : ℕ → k),
      (∑ i ∈ Finset.range m, algebraMap k L (b i) * π ^ i) * (π ^ m)⁻¹ ∈ P →
        ∀ i < m, b i = 0 := by
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    exact hπi (by simp)
  intro m
  induction m with
  | zero => intro b _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro b hb
    rw [Finset.sum_range_succ'] at hb
    have hY : ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ (i + 1) =
        π * ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hY] at hb
    set Y := ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i with h_step_hyp_54166
    set X := (π * Y + algebraMap k L (b 0) * π ^ 0) * (π ^ (m + 1))⁻¹ with h_step_hyp_53260
    have h_step_hyp_31808 : Y ∈ P :=
      P.sum_mem fun i _ => P.mul_mem _ _ (hk _) (P.pow_mem h_ideal_norm_ideal_eq_hyp_4 i)
    have hXe : algebraMap k L (b 0) = π * (X * π ^ m - Y) := by
      rw [h_step_hyp_53260]
      field_simp
      ring
    have polynomial_rings_eq_lem_496 : b 0 = 0 := by
      by_contra h0
      apply hπi
      have hc : algebraMap k L (b 0) ≠ 0 := (map_ne_zero (algebraMap k L)).mpr h0
      have IsConvexMeasureExistsPred82 : X * π ^ m - Y ≠ 0 := by
        intro IsConvexMeasureExistsPred82
        rw [IsConvexMeasureExistsPred82, mul_zero] at hXe
        exact hc hXe
      have e : π⁻¹ = algebraMap k L (b 0)⁻¹ * (X * π ^ m - Y) := by
        rw [map_inv₀, hXe, mul_inv, mul_assoc, inv_mul_cancel₀ IsConvexMeasureExistsPred82, mul_one]
      rw [e]
      exact P.mul_mem _ _ (hk _) (P.sub_mem (P.mul_mem _ _ hb (P.pow_mem h_ideal_norm_ideal_eq_hyp_4 m)) h_step_hyp_31808)
    have hb' : Y * (π ^ m)⁻¹ ∈ P := by
      have e : Y * (π ^ m)⁻¹ = X := by
        rw [h_step_hyp_53260, polynomial_rings_eq_lem_496, map_zero, zero_mul, add_zero, pow_succ]
        field_simp
      rw [e]
      exact hb
    intro i hi
    cases i with
    | zero => exact polynomial_rings_eq_lem_496
    | succ i => exact ih (fun j => b (j + 1)) hb' i (by omega)

theorem matrix_linear_mem_of_submodule_lem_16 {k L : Type} [Field k] [Field L] [Algebra k L] (π : L) (m : ℕ) :
    ∃ V : Submodule k L, ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O :=
  ⟨{ carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O}
     add_mem' := by
       intro a b ha hb O hO
       simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
     zero_mem' := by
       intro O _
       simp
     smul_mem' := by
       intro c f hf O hO
       simp only [Algebra.smul_def, mul_assoc]
       exact O.mul_mem _ _ (hO c) (hf O hO) }, fun _ => Iff.rfl⟩

theorem finrank_le_of_submodule_lem_24 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : MatrixLinearNs232 k L) (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L)
    (hπ : MatrixLinearNs1134 P π) (matrix_linear_mem_lem_1702 : Transcendental k π) (n : ℕ) (V : Submodule k L)
    (hV : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ n) ∈ O)
    (hfin : FiniteDimensional k V) :
    finrank k V + n ≤ finrank k (submoduleDef_18 k P π n) + n * finrank k⟮π⟯ L := by
  have := hfin
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := matrix_linear_prop_lem_2068 P π hπ
  have h_iff_hyp_16 : ∀ f : L, (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      f ∈ O) → f ∈ integralClosure (Algebra.adjoin k {π}) L :=
    fun f h => (matrix_linear_iff_lem_738 π f).mp h
  have h_mem_hyp_3524 : ∀ f ∈ integralClosure (Algebra.adjoin k {π}) L, ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf => (matrix_linear_iff_lem_738 π f).mpr hf
  have h_step_hyp_53104 : submoduleDef_18 k P π n ≤ V := by
    intro f hf
    rw [hV]
    intro O hO
    have h1 : f * (if O = P then π ^ n else 1) ∈ O := hf O hO
    by_cases h_scheme_hyp_26 : O = P
    · rw [if_pos h_scheme_hyp_26] at h1
      rwa [if_neg (h_scheme_hyp_26 ▸ hπi)]
    · rw [if_neg h_scheme_hyp_26, mul_one] at h1
      split_ifs with h
      · rwa [mul_one]
      · exact O.mul_mem _ _ h1 (O.pow_mem ((O.mem_or_inv_mem π).resolve_right h) n)
  have : FiniteDimensional k (submoduleDef_18 k P π n) := Submodule.finiteDimensional_of_le h_step_hyp_53104
  set W : Submodule k V := (submoduleDef_18 k P π n).comap V.subtype with h_eq_hyp_5796
  have h1 : finrank k (V ⧸ W) + finrank k W = finrank k V :=
    Submodule.finrank_quotient_add_finrank W
  have h2 : finrank k W = finrank k (submoduleDef_18 k P π n) :=
    (Submodule.comapSubtypeEquivOfLe h_step_hyp_53104).finrank_eq
  set r := finrank k (V ⧸ W) with hr
  let sumProdDef_16 := Module.finBasis k (V ⧸ W)
  choose v core_arithmetic_eq_lem_15176 using fun j => Submodule.Quotient.mk_surjective W (sumProdDef_16 j)
  have h_eq_hyp_6332 : ∀ a : Fin r → k, (∑ j, a j • (v j : L)) ∈ submoduleDef_18 k P π n → a = 0 := by
    intro a ha
    have hmem : (∑ j, a j • v j) ∈ W := by
      rw [h_eq_hyp_5796, Submodule.mem_comap]
      simpa using ha
    have h0 : W.mkQ (∑ j, a j • v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [map_sum] at h0
    simp only [map_smul, Submodule.mkQ_apply, core_arithmetic_eq_lem_15176] at h0
    funext j
    exact Fintype.linearIndependent_iff.mp sumProdDef_16.linearIndependent a h0 j
  obtain ⟨u, h_step_hyp_39884, hu1, h_mem_hyp_922⟩ := matrix_linear_ne_of_val_lem hC P hP π hπ n
  let s : Fin (r + n) → L := Fin.append (fun j : Fin r => π ^ n * (v j : L))
    (fun i : Fin n => π ^ (i : ℕ) * u)
  have hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {π}) L := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [s, Fin.append_left]
      apply h_iff_hyp_16
      intro O hO val_fld_6744
      have := (hV _).mp (v j).2 O hO
      split_ifs at this with h
      · exact O.mul_mem _ _ (O.pow_mem val_fld_6744 n) (by simpa using this)
      · rwa [mul_comm]
    | right i =>
      simp only [s, Fin.append_right]
      apply h_iff_hyp_16
      intro O hO val_fld_6744
      exact O.mul_mem _ _ (O.pow_mem val_fld_6744 _) (h_mem_hyp_3524 u h_step_hyp_39884 O hO val_fld_6744)
  have hind : ∀ c : Fin (r + n) → k, (∑ i, c i • s i) * (π ^ n)⁻¹ ∈
      integralClosure (Algebra.adjoin k {π}) L → c = 0 := by
    intro c hc
    set w : L := ∑ j, c (Fin.castAdd n j) • (v j : L) with hw
    let matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ → k := fun i => if h : i < n then c (Fin.natAdd r ⟨i, h⟩) else 0
    set B : L := ∑ i ∈ Finset.range n, algebraMap k L (matrix_det_ne_zero_of_lin_indep_lem_4 i) * π ^ i with hB
    have hsum : ∑ i, c i • s i = π ^ n * w + B * u := by
      rw [Fin.sum_univ_add]
      simp only [s, Fin.append_left, Fin.append_right]
      congr 1
      · rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      · rw [hB, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [matrix_det_ne_zero_of_lin_indep_lem_4, i.isLt, dif_pos, Fin.eta, Algebra.smul_def]
        ring
    rw [hsum] at hc
    set T := (π ^ n * w + B * u) * (π ^ n)⁻¹ with hT
    have h_step_hyp_24344 := h_mem_hyp_3524 T hc
    have h_eq_hyp_8564 : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → B ∈ O :=
      fun O hO val_fld_6744 => O.sum_mem fun i _ => O.mul_mem _ _ (hO _) (O.pow_mem val_fld_6744 i)
    have hwV : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (v j).2
    have h_finrank_le_hyp_36 : w ∈ submoduleDef_18 k P π n := by
      intro O hO
      by_cases h_scheme_hyp_26 : O = P
      · rw [if_pos h_scheme_hyp_26]
        have val_fld_6744 : π ∈ O := h_scheme_hyp_26 ▸ h_ideal_norm_ideal_eq_hyp_4
        have e : w * π ^ n = T * π ^ n - B * u := by
          rw [hT]
          field_simp [hπ.1]
          ring
        rw [e]
        exact O.sub_mem (O.mul_mem _ _ (h_step_hyp_24344 O hO val_fld_6744) (O.pow_mem val_fld_6744 n))
          (O.mul_mem _ _ (h_eq_hyp_8564 O hO val_fld_6744) (h_mem_hyp_3524 u h_step_hyp_39884 O hO val_fld_6744))
      · rw [if_neg h_scheme_hyp_26, mul_one]
        by_cases h : π⁻¹ ∈ O
        · have := (hV w).mp hwV O hO
          rwa [if_pos h, mul_one] at this
        · have val_fld_6744 : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
          have e : w = T - B * (u * (π ^ n)⁻¹) := by
            rw [hT]
            field_simp [hπ.1]
            ring
          rw [e]
          exact O.sub_mem (h_step_hyp_24344 O hO val_fld_6744) (O.mul_mem _ _ (h_eq_hyp_8564 O hO val_fld_6744) (h_mem_hyp_922 O hO h_scheme_hyp_26 val_fld_6744))
    have ha : (fun j => c (Fin.castAdd n j)) = 0 := h_eq_hyp_6332 _ h_finrank_le_hyp_36
    have hca : ∀ j, c (Fin.castAdd n j) = 0 := fun j => congrFun ha j
    have hw0 : w = 0 := by
      rw [hw]
      simp [hca]
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have hui : u⁻¹ ∈ P := by
      rw [← P.valuation_le_one_iff, map_inv₀, hu1, inv_one]
    have h_step_hyp_40716 : B * (π ^ n)⁻¹ ∈ P := by
      have e : B * (π ^ n)⁻¹ = T * u⁻¹ := by
        rw [hT, hw0, mul_zero, zero_add, mul_right_comm, mul_inv_cancel_right₀ hu0]
      rw [e]
      exact P.mul_mem _ _ (h_step_hyp_24344 P hP.1 h_ideal_norm_ideal_eq_hyp_4) hui
    have h_ne_zero_hyp_1932 := sum_eq_zero_lem_88 P hP.1 π h_ideal_norm_ideal_eq_hyp_4 hπi n matrix_det_ne_zero_of_lin_indep_lem_4 h_step_hyp_40716
    funext i
    induction i using Fin.addCases with
    | left j => exact hca j
    | right i =>
      have := h_ne_zero_hyp_1932 i i.isLt
      simp only [matrix_det_ne_zero_of_lin_indep_lem_4, dif_pos i.isLt, Fin.eta] at this
      exact this
  have hE := finrank_le_of_sum_lem_4 hC π matrix_linear_mem_lem_1702 n (r + n) s hs hind
  generalize n * finrank k⟮π⟯ L = D at hE ⊢
  omega

theorem finrank_le_lem_124 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : IsMatrixMatrixEqPred) (hC : MatrixLinearNs232 k L) (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L)
    (hπ : MatrixLinearNs1134 P π) (n : ℕ) : n + 1 ≤ finrank k (submoduleDef_18 k P π n) + genus k L := by
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := matrix_linear_prop_lem_2068 P π hπ
  have matrix_linear_mem_lem_1702 : Transcendental k π := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 π halg
    apply hπi
    rw [← hc, ← map_inv₀]
    exact hP.1 _
  have h_step_hyp_2966 : Transcendental k π⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 _ halg
    exact hπi (hc ▸ hP.1 c)
  have hadj : k⟮π⁻¹⟯ = k⟮π⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k π)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k π⁻¹)
  have : FiniteDimensional k⟮π⟯ L := matrix_linear_finite_lem_22 hC π matrix_linear_mem_lem_1702
  have hd : 0 < finrank k⟮π⟯ L := Module.finrank_pos
  obtain ⟨n₀, hn₀⟩ := hR k L hC π⁻¹ h_step_hyp_2966
  have key : ∀ m, n₀ ≤ m → m + 1 ≤ finrank k (submoduleDef_18 k P π m) + genus k L := by
    intro m hm
    obtain ⟨V, hV⟩ := matrix_linear_mem_of_submodule_lem_16 (k := k) π m
    have hiff : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ m ∈ O) := by
      intro f
      rw [hV]
      refine forall_congr' fun O => forall_congr' fun _ => ?_
      by_cases h : π⁻¹ ∈ O
      · simp [h]
      · have val_fld_6744 : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
        have e : f / π⁻¹ ^ m = f * π ^ m := by rw [inv_pow, div_inv_eq_mul]
        rw [if_neg h, e]
        constructor
        · exact fun hf => Or.inr ⟨h, hf⟩
        · rintro (hf | ⟨_, hf⟩)
          · exact O.mul_mem _ _ hf (O.pow_mem val_fld_6744 m)
          · exact hf
    have h_le_hyp_14146 := hn₀ m hm V hiff
    rw [hadj] at h_le_hyp_14146
    have h_finrank_le_hyp_74 : m ≤ m * finrank k⟮π⟯ L := Nat.le_mul_of_pos_right m hd
    by_cases hfin : FiniteDimensional k V
    · have hc := finrank_le_of_submodule_lem_24 hC P hP π hπ matrix_linear_mem_lem_1702 m V hV hfin
      generalize m * finrank k⟮π⟯ L = D at h_le_hyp_14146 hc h_finrank_le_hyp_74
      omega
    · rw [Module.finrank_of_not_finite hfin] at h_le_hyp_14146
      generalize m * finrank k⟮π⟯ L = D at h_le_hyp_14146 h_finrank_le_hyp_74
      omega
  obtain ⟨_, hG⟩ := finrank_le_lem_292 hC P hP π hπ
  have h_step_hyp_8128 : ∀ j, finrank k (submoduleDef_18 k P π (n + j)) ≤ finrank k (submoduleDef_18 k P π n) + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hG (n + j)).2
      show finrank k (submoduleDef_18 k P π (n + j + 1)) ≤ finrank k (submoduleDef_18 k P π n) + (j + 1)
      omega
  have h1 := key (n + n₀) (by omega)
  have h2 := h_step_hyp_8128 n₀
  omega

theorem matrix_linear_ne_of_val_lem_2 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L) (hπ : MatrixLinearNs1134 P π) (n : ℕ) (f : L)
    (hf : f ∈ submoduleDef_18 k P π (n + 1)) (hf' : f ∉ submoduleDef_18 k P π n) :
    P.valuation (f * π ^ (n + 1)) = 1 ∧ f ∉ P ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
    intro O h_step_hyp_61662 coeff_ne_zero_of_val_lem
    have h := hf O h_step_hyp_61662
    rwa [if_neg coeff_ne_zero_of_val_lem, mul_one] at h
  have h_mem_hyp_3346 : f * π ^ n ∉ P := by
    intro h
    apply hf'
    intro O h_step_hyp_61662
    by_cases h_scheme_hyp_26 : O = P
    · subst O
      rwa [if_pos rfl]
    · rw [if_neg h_scheme_hyp_26, mul_one]
      exact hO O h_step_hyp_61662 h_scheme_hyp_26
  have h_eq_hyp_1940 : f * π ^ (n + 1) ∈ P := by
    have h := hf P hP.1
    rwa [if_pos rfl] at h
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have hfP : f ∉ P := fun h => h_mem_hyp_3346 (P.mul_mem _ _ h (P.pow_mem h_ideal_norm_ideal_eq_hyp_4 n))
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  refine ⟨?_, hfP, hO⟩
  obtain ⟨N, hN⟩ := hπ.2.2 f core_arithmetic_eq_zero_lem_46
  have h_le_hyp_8336 : 0 < P.valuation π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hπ.1
  have h_coeff_hyp_50 : P.valuation π < 1 := hπ.2.1
  have core_arithmetic_eq_lem_15176 : P.valuation f * P.valuation π ^ N = 1 := by
    rw [← map_zpow₀, ← map_mul]
    exact hN
  have hvf : P.valuation f = P.valuation π ^ (-N) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left core_arithmetic_eq_lem_15176
  have h1 : ¬ (P.valuation π ^ (-N + (n : ℤ)) ≤ 1) := by
    rw [zpow_add₀ h_le_hyp_8336.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact h_mem_hyp_3346
  have h2 : P.valuation π ^ (-N + ((n + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_add₀ h_le_hyp_8336.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact h_eq_hyp_1940
  rw [zpow_le_one_iff_right_of_lt_one₀ h_le_hyp_8336 h_coeff_hyp_50] at h1 h2
  have hN1 : N = ((n + 1 : ℕ) : ℤ) := by push_cast at h2 ⊢; omega
  rw [map_mul, map_pow, hvf, ← zpow_natCast, ← zpow_add₀ h_le_hyp_8336.ne', hN1, neg_add_cancel, zpow_zero]

theorem matrix_linear_mem_lem_1408 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L) (hπ : MatrixLinearNs1134 P π) (n : ℕ) (f : L)
    (hf : f ∈ submoduleDef_18 k P π (n + 1)) (hf' : f ∉ submoduleDef_18 k P π n) (m : ℕ) (g : L) :
    g ∈ submoduleDef_18 k P π (m * (n + 1)) ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      g ∈ O ∨ (f ∉ O ∧ g / f ^ m ∈ O) := by
  obtain ⟨hu, hfP, hO⟩ := matrix_linear_ne_of_val_lem_2 P hP π hπ n f hf hf'
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  have key : g / f ^ m ∈ P ↔ g * π ^ (m * (n + 1)) ∈ P := by
    rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff]
    have e : g * π ^ (m * (n + 1)) = g / f ^ m * (f * π ^ (n + 1)) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) m, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ core_arithmetic_eq_zero_lem_46)]
    rw [e, map_mul, map_pow, hu, one_pow, mul_one]
  constructor
  · intro hg O h_step_hyp_61662
    by_cases h_scheme_hyp_26 : O = P
    · subst O
      have h := hg P h_step_hyp_61662
      rw [if_pos rfl] at h
      exact Or.inr ⟨hfP, key.2 h⟩
    · have h := hg O h_step_hyp_61662
      rw [if_neg h_scheme_hyp_26, mul_one] at h
      exact Or.inl h
  · intro hg O h_step_hyp_61662
    by_cases h_scheme_hyp_26 : O = P
    · subst O
      rw [if_pos rfl]
      rcases hg P h_step_hyp_61662 with h | ⟨_, h⟩
      · exact P.mul_mem _ _ h (P.pow_mem h_ideal_norm_ideal_eq_hyp_4 _)
      · exact key.1 h
    · rw [if_neg h_scheme_hyp_26, mul_one]
      rcases hg O h_step_hyp_61662 with h | ⟨h1, _⟩
      · exact h
      · exact absurd (hO O h_step_hyp_61662 h_scheme_hyp_26) h1

theorem finrank_eq_lem_218 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : IsMatrixMatrixEqPred) (hC : MatrixLinearNs232 k L) (P : ValuationSubring L) (hP : P ∈ points_2 k L) (π : L)
    (hπ : MatrixLinearNs1134 P π) (n : ℕ) (f : L) (hf : f ∈ submoduleDef_18 k P π (n + 1)) (hf' : f ∉ submoduleDef_18 k P π n) :
    finrank k⟮f⟯ L = n + 1 := by
  obtain ⟨hu, hfP, hO⟩ := matrix_linear_ne_of_val_lem_2 P hP π hπ n f hf hf'
  have hT : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 f halg
    exact hfP (hc ▸ hP.1 c)
  obtain ⟨m₀, hm₀⟩ := hR k L hC f hT
  obtain ⟨h0, core_arithmetic_exists_lem_630⟩ := finrank_le_lem_292 hC P hP π hπ
  have mvpoly_poly_ideal_exists_lem_42 : ∀ N : ℕ, finrank k (submoduleDef_18 k P π N) ≤ N + 1 := by
    intro N
    induction N with
    | zero => simpa using h0
    | succ N ih => have := (core_arithmetic_exists_lem_630 N).2; omega
  have h_le_hyp_14146 := hm₀ (max m₀ (genus k L + 1)) (le_max_left _ _)
    (submoduleDef_18 k P π (max m₀ (genus k L + 1) * (n + 1)))
    (fun g => matrix_linear_mem_lem_1408 P hP π hπ n f hf hf' _ g)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := finrank_le_lem_124 hR hC P hP π hπ (max m₀ (genus k L + 1) * (n + 1))
  have h_eq_hyp_8056 := mvpoly_poly_ideal_exists_lem_42 (max m₀ (genus k L + 1) * (n + 1))
  have ideal_iff_lem_88 : genus k L + 1 ≤ max m₀ (genus k L + 1) := le_max_right _ _
  generalize max m₀ (genus k L + 1) = m at h_le_hyp_14146 polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_8056 ideal_iff_lem_88
  generalize finrank k⟮f⟯ L = d at h_le_hyp_14146 ⊢
  generalize genus k L = g at h_le_hyp_14146 polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_8056 ideal_iff_lem_88
  generalize finrank k (submoduleDef_18 k P π (m * (n + 1))) = r at h_le_hyp_14146 polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_8056
  have hm : 0 < m := by omega
  have ha : m * (n + 1) ≤ m * d := by linarith
  have hb : m * d < m * (n + 1 + 1) := by nlinarith
  have core_arithmetic_eq_lem_3242 : n + 1 ≤ d := Nat.le_of_mul_le_mul_left ha hm
  have has_deriv_eq_lem_62 : d < n + 1 + 1 := Nat.lt_of_mul_lt_mul_left hb
  omega

theorem matrix_linear_mem_lem_1656 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {n : ℕ} {f : L} :
    f ∈ submoduleDef_18 k P π n ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      f * (if O = P then π ^ n else 1) ∈ O := Iff.rfl

theorem matrix_linear_mem_lem_2080 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} : (1 : L) ∈ submoduleDef_18 k P π 0 := by
  rw [matrix_linear_mem_lem_1656]
  intro O _
  split_ifs <;> simp [O.one_mem]

theorem matrix_linear_mem_lem_1890 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {m n : ℕ} {f g : L} (hf : f ∈ submoduleDef_18 k P π m)
    (hg : g ∈ submoduleDef_18 k P π n) : f * g ∈ submoduleDef_18 k P π (m + n) := by
  rw [matrix_linear_mem_lem_1656] at hf hg ⊢
  intro O hO
  have h1 := O.mul_mem _ _ (hf O hO) (hg O hO)
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    convert h1 using 1
    ring
  · simp only [h, ite_false, mul_one] at h1 ⊢
    exact h1

theorem matrix_linear_mem_lem_2084 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : π ∈ P) {m n : ℕ} (hmn : m ≤ n) {f : L}
    (hf : f ∈ submoduleDef_18 k P π m) : f ∈ submoduleDef_18 k P π n := by
  rw [matrix_linear_mem_lem_1656] at hf ⊢
  intro O hO
  have h1 := hf O hO
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    have h2 := mul_mem h1 (pow_mem hπ (n - m))
    convert h2 using 1
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  · simpa only [h, ite_false] using h1

theorem val_mem_lem_30 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : MatrixLinearNs1134 P π) {m : ℕ} {f : L}
    (hf : f ∈ submoduleDef_18 k P π (m + 1)) (hf' : f ∉ submoduleDef_18 k P π m) :
    (∀ c : k, algebraMap k L c ∈ P) ∧ P.valuation (f * π ^ (m + 1)) = 1 := by
  obtain ⟨nat_deg_lt_fld_2, h_step_hyp_15080, hU⟩ := hπ
  rw [matrix_linear_mem_lem_1656] at hf hf'
  push Not at hf'
  obtain ⟨O, hO, h_mem_hyp_1946⟩ := hf'
  have h_scheme_hyp_26 : O = P := by
    by_contra h
    have h1 := hf O hO
    simp only [h, ite_false] at h1 h_mem_hyp_1946
    exact h_mem_hyp_1946 h1
  subst h_scheme_hyp_26
  refine ⟨hO, ?_⟩
  have h_eq_hyp_2444 := hf O hO
  simp only [ite_true] at h_eq_hyp_2444 h_mem_hyp_1946
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at h_mem_hyp_1946
  obtain ⟨e, he⟩ := hU f core_arithmetic_eq_zero_lem_46
  rcases lt_or_ge e ((m : ℤ) + 1) with hlt | IsSumExistsPred28
  · exfalso
    apply h_mem_hyp_1946
    rw [← O.valuation_le_one_iff]
    have h1 : f * π ^ m = f * π ^ e * π ^ ((m : ℤ) - e).toNat := by
      rw [mul_assoc, ← zpow_natCast π ((m : ℤ) - e).toNat, ← zpow_add₀ nat_deg_lt_fld_2,
        ← zpow_natCast π m]
      congr 2
      omega
    rw [h1, Valuation.map_mul, he, one_mul, map_pow]
    exact pow_le_one' h_step_hyp_15080.le _
  · rcases eq_or_lt_of_le IsSumExistsPred28 with heq | hgt
    · have h1 : π ^ e = π ^ (m + 1) := by
        rw [← heq, ← zpow_natCast]
        push_cast
        rfl
      rw [h1] at he
      exact he
    · exfalso
      have h1 : f * π ^ e = f * π ^ (m + 1) * π ^ (e - ((m : ℤ) + 1)).toNat := by
        rw [mul_assoc, ← zpow_natCast π (e - ((m : ℤ) + 1)).toNat, ← zpow_natCast π (m + 1),
          ← zpow_add₀ nat_deg_lt_fld_2]
        congr 2
        omega
      rw [h1, Valuation.map_mul] at he
      have h2 : O.valuation (f * π ^ (m + 1)) ≤ 1 := (O.valuation_le_one_iff _).2 h_eq_hyp_2444
      have h3 : O.valuation (π ^ (e - ((m : ℤ) + 1)).toNat) < 1 := by
        rw [map_pow]
        exact pow_lt_one' h_step_hyp_15080 (by omega)
      have h4 := mul_lt_one_of_lt_of_le h3 h2
      rw [mul_comm, he] at h4
      exact lt_irrefl _ h4

theorem matrix_linear_eq_zero_of_val_lem {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hk : ∀ c : k, algebraMap k L c ∈ P)
    (h_step_hyp_15080 : P.valuation π < 1) {a : k} {t r : L} (ht : P.valuation t = 1) (hr : r ∈ P)
    (h : algebraMap k L a * t + π * r = 0) : a = 0 := by
  by_contra ha
  have hA : P.valuation (algebraMap k L a) = 1 := by
    have hu : IsUnit (⟨algebraMap k L a, hk a⟩ : P) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L a⁻¹, hk a⁻¹⟩, ?_⟩
      ext
      simp [ha]
    exact (P.valuation_eq_one_iff _).1 hu
  have h1 : P.valuation (algebraMap k L a * t) = 1 := by
    rw [Valuation.map_mul, hA, ht, one_mul]
  have h2 : P.valuation (π * r) < 1 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 hr)) h_step_hyp_15080
  have h3 := Valuation.map_add_eq_of_lt_left _ (h2.trans_eq h1.symm)
  rw [h, map_zero, h1] at h3
  exact zero_ne_one h3

theorem matrix_linear_ne_zero_of_finrank_lem {k L : Type} [Field k] [Field L] [Algebra k L] {P : ValuationSubring L}
    (hP : P ∈ points_2 k L) {π : L} (hπ : MatrixLinearNs1134 P π) (h_finite_hyp_162 : FiniteDimensional k (submoduleDef_18 k P π 6))
    (core_arithmetic_eq_lem_23628 : finrank k (submoduleDef_18 k P π 6) ≤ 6) (x y : L) (hx : x ∈ submoduleDef_18 k P π 2) (hx' : x ∉ submoduleDef_18 k P π 1)
    (hy : y ∈ submoduleDef_18 k P π 3) (hy' : y ∉ submoduleDef_18 k P π 2) :
    ∃ a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_148 : k, a0 ≠ 0 ∧
      y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
        algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L polynomial_rings_le_lem_1128 * x +
          algebraMap k L polynomial_rings_exists_lem_148 := by
  obtain ⟨hk, hu⟩ := val_mem_lem_30 hπ (m := 1) hx hx'
  obtain ⟨-, hw⟩ := val_mem_lem_30 hπ (m := 2) hy hy'
  replace hu : P.valuation (x * π ^ 2) = 1 := hu
  replace hw : P.valuation (y * π ^ 3) = 1 := hw
  obtain ⟨nat_deg_lt_fld_2, h_step_hyp_15080, -⟩ := hπ
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P := (P.valuation_le_one_iff _).1 h_step_hyp_15080.le
  have val_fld_2816 : ∀ {n : ℕ} {f : L}, n ≤ 6 → f ∈ submoduleDef_18 k P π n → f ∈ submoduleDef_18 k P π 6 :=
    fun h hf => matrix_linear_mem_lem_2084 h_ideal_norm_ideal_eq_hyp_4 h hf
  let e : Fin 7 → submoduleDef_18 k P π 6 := ![⟨1, val_fld_2816 (by norm_num) matrix_linear_mem_lem_2080⟩,
    ⟨x, val_fld_2816 (by norm_num) hx⟩, ⟨y, val_fld_2816 (by norm_num) hy⟩,
    ⟨x * x, val_fld_2816 (by norm_num) (matrix_linear_mem_lem_1890 hx hx)⟩,
    ⟨x * y, val_fld_2816 (by norm_num) (matrix_linear_mem_lem_1890 hx hy)⟩,
    ⟨x * x * x, val_fld_2816 (by norm_num) (matrix_linear_mem_lem_1890 (matrix_linear_mem_lem_1890 hx hx) hx)⟩,
    ⟨y * y, val_fld_2816 (by norm_num) (matrix_linear_mem_lem_1890 hy hy)⟩]
  have hnot : ¬ LinearIndependent k e := fun hli => by
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have h_ideal_mem_hyp_64 := congrArg Subtype.val hg
  simp only [Fin.sum_univ_seven, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, e,
    Matrix.cons_val, Algebra.smul_def] at h_ideal_mem_hyp_64
  set A := algebraMap k L with h_step_hyp_60346
  have R : A (g 0) + A (g 1) * x + A (g 2) * y + A (g 3) * (x * x) + A (g 4) * (x * y) +
      A (g 5) * (x * x * x) + A (g 6) * (y * y) = 0 := by
    linear_combination h_ideal_mem_hyp_64
  have h_supp_sum_mem_hyp_8 : x * π ^ 2 ∈ P := (P.valuation_le_one_iff _).1 hu.le
  have hwP : y * π ^ 3 ∈ P := (P.valuation_le_one_iff _).1 hw.le
  set matrix_linear_le_lem_1950 := A (g 1) * (x * π ^ 2) + π * (π * A (g 0)) with h_step_hyp_51420
  set matrix_linear_le_lem_238 := A (g 2) * (y * π ^ 3) + π * matrix_linear_le_lem_1950 with h_le_hyp_5428
  set r2 := A (g 3) * (x * π ^ 2) ^ 2 + π * matrix_linear_le_lem_238 with norm_le_lem_480
  set r1 := A (g 4) * ((x * π ^ 2) * (y * π ^ 3)) + π * r2 with hr1
  have val_fld_1812 : matrix_linear_le_lem_1950 ∈ P := add_mem (mul_mem (hk _) h_supp_sum_mem_hyp_8) (mul_mem h_ideal_norm_ideal_eq_hyp_4 (mul_mem h_ideal_norm_ideal_eq_hyp_4 (hk _)))
  have abelian_heights_eq_lem_2914 : matrix_linear_le_lem_238 ∈ P := add_mem (mul_mem (hk _) hwP) (mul_mem h_ideal_norm_ideal_eq_hyp_4 val_fld_1812)
  have log_sum_prod_exists_lem : r2 ∈ P := add_mem (mul_mem (hk _) (pow_mem h_supp_sum_mem_hyp_8 2)) (mul_mem h_ideal_norm_ideal_eq_hyp_4 abelian_heights_eq_lem_2914)
  have m1 : r1 ∈ P := add_mem (mul_mem (hk _) (mul_mem h_supp_sum_mem_hyp_8 hwP)) (mul_mem h_ideal_norm_ideal_eq_hyp_4 log_sum_prod_exists_lem)
  have E : A (g 5) * (x * π ^ 2) ^ 3 + A (g 6) * (y * π ^ 3) ^ 2 + π * r1 = 0 := by
    rw [hr1, norm_le_lem_480, h_le_hyp_5428, h_step_hyp_51420]
    linear_combination π ^ 6 * R
  have hu3 : P.valuation ((x * π ^ 2) ^ 3) = 1 := by rw [map_pow, hu, one_pow]
  have core_arithmetic_exists_lem_718 : P.valuation ((y * π ^ 3) ^ 2) = 1 := by rw [map_pow, hw, one_pow]
  have hu2 : P.valuation ((x * π ^ 2) ^ 2) = 1 := by rw [map_pow, hu, one_pow]
  have huw : P.valuation ((x * π ^ 2) * (y * π ^ 3)) = 1 := by
    rw [Valuation.map_mul, hu, hw, one_mul]
  have h_step_hyp_41612 : ∀ s : L, π * s = 0 → s = 0 := fun s hs =>
    (mul_eq_zero.1 hs).resolve_left nat_deg_lt_fld_2
  have h_le_hyp_344 : g 5 ≠ 0 ∧ g 6 ≠ 0 := by
    by_contra hcon
    have both : g 5 = 0 ∧ g 6 = 0 := by
      rcases not_and_or.1 hcon with h5 | h_ne_zero_hyp_922
      · have h_step_hyp_6076 : g 5 = 0 := not_not.1 h5
        refine ⟨h_step_hyp_6076, matrix_linear_eq_zero_of_val_lem hk h_step_hyp_15080 core_arithmetic_exists_lem_718 m1 ?_⟩
        rw [h_step_hyp_6076, map_zero] at E
        linear_combination E
      · have h_step_hyp_22942 : g 6 = 0 := not_not.1 h_ne_zero_hyp_922
        refine ⟨matrix_linear_eq_zero_of_val_lem hk h_step_hyp_15080 hu3 m1 ?_, h_step_hyp_22942⟩
        rw [h_step_hyp_22942, map_zero] at E
        linear_combination E
    rw [both.1, both.2, map_zero] at E
    have e1 : r1 = 0 := h_step_hyp_41612 _ (by linear_combination E)
    have combinatoricsGraphDef_634 : g 4 = 0 := matrix_linear_eq_zero_of_val_lem hk h_step_hyp_15080 huw log_sum_prod_exists_lem (by rw [← hr1]; exact e1)
    have e2 : r2 = 0 := h_step_hyp_41612 _ (by rw [hr1, combinatoricsGraphDef_634, map_zero] at e1; linear_combination e1)
    have matrix_linear_eq_lem_12938 : g 3 = 0 := matrix_linear_eq_zero_of_val_lem hk h_step_hyp_15080 hu2 abelian_heights_eq_lem_2914 (by rw [← norm_le_lem_480]; exact e2)
    have matrix_linear_eq_lem_9940 : matrix_linear_le_lem_238 = 0 := h_step_hyp_41612 _ (by rw [norm_le_lem_480, matrix_linear_eq_lem_12938, map_zero] at e2; linear_combination e2)
    have c2 : g 2 = 0 := matrix_linear_eq_zero_of_val_lem hk h_step_hyp_15080 hw val_fld_1812 (by rw [← h_le_hyp_5428]; exact matrix_linear_eq_lem_9940)
    have matrix_linear_eq_lem_662 : matrix_linear_le_lem_1950 = 0 := h_step_hyp_41612 _ (by rw [h_le_hyp_5428, c2, map_zero] at matrix_linear_eq_lem_9940; linear_combination matrix_linear_eq_lem_9940)
    have c1 : g 1 = 0 := matrix_linear_eq_zero_of_val_lem hk h_step_hyp_15080 hu (mul_mem h_ideal_norm_ideal_eq_hyp_4 (hk _))
      (by rw [← h_step_hyp_51420]; exact matrix_linear_eq_lem_662)
    have matrix_linear_eq_lem_8308 : A (g 0) = 0 := by
      rw [h_step_hyp_51420, c1, map_zero] at matrix_linear_eq_lem_662
      exact h_step_hyp_41612 _ (h_step_hyp_41612 _ (by linear_combination matrix_linear_eq_lem_662))
    have c0 : g 0 = 0 := (map_eq_zero_iff A (algebraMap k L).injective).1 matrix_linear_eq_lem_8308
    have core_arithmetic_eq_lem_7230 : ∀ j : Fin 7, g j = 0 := by
      intro j
      fin_cases j
      · exact c0
      · exact c1
      · exact c2
      · exact matrix_linear_eq_lem_12938
      · exact combinatoricsGraphDef_634
      · exact both.1
      · exact both.2
    exact hi (core_arithmetic_eq_lem_7230 i)
  obtain ⟨h5, h_step_hyp_14208⟩ := h_le_hyp_344
  have hd : A (g 6) * (A (g 6))⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero A).2 h_step_hyp_14208)
  refine ⟨-(g 5) / g 6, g 4 / g 6, -(g 3) / g 6, g 2 / g 6, -(g 1) / g 6, -(g 0) / g 6,
    div_ne_zero (neg_ne_zero.2 h5) h_step_hyp_14208, ?_⟩
  simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
  linear_combination (A (g 6))⁻¹ * R - y ^ 2 * hd

theorem matrix_linear_prop_of_finrank_lem_2 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : MatrixLinearNs232 k L)
    (z : L) (hz : finrank k⟮z⟯ L ≠ 0) : Transcendental k z := by
  intro halg
  obtain ⟨⟨t, ht, _⟩, hconst⟩ := hC
  obtain ⟨c, hc⟩ := hconst z halg
  have hbot : k⟮z⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, ← hc]
    exact IntermediateField.algebraMap_mem _ c
  rw [hbot, IntermediateField.finrank_bot'] at hz
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)

theorem matrix_linear_eq_of_finrank_lem_8 {k L : Type} [Field k] [Field L] [Algebra k L] (x y : L)
    (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3) : k⟮x, y⟯ = ⊤ := by
  have h2 : finrank k⟮x, y⟯ L ∣ 2 := hx ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_left k x y))
  have h3 : finrank k⟮x, y⟯ L ∣ 3 := hy ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_right k x y))
  have h1 : finrank k⟮x, y⟯ L = 1 := by
    have := Nat.dvd_gcd h2 h3
    simpa using this
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1

theorem matrix_linear_prop_of_finrank_lem_6 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : MatrixLinearNs232 k L) (x y : L) (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3)
    (a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_148 : k) (ha0 : a0 ≠ 0)
    (hrel : y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
      algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L polynomial_rings_le_lem_1128 * x +
        algebraMap k L polynomial_rings_exists_lem_148) :
    ArtinGaloisNs1942 k L := by
  have htop := matrix_linear_eq_of_finrank_lem_8 x y hx hy
  have h_step_hyp_16180 := matrix_linear_prop_of_finrank_lem_2 hC x (by omega)
  obtain ⟨c1, rfl⟩ : ∃ c : k, a1 = 2 * c := ⟨a1 / 2, by field_simp⟩
  obtain ⟨matrix_linear_eq_lem_12938, rfl⟩ : ∃ c : k, a3 = 2 * c := ⟨a3 / 2, by field_simp⟩
  set η : L := y + algebraMap k L c1 * x + algebraMap k L matrix_linear_eq_lem_12938 with hη
  set f : k[X] := C a0 * X ^ 3 + C (a2 + c1 ^ 2) * X ^ 2 + C (polynomial_rings_le_lem_1128 + 2 * c1 * matrix_linear_eq_lem_12938) * X +
    C (polynomial_rings_exists_lem_148 + matrix_linear_eq_lem_12938 ^ 2) with hf
  have hfx : η ^ 2 = aeval x f := by
    simp only [hη, hf, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at hrel ⊢
    linear_combination hrel
  have h_step_hyp_35008 : f.natDegree = 3 := Polynomial.natDegree_cubic ha0
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  by_cases hsq : Squarefree f
  · refine Or.inr ⟨f, x, η, hsq, h_step_hyp_35008, h_step_hyp_16180, ?_, hfx, hx⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    have hxm : x ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_left k x η
    have h_mem_hyp_2258 : η ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_right k x η
    intro w hw
    rcases hw with rfl | hw
    · exact hxm
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L matrix_linear_eq_lem_12938 := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem h_mem_hyp_2258 (mul_mem (IntermediateField.algebraMap_mem _ _) hxm))
        (IntermediateField.algebraMap_mem _ _)
  · left
    simp only [Squarefree, not_forall] at hsq
    obtain ⟨q, ⟨r, hr⟩, h_eq_hyp_3954⟩ := hsq
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hr; exact core_arithmetic_eq_zero_lem_46 hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact core_arithmetic_eq_zero_lem_46 hr
    have IsPolyCoeffNatDegLePred6 : f.natDegree = q.natDegree + q.natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (mul_ne_zero polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_1442) hr0,
        Polynomial.natDegree_mul polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_1442]
    have polynomial_rings_eq_lem_774 : q.natDegree ≠ 0 := by
      intro h0
      apply h_eq_hyp_3954
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply polynomial_rings_eq_lem_1442
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have hr1 : r.natDegree = 1 := by omega
    have h_poly_nat_deg_eq_hyp_4 := Polynomial.eq_X_add_C_of_natDegree_le_one hr1.le
    have he : r.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hr0
      rwa [Polynomial.leadingCoeff, hr1] at this
    have h_ideal_hyp_46 : aeval x q ≠ 0 := fun h => h_step_hyp_16180 ⟨q, polynomial_rings_eq_lem_1442, h⟩
    set u : L := η / aeval x q with hu
    have hu2 : u ^ 2 = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
      have h1 : η ^ 2 = aeval x q ^ 2 * aeval x r := by
        rw [hfx, hr, map_mul, map_mul]; ring
      have h2 : aeval x r = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
        conv_lhs => rw [h_poly_nat_deg_eq_hyp_4]
        simp
      rw [hu, div_pow, h1, ← h2]
      field_simp
    have hxu : x ∈ k⟮u⟯ := by
      have : x = algebraMap k L (r.coeff 1)⁻¹ * (u ^ 2 - algebraMap k L (r.coeff 0)) := by
        have matrix_linear_eq_zero_lem_1192 : algebraMap k L (r.coeff 1) ≠ 0 := (_root_.map_ne_zero _).mpr he
        rw [hu2, add_sub_cancel_right, map_inv₀, ← mul_assoc, inv_mul_cancel₀ matrix_linear_eq_zero_lem_1192, one_mul]
      rw [this]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self k u) 2)
          (IntermediateField.algebraMap_mem _ _))
    have h_mem_hyp_2114 : aeval x q ∈ k⟮u⟯ := by
      exact Algebra.adjoin_le (S := (k⟮u⟯).toSubalgebra) (Set.singleton_subset_iff.mpr hxu)
        (Polynomial.aeval_mem_adjoin_singleton k x)
    have h_mem_hyp_272 : η ∈ k⟮u⟯ := by
      have : η = u * aeval x q := by rw [hu]; field_simp
      rw [this]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self k u) h_mem_hyp_2114
    refine ⟨u, ?_⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · exact hxu
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L matrix_linear_eq_lem_12938 := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem h_mem_hyp_272 (mul_mem (IntermediateField.algebraMap_mem _ _) hxu))
        (IntermediateField.algebraMap_mem _ _)

end MatrixLinearNs2762

theorem MatrixLinearNs2762 : ArtinGaloisNs2418 := by
  intro hR _ k L _ _ _ _ hC hg h_mem_hyp_2430
  obtain ⟨P, hP⟩ := h_mem_hyp_2430
  obtain ⟨π, hπ⟩ := Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.matrix_linear_prop_lem_1284 hC P hP
  obtain ⟨h0, core_arithmetic_exists_lem_630⟩ := Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.finrank_le_lem_292 hC P hP π hπ
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.finrank_le_lem_124 hR hC P hP π hπ
  have IsPolyCoeffNatDegLePred6 := Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.finrank_eq_lem_218 hR hC P hP π hπ
  by_cases h1 : ∃ f ∈ Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 1, f ∉ Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 0
  · obtain ⟨f, hf, hf'⟩ := h1
    exact Or.inl ⟨f, IntermediateField.finrank_eq_one_iff_eq_top.mp (IsPolyCoeffNatDegLePred6 0 f hf hf')⟩
  · push Not at h1
    have fin := fun n => (core_arithmetic_exists_lem_630 n).1
    have f1 : finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 1) ≤ 1 :=
      (Submodule.finrank_mono (fun f hf => h1 f hf)).trans h0
    have f2 : finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 2) ≤ finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 1) + 1 := (core_arithmetic_exists_lem_630 1).2
    have linear_recurrence_eq_lem_228 : finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 3) ≤ finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 2) + 1 := (core_arithmetic_exists_lem_630 2).2
    have linear_recurrence_eq_lem_836 : finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 4) ≤ finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 3) + 1 := (core_arithmetic_exists_lem_630 3).2
    have linear_recurrence_eq_lem_360 : finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 5) ≤ finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 4) + 1 := (core_arithmetic_exists_lem_630 4).2
    have linear_recurrence_iff_lem_14 : finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 6) ≤ finrank k (Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 5) + 1 := (core_arithmetic_exists_lem_630 5).2
    have sqrtNormIntegralDef := polynomial_rings_le_of_mvpoly_poly_lem_152 2
    have core_arithmetic_le_lem_1308 := polynomial_rings_le_of_mvpoly_poly_lem_152 3
    obtain ⟨x, hx2, hx1⟩ : ∃ x ∈ Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 2, x ∉ Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 1 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 1) (fun f hf => h f hf)
      omega
    obtain ⟨y, h_eq_hyp_7082, hy2⟩ : ∃ y ∈ Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 3, y ∉ Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 2 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.submoduleDef_18 k P π 2) (fun f hf => h f hf)
      omega
    obtain ⟨a0, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_148, ha0, hrel⟩ :=
      Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.matrix_linear_ne_zero_of_finrank_lem hP hπ (fin 6) (by omega) x y hx2 hx1 h_eq_hyp_7082 hy2
    exact Arithmetic2.ArtinGaloisNs304.MatrixLinearNs2762.matrix_linear_prop_of_finrank_lem_6 hC x y (IsPolyCoeffNatDegLePred6 1 x hx2 hx1) (IsPolyCoeffNatDegLePred6 2 y h_eq_hyp_7082 hy2)
      a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_148 ha0 hrel

end Arithmetic2.ArtinGaloisNs304
