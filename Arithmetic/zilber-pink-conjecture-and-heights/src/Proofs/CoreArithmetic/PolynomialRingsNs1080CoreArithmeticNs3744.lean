import Proofs.PolynomialRings.PolynomialRingsNs1080AbsLe828

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1080
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev CoreArithmeticNs3744 (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev EuclideanPlaneR2 (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (CoreArithmeticNs3744 b f, EuclideanPlaneR2 b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (core_arithmetic_eq_lem_154 k S)) (l : j ≤ k := by omega) : Z (core_arithmetic_eq_lem_154 j S) := fun u a => z u (PolynomialRingsNs1080.up a l)
theorem Z.norm_integral_eq_of_measurable_lem {k : ℕ} (z : Z (core_arithmetic_eq_lem_154 k S)) {f} (p : f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S)) (o : f ≠ 0) : ∃ g ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, CombinatoricsGraphNs8.sum_iff_lem (CombinatoricsGraphNs8.up p) (PolynomialRingsNs1080.core_arithmetic_eq_lem_90 (p.2 f.natDegree)), z.coeff_le_lem_2 p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.core_arithmetic_eq_lem_90 (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem matrix_linear_lt_lem_2 {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem CombinatoricsGraphNs8.deg_ne_lem {f : (K × K')[X]} (p : f ∈ CombinatoricsGraphNs8 d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem matrix_linear_exists_of_poly_lem (b : K) (e : ℕ) : ∀ k, ∀ h ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 k S), h ≠ 0 → h.degree < e → CoreArithmeticNs3744 b h = 0 → Z (core_arithmetic_eq_lem_154 (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ CoreArithmeticNs3744 b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.norm_integral_eq_of_measurable_lem p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 j S), f.degree < g.degree → CoreArithmeticNs3744 b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, CombinatoricsGraphNs8.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : EuclideanPlaneR2 b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (matrix_linear_lt_lem_2 m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have norm_sum_le_lem_4 : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 j S), u.degree < n →
        u.degree < g.degree → EuclideanPlaneR2 b' u = 0 → CoreArithmeticNs3744 b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j ideal_zmod_eventually_lem mvpolyPolyDef_950 u p' l1 sqrtNormIntegralDef s
        rw [mul_add_one] at mvpolyPolyDef_950
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.norm_integral_eq_of_measurable_lem p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, witt_subspace_eq_lem_336, x, x1, f, core_arithmetic_le_lem_1308⟩ := CombinatoricsGraphNs8.core_arithmetic_eq_lem_300 m' _ _ g p' (CombinatoricsGraphNs8.up p) (CombinatoricsGraphNs8.deg_ne_lem p)
        have x0 := t _ (by omega) (by omega) x x1 ((core_arithmetic_le_lem_1308.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((core_arithmetic_le_lem_1308.trans_le l').trans sqrtNormIntegralDef) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q witt_subspace_eq_lem_336 ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, core_arithmetic_le_lem_1308⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (matrix_linear_lt_lem_2 m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((core_arithmetic_le_lem_1308.trans_le l').trans sqrtNormIntegralDef).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, core_arithmetic_le_lem_1308⟩ := CombinatoricsGraphNs8.core_arithmetic_eq_lem_300 m _ _ f p (CombinatoricsGraphNs8.up p') (CombinatoricsGraphNs8.deg_ne_lem p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c norm_sum_le_lem_4
    exact ⟨fun s => by rw [c _ (by omega) x x1 core_arithmetic_le_lem_1308 s, map_zero], norm_sum_le_lem_4 d _ (by omega) (by omega) x x1
      (core_arithmetic_le_lem_1308.trans_le (degree_le_of_natDegree_le p.1)) core_arithmetic_le_lem_1308⟩
theorem core_arithmetic_exists_lem_464 (f : S.Finite) (z : Z (core_arithmetic_eq_lem_154 (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 0 S)) := by
  by_cases c : ∃ h ∈ CombinatoricsGraphNs8 d (core_arithmetic_eq_lem_154 0 S), h ≠ 0 ∧ CoreArithmeticNs3744 b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact matrix_linear_exists_of_poly_lem b _ 0 h p o (CombinatoricsGraphNs8.deg_ne_lem p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((CombinatoricsGraphNs8.fin (d := d) (card_abs_sum_mem_lem_4 (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.norm_integral_eq_of_measurable_lem p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem core_arithmetic_eq_lem_17026 : PolynomialRingsNs756 fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem core_arithmetic_le_lem_2446 : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((core_arithmetic_ne_zero_lem_70 _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((abs_le_lem_828 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (polynomial_rings_le_lem_12 (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (core_arithmetic_exists_lem_464 (d := d) (card_abs_sum_mem_lem_4 (k := 2) f) (fun u a => h u (up (abs_le_lem_2022 subset_rfl a) l) 0 coeff_eq_lem_2) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, CombinatoricsGraphNs8.mono (CombinatoricsGraphNs8.core_arithmetic_prop_lem_12 a a') (fun _ => ArtinGaloisStruct12) le_rfl, rfl⟩
end PureShimuraBounds.PolynomialRingsNs1080
