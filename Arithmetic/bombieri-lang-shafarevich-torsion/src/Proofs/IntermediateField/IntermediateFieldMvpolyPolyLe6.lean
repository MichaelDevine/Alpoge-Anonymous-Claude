import Proofs.MvPolynomial.MvpolyPolyMatrixEq26
import Proofs.MvPolynomial.MvpolyMatrixComplex35
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}

theorem aux_le_lem_2790 (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have aux_sym_8407 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have aux_sym_6691 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have aux_sym_5404 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have aux_sym_9087 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (AuxNs6879.aux_lem_31648 (by positivity) aux_sym_8407 m)
  have aux_sym_7089 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := AuxNs6879.aux_lem_19528 hW aux_sym_8407 (AuxNs6879.aux_sym_611 hW (by positivity) aux_sym_5404 (AuxNs6879.aux_sym_611 hW h3 aux_sym_8407 aux_sym_6691))
  have aux_sym_4226 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_lem_31648 (by positivity) (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_lem_19528 hW aux_sym_9087 aux_sym_7089) aux_sym_5404) c) (Nat.le_add_right _ _),
    AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_sym_611 hW (by positivity) (hk.trans (AuxNs6879.aux_le_lem_10351 hW k))
      (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_sym_611 hW (by positivity) (AuxNs6879.aux_lem_19528 hW aux_sym_9087 aux_sym_4226) aux_sym_7089) aux_sym_4226)) (Nat.le_add_left _ _)⟩
theorem aux_sym_2988 {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : aux_sym_4464 T →+* F} (aux_sym_5412 : AuxNs400 S X Z T ξ ev N) (i : Fin m) : aux_sym_3096.aux_sym_377 T (N * ξ i) ≤ X := by
  have := aux_sym_5412.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := AuxNs187 T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (AuxNs187 T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := AuxNs187 T) a).trans aux_sym_5412.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem aux_sym_8601 {σ L : Type} [Field L] {T : σ → L} (φ : aux_sym_4464 T →+* ℂ) {a : L} (h : a ∈ aux_sym_4464 T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (aux_sym_1037 T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, aux_sym_1037 T f ∈ aux_sym_4464 T := aux_sym_3096.aux_sym_8037 (aux_sym_4464 T) (aux_sym_3096.aux_sym_1568 T)
  rw [Polynomial.eval₂_eq_sum_range, aux_sym_3096.sum_lem_4 φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), aux_sym_3096.aux_sym_290] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_sym_3096.aux_lem_585 φ (h2 _) (pow_mem h k), aux_sym_3096.aeval_eq_of_mvpoly_lem_140, aux_sym_3096.aux_lem_531 φ h, aux_sym_3096.aux_sym_10227 φ (aux_sym_3096.aux_sym_1568 T)]; rfl

theorem aux_sym_4329 (aux_sym_1247 : AuxNs459) (p1 : aux_sym_3096.aux_sym_918) (h3 : aux_sym_3096.aux_sym_5587) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (aux_sym_1654 : aux_sym_7320.aux_sym_6404) : auxDef_12049 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, AuxStruct50⟩, -⟩, -, ce, aux_sym_6827⟩
  obtain ⟨C, hC⟩ := aux_sym_1654 g M c' 𝒯 AuxStruct50 c1
  obtain ⟨e, he⟩ := aux_le_lem_2790 m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ aux_sym_5412 hX hY aux_sym_8690 W hW p hp ⟨q, a, q0, aux_sym_1323, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := aux_sym_8690.aux_sym_8060 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, eq_of_complex_lem_1012]
  have aux_sym_6589 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (aux_mem_lem_694 aux_sym_5412.pos (aux_sym_5412.hs i).1), aux_sym_3096.aux_eq_lem_4, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, aux_sym_6438⟩ := h3 _ L T aux_sym_5412.basis _ (aux_sym_5412.hs i).1
      have aux_sym_6135 := aux_sym_8601 φ (aux_sym_5412.hs i).aux_sym_6480 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, aux_sym_6589] at aux_sym_6135
      have := AuxNs6879.poly_complex_le_of_mvpoly_lem a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (aux_sym_6438 _ _ (one_le_pow₀ one_le_two) (aux_sym_5412.hs i) k)).1) _ aux_sym_6135
      exact ⟨this.1, this.2.trans (a2 ▸ aux_sym_2988 aux_sym_5412 i)⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := AuxNs6879.finrank_lem_8 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast aux_sym_5412.pos.ne')
  have aux_sym_9236 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (aux_sym_3657 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have aux_sym_7472 : aux_sym_7320.AuxStruct101 M k (aux_decl_162 p.2) := ⟨hτ, aux_sym_5336, hz ▸ aux_sym_9236 _, fun c₁ c => by
    have := div_mem (aux_sym_9236 (I.u c)) (aux_sym_9236 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, aux_sym_177, aux_sym_177, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : aux_sym_7320.AuxNs211 M k (aux_decl_162 p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / aux_sym_9136 M (aux_decl_162 p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← aux_sym_177, ← (hr c).1, mul_assoc]
    refine ⟨aux_sym_3657 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have aux_sym_8367 : ∀ x ∈ aux_sym_4464 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [aux_sym_3096.aux_lem_9595 _ hx, aux_sym_3096.aux_lem_9595 _ hx]; rfl
    have aux_sym_8407 := (aux_sym_5412.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [aux_sym_8367 _ (aux_sym_3096.aux_sym_1568 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [aux_sym_8367 _ (aux_sym_5412.hs _).aux_sym_6480, aux_sym_6589] at aux_sym_8407
    have aux_sym_6691 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (aux_sym_8407.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, aux_sym_6544⟩ := he X Y _ W hX hY hW (by simpa using aux_sym_5555)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := aux_sym_6827 _ k _ aux_sym_7472 ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := (aux_sym_10718 g γ _).2 M c' 𝒯 k AuxStruct50 hM aux_sym_7472
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [aux_sym_10930, show sym (auxDef_2809 γ (auxDef_10143 false p.2.1)) = _ from aux_eq_lem_13595 (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).1.1]
  exact ((hC _ k _ (MvpolyMatrixNs40.aux_lem_17362 hγ c2 c1.le) aux_sym_7635 (aux_sym_4725 _ ho) i j).trans aux_sym_6544).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end aux_sym_9078.aux_sym_6091.R
