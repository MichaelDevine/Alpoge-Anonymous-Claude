module
public import Proofs.ArtinGalois.JAbelianHeightsLe
public import Proofs.CoreArithmetic.HCoreArithmeticNe

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace AbelianHeightsNs304.J
open H

theorem core_arithmetic_prop_lem_1312 {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (PolynomialRingsNs498 : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (linear_recurrence_eq_lem_486 : p ^ (1 / 4 : ℝ) ≤ k) (linear_recurrence_eq_lem_500 : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (CoreArithmeticNs646 : 0 < D)
    (complexAnalyticDef_62 : D ≤ 360 * d) (h0 : 0 ≤ h) (h_step_hyp_17952 : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := core_arithmetic_le_lem_104 hB (by omega) (by push_cast; linarith) hp
  have WittSubspaceNs1172 : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ WittSubspaceNs1172).trans hp
  have linear_recurrence_eq_lem_476 := (one_le_rpow p1 (by norm_num)).trans linear_recurrence_eq_lem_486
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 CoreArithmeticNs646
  have d0 : 0 < d := by linarith
  have CoreArithmeticNs1878 : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have matrix_linear_le_lem_2088 := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans linear_recurrence_eq_lem_486
  rw [e] at matrix_linear_le_lem_2088 h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have SchemesCurvesNs650 : B ≤ B ^ 2 := le_self_pow₀ WittSubspaceNs1172 two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact complexAnalyticDef_62.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ linear_recurrence_eq_lem_476 two_ne_zero).trans linear_recurrence_eq_lem_500)
  have polynomial_rings_le_lem_1128 : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) CoreArithmeticNs1878) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans linear_recurrence_eq_lem_476)
  refine abelian_heights_le_of_abs_lem (r := √k) (D := D) hB PolynomialRingsNs498 AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le matrix_linear_le_lem_2088)) h0 h_step_hyp_17952 (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have mvpoly_poly_eq_lem_1986 : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have polynomial_rings_eq_lem_4406 : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have mvpoly_poly_eq_lem_1986 : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) WittSubspaceNs1172).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans matrix_linear_le_lem_2088))
    have polynomial_rings_eq_lem_4406 : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ WittSubspaceNs1172 three_ne_zero)) hd
    have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_4406 h0
    have polynomial_rings_exists_lem_690 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 h_step_hyp_17952
    refine (mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 h_step_hyp_17952).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le linear_recurrence_eq_lem_476))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : matrixZmodDef_32 p}

theorem core_arithmetic_exists_lem_260 (hE : Ext) (S : CoreArithmeticNs1754 ι τ φ) : ∃ j, ι j = discrMatrixDef τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [prime_ne_zero_lem_6 r, a]

theorem matrix_linear_prop_of_matrix_lem (hW : TensorLiouvilleNs200) (hE : Ext) (hS : CoreArithmeticNs82) (hC : ArtinGaloisNs4) (hA : IsFinrankPrimeIffPred) (hI : TensorLiouvilleTellNs) {A E d : ℕ}
    (H : GaloisImages.ExplicitBounds A E) (h_le_hyp_14094 : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ core_arithmetic_ne_zero_lem_632 φ) (hK : finrank ℚ K ≤ 60 * d) (S : CoreArithmeticNs1754 ι τ φ) (ce : IsCardLePred12 p τ) {j : K}
    (hj : ι j = discrMatrixDef τ) (hϖ : p * matrix_linear_eq_of_mvpoly_poly_lem_274 p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := matrix_linear_lt_lem_92 τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := FinrankStruct106 ι (a := j) three_ne_zero ((artin_galois_eq_lem_82 P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := FinrankStruct106 ι₁ (a := f₁ j - 1728) two_ne_zero
    ((core_arithmetic_eq_lem_15928 P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := finrank_abs_zmod_ne_zero_lem ι₂ hE (fun σ => ConvexMeasureFixedNs σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := core_arithmetic_prop_of_prime_lem_6 hS S.cm u.1 r
    obtain ⟨c', k'⟩ := core_arithmetic_prop_of_prime_lem_6 hS S.cm v.1 r'
    have t := det_eq_lem_20 r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : CoreArithmeticNs1754 (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_260 hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have val_eq_of_prime_lem_22 : i = u ^ 3 := inj (by rw [map_pow, hi, hu, artin_galois_eq_lem_82])
  have core_arithmetic_iff_lem_206 : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, core_arithmetic_eq_lem_15176, ← core_arithmetic_eq_lem_15928, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← linear_recurrence_eq_lem_410 (f₂.comp f₁), ← e, (hW K₂).2.2.1, linear_recurrence_eq_lem_410] at hϖ
  have matrixLinearDef_724 := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := log_height_le_lem_88 i
  refine core_arithmetic_prop_lem_1312 (d := d) (k := core_arithmetic_ne_zero_lem_632 φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (tensor_liouville_le_lem_172 hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i h_le_hyp_14094 hi S' ce (Nat.cast_le.1 h) hL)
    (finrank_le_lem_180 hW H (by omega) val_eq_of_prime_lem_22 core_arithmetic_iff_lem_206 (val_eq_of_prime_lem_22 ▸ pow_ne_zero _ fun z => (coprime_ne_zero_lem_8 S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (core_arithmetic_iff_lem_206 ▸ pow_ne_zero _ fun z => (coprime_ne_zero_lem_8 S.cm).2 (by rw [← core_arithmetic_eq_lem_15176, z, map_zero]))))
    (hI p L _ _ φ i h_le_hyp_14094 hi S' ce)
  · rw [core_arithmetic_ne_zero_lem_632, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem abs_eq_lem_352 (hW : TensorLiouvilleNs200) (hE : Ext) (hS : CoreArithmeticNs82) (hC : ArtinGaloisNs4) (hT : IsMatrixLinearExistsPred472) (hM : CoreArithmeticNs2600) (hD : Dual) (hP : ArtinGaloisNs2818)
    (hA : IsFinrankPrimeIffPred) (hI : TensorLiouvilleTellNs) : GaloisImages.PrimeStruct := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have WittSubspaceNs1172 : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_32 p), finrank ℚ K ≤ 60 * finrank ℚ F →
        CoreArithmeticNs1754 ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have h_le_hyp_14094 : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨h_le_hyp_14094, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ h_le_hyp_14094 S₀
    have k : ∀ φ : matrixZmodDef_32 p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ core_arithmetic_ne_zero_lem_632 φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right WittSubspaceNs1172 (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold core_arithmetic_ne_zero_lem_632; positivity) 
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [core_arithmetic_ne_zero_lem_632, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast polynomial_rings_not_lem_24
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @matrix_linear_prop_of_matrix_lem p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H h_le_hyp_14094 (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := core_arithmetic_exists_lem_260 hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', h_mem_hyp_3896, x, d⟩ := hD p K ι τ φ h_le_hyp_14094 S y ce
      obtain ⟨j', hj'⟩ := core_arithmetic_exists_lem_260 hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j h_le_hyp_14094 hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' h_mem_hyp_3896 hj' (((hP p K ι τ' j' h_le_hyp_14094 hj').2 τ j _ hj (det_eq_lem_244 x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j h_le_hyp_14094 hj).1 φ S y).trans (by gcongr; linarith [log_height_le_lem_88 j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h_le_hyp_14094, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p h_le_hyp_14094 cm
    have : GaloisImages.ContainsSpecialLinear W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨h_le_hyp_14094, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p h_le_hyp_14094 cm).2 z
      show GaloisImages.IsAbelianHeightsExistsPred W p ∧ ¬GaloisImages.MatrixLinearNs12 W p from w (k K ι τ φ u v).1
    tauto

end AbelianHeightsNs304.J
