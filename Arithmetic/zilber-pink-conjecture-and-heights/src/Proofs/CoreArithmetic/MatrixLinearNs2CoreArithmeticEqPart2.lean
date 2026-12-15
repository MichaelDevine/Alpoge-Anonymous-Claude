import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

theorem core_arithmetic_eq_lem_11106 (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem core_arithmetic_mem_of_matrix_lem_40 (hY : g ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem core_arithmetic_mem_lem_134 (a b) : (1 : CoreArithmeticNs1920 n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem core_arithmetic_eq_zero_lem_318 (γ : ArtinGaloisNs636 H R) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ convex_measure_le_lem_54 Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : CoreArithmeticNs1920 n R) a b = 0 from ((core_arithmetic_iff_lem_422 γ).1 h).2 a b f)]; exact core_arithmetic_mem_lem_134 a b
theorem matrix_mem_lem_140 {y : IsPolynomialRingsEqPred490 n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [PureShimura.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem matrix_sum_eq_lem_132 {R' : Type} [CommRing R'] (φ : R →+* R') (y : IsPolynomialRingsEqPred490 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [PureShimura.ad, Matrix.sum_apply]
theorem polynomial_rings_lt_lem_178 (k) : matrix_linear_le_lem_12 H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [matrix_linear_le_lem_12]
theorem core_arithmetic_ne_zero_lem_372 (γ : ArtinGaloisNs636 H R) (k) : ∃ z : IsPolynomialRingsEqPred490 n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 (Pi.single k 1))
  exact ⟨z, fun i e => γ.coreArithmeticDef_100 (S := {0}) (y := z) (hz ▸ core_arithmetic_mem_lem_682 _) e, by rw [← hz, polynomial_rings_lt_lem_178]⟩
theorem core_arithmetic_ne_zero_lem_276 (γ' : ArtinGaloisNs636 H A) (k) :
    ∃ z : IsPolynomialRingsEqPred490 n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, matrix_linear_mem_lem_1776, hz⟩ := core_arithmetic_ne_zero_lem_372 γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (matrix_linear_mem_lem_1776 i e), ?_⟩
  rw [← matrix_sum_eq_lem_132, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem CoreArithmeticNs654.core_arithmetic_mem_lem_1016 (γ' : CoreArithmeticNs654 H A) (hu : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).toArtinGaloisNs636
  obtain ⟨p, q⟩ := (core_arithmetic_iff_lem_422 γ).1 hu
  refine core_arithmetic_eq_lem_11106 (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact core_arithmetic_eq_zero_lem_318 γ hu fun z => matrix_linear_ne_zero_lem_148 z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := core_arithmetic_exists_lem_974 (γ'.sep a b k hk)
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, hz⟩ := core_arithmetic_ne_zero_lem_276 γ'.toArtinGaloisNs636 k
  have sumDef_200 : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have core_arithmetic_le_lem_1694 : ∀ i, H.wt i ∉ convex_measure_le_lem_54 Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [sumDef_200]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [matrix_linear_ne_zero_lem_38 s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [sumDef_200]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (core_arithmetic_mem_lem_134 i s)) (matrix_linear_mem_lem_1776 s)
    · rw [matrix_linear_ne_zero_lem_38 s c, mul_zero]; exact zero_mem _
  have y := core_arithmetic_mem_of_matrix_lem_40 (submodule_eq_zero_lem_20 core_arithmetic_le_lem_1694) (matrix_mem_lem_140 y2) ih
  rw [sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem core_arithmetic_eq_lem_13956 (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := coeff_iff_lem_50.1 h
  obtain ⟨v, -, rfl⟩ := coeff_iff_lem_50.1 h'
  rw [matrix_linear_eq_lem_1886, matrix_linear_eq_lem_1886, mul_comm]
theorem CoreArithmeticNs654.core_arithmetic_mem_lem_308 (γ' : CoreArithmeticNs654 H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (artin_galois_eq_lem_1714 H e i i - 1) = δ)
    (hg : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (hz : g' ∈ CoreArithmeticNs3786 H Λ A ν) (f : artin_galois_eq_lem_1714 H e * g = g' * g * artin_galois_eq_lem_1714 H e) : H.tensorPower ν δ * g * H.tensorPower (-ν) δ ∈ CoreArithmeticNs3786 H Λ A ν := by
  have γ := (γ'.map A.subtype).toArtinGaloisNs636
  obtain ⟨v, v1, v2⟩ := matrix_linear_exists_lem_1222 (core_arithmetic_mem_lem_1110 ν δ) hg
  have pi := combinatorics_graph_eq_lem_540 (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((core_arithmetic_iff_lem_422 γ).1 (core_arithmetic_mem_lem_164 hz)).2
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.tensorPower ν δ * g' = (1 + δ.1 • Y) * H.tensorPower ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ convex_measure_le_lem_54 Λ ν 0
      · exact mul_mem (core_arithmetic_iff_lem_958 hd (by have := c.2; omega)) (sub_mem (matrix_linear_mem_lem_2114 γ'.two (matrix_linear_le_lem_2096 hz) a b) (core_arithmetic_mem_lem_134 a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [ArtinGaloisNs1828.tensorPower, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := core_arithmetic_eq_lem_13956 (core_arithmetic_mem_lem_1110 (H := H) ν δ) (matrix_linear_mem_lem_2716 e)
  have k : artin_galois_eq_lem_1714 H e * v = (1 + δ.1 • Y) * v * artin_galois_eq_lem_1714 H e := by
    rw [← mul_one (artin_galois_eq_lem_1714 H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      h_val_hyp_172, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (artin_galois_eq_lem_1714 H e), c, ← mul_assoc, mul_assoc _ (H.tensorPower ν δ), pi, mul_one]
  refine matrix_exists_lem_296 γ γ'.toArtinGaloisNs636 v1 (γ'.core_arithmetic_mem_lem_1016 v1 fun a b hb => core_arithmetic_eq_lem_11106 (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ convex_measure_le_lem_54 Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (matrix_linear_ne_zero_lem_148 s) s.1
    have := artinGaloisDef_934 k a b
    rw [artin_galois_eq_lem_1714, diagonal_apply_eq] at r2
    rw [artin_galois_eq_lem_1714, diagonal_mul, mul_diagonal, hb, matrix_linear_eq_lem_5506, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (core_arithmetic_mem_of_matrix_lem_40 core_arithmetic_le_lem_1694 y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact core_arithmetic_eq_zero_lem_318 γ v1 s

theorem core_arithmetic_eq_lem_20240 : IdealPrimeStruct52 := fun n l H σ => by
  obtain ⟨c, hc⟩ := MatrixLinearStruct130 σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.tensor_liouville_prop_lem_2
  have γ := (γ'.map O.toSubring.subtype).toArtinGaloisNs636
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, linear_recurrence_eq_lem_486, a3, rfl⟩ := γ'.matrix_exists_lem_156 (core_arithmetic_eq_lem_14434 σ) hg
  obtain ⟨t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_exists_lem_478 a2
  obtain ⟨u1, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_linear_exists_lem_1222 mvpoly_poly_eq_lem_1986 a1
  obtain ⟨v, core_arithmetic_le_lem_4402, val_fld_2500⟩ := combinatorics_graph_eq_lem_2150 γ polynomial_rings_eq_lem_3516
  obtain ⟨k', val_fld_2352, h_eq_hyp_6982⟩ := matrix_linear_exists_lem_162 γ a3
  obtain ⟨core_arithmetic_eq_lem_20322, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_lem_1222 hη polynomial_rings_eq_lem_3516
  have e1 : t' * (u * t * linear_recurrence_eq_lem_486) = u1 * linear_recurrence_eq_lem_486 := by rw [← mul_assoc, ← mul_assoc, polynomial_rings_exists_lem_690, mul_assoc u1, mul_eq_one_comm.1 polynomial_rings_eq_lem_4406, mul_one]
  have e2 : v * core_arithmetic_eq_lem_20322 * η = linear_recurrence_eq_lem_486 * k * k' := by
    rw [mul_assoc, ← matrix_linear_eq_lem_12938, ← mul_one u1, ← h_eq_hyp_6982, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, core_arithmetic_eq_lem_13956 hη mvpoly_poly_eq_lem_1986, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 val_fld_2500, one_mul]
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := combinatorics_graph_eq_lem_2150 γ (γ'.core_arithmetic_mem_lem_1198 (mul_mem core_arithmetic_le_lem_4402 c2) hη (e2 ▸ matrix_linear_mem_lem_2114 γ'.two (mul_mem (mul_mem a3 hk) val_fld_2352))).1
  obtain ⟨e, -, rfl⟩ := coeff_iff_lem_50.1 hη
  have p1 := γ'.core_arithmetic_mem_lem_308 hd h core_arithmetic_le_lem_4402 matrix_linear_mem_lem_1776 (by
    rw [← mul_one (z * v * _), ← val_fld_2500, ← mul_assoc, mul_assoc _ _ u1, matrix_linear_eq_lem_12938, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 matrix_linear_ne_zero_lem_38, one_mul])
  obtain ⟨v', p2, core_arithmetic_ne_zero_lem_70⟩ := combinatorics_graph_eq_lem_2150 γ p1
  have pi := combinatorics_graph_eq_lem_540 (H := H) 1 δ
  have matrix_linear_eq_lem_9940 : H.tensorPower 1 δ * t' * (u * t * linear_recurrence_eq_lem_486) = v' * H.tensorPower 1 δ * linear_recurrence_eq_lem_486 := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.tensorPower 1 δ * u1), ← mul_eq_one_comm.1 core_arithmetic_ne_zero_lem_70, mul_assoc v', mul_assoc _ (H.tensorPower (-1) δ),
      ← mul_assoc (H.tensorPower (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 val_fld_2500, mul_one]
  have q : ∀ {A B : CoreArithmeticNs1920 n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.tensorPower ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 (matrix_linear_mem_lem_2114 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.tensorPower ν δ) fun s t => by
      rw [Matrix.smul_apply, ArtinGaloisNs1828.tensorPower, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact core_arithmetic_iff_lem_958 hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (matrix_linear_mem_lem_2114 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (core_arithmetic_mem_lem_1110 1 δ) mvpoly_poly_eq_lem_1986, fun i j => ?_⟩
  rw [matrix_linear_eq_lem_9940, inv_eq_right_inv (matrix_linear_exists_lem_1462 (matrix_linear_exists_lem_1462 (mul_eq_one_comm.1 core_arithmetic_ne_zero_lem_70) pi) h_eq_hyp_6982), ← mul_assoc k']
  exact ⟨q 1 h1 (matrix_linear_le_lem_2096 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) val_fld_2352 (matrix_linear_le_lem_2096 p1) i j⟩

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
