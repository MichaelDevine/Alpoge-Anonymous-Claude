module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArtinGaloisGaussNs

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem matrix_linear_mem_lem_1694 (hb : WittSubspaceNs64 O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem val_mem_lem_68 (hb : WittSubspaceNs64 O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem val_ne_zero_lem_116 {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem val_lt_lem_160 {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def artinGaloisDef_562 (hb : WittSubspaceNs64 O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using matrix_linear_mem_lem_1694 O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem artin_galois_mem_lem_1024 (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem schemes_curves_prop_of_inj_lem_12 (ha : O.valuation a < 1) (hb : WittSubspaceNs64 O b) (D : Derivation ℚ M M) (h_eq_hyp_8248 : D a ∈ O)
    (h_step_hyp_52604 : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have h_mem_hyp_1278 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ artinGaloisDef_562 O hb D :=
    artin_galois_mem_lem_1024 _ (show a ∈ artinGaloisDef_562 O hb D from ⟨h_mem_hyp_1278, h_eq_hyp_8248⟩)
      (show b ∈ artinGaloisDef_562 O hb D from ⟨val_mem_lem_68 O hb, h_step_hyp_52604⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using val_lt_lem_160 ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, h_step_hyp_36800, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, h_step_hyp_36800, by rw [map_mul, h]; simp; ring⟩

theorem artin_galois_eq_lem_6754 (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem matrix_linear_mem_lem_926 (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : WittSubspaceNs64 O b) (D : Derivation ℚ M M)
    (h_eq_hyp_8248 : D a / a ∈ O) (h_step_hyp_52604 : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have h_mem_hyp_1278 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have h_eq_hyp_1258 : D a ∈ O := by simpa [ha0] using mul_mem h_eq_hyp_8248 h_mem_hyp_1278
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases schemes_curves_prop_of_inj_lem_12 ha hb D h_eq_hyp_1258 h_step_hyp_52604 P with h | ⟨t, u, hu, h_step_hyp_36800, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, artin_galois_eq_lem_6754 D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) h_eq_hyp_8248) (mul_mem h_step_hyp_36800 (val_ne_zero_lem_116 O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (matrix_linear_eq_of_mvpoly_poly_lem_444 r hr).resolve_left hr0
  have h2 := (matrix_linear_eq_of_mvpoly_poly_lem_444 s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem artin_galois_eq_zero_lem_60 (D : Derivation ℚ M M) (h_eq_hyp_8248 : D a = 0) (h_step_hyp_52604 : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [h_eq_hyp_8248, h_step_hyp_52604]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, matrix_linear_eq_of_mvpoly_poly_lem_444 r hr, matrix_linear_eq_of_mvpoly_poly_lem_444 s hs]
  simp

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (h_eq_hyp_8248 : D a = 0) (h_step_hyp_52604 : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [artin_galois_eq_zero_lem_60 D h_eq_hyp_8248 h_step_hyp_52604 _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem matrix_linear_ne_zero_lem_274 (P : Plane M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.matrix_linear_eq_lem_128 a b ≠ 0 := by
  intro matrix_eq_zero_lem_168
  unfold Plane.matrix_linear_eq_lem_128 at matrix_eq_zero_lem_168
  obtain ⟨h1x, h_step_hyp_28336, h_step_hyp_60530, h_step_hyp_55360⟩ := P.dual
  have hE := polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination matrix_eq_zero_lem_168)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [h_step_hyp_28336, h_step_hyp_55360] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, h_step_hyp_60530] using hE P.x
  have hF := polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have polynomial_rings_lt_lem_106 : P.D₁ a = 0 := by simpa [h_step_hyp_28336, h_step_hyp_55360] using hF P.y
  have h := polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 halg P.D₁ polynomial_rings_lt_lem_106 hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def artinGaloisDef_288 (P : Plane M) (a b : M) : Derivation ℚ M M :=
  (a / P.matrix_linear_eq_lem_128 a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def deriv_prop_lem_64 (P : Plane M) (a b : M) : Derivation ℚ M M :=
  (P.matrix_linear_eq_lem_128 a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem artin_galois_eq_lem_1486 (P : Plane M) (w : M) :
    artinGaloisDef_288 P a b w = a / P.matrix_linear_eq_lem_128 a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [artinGaloisDef_288]

theorem artin_galois_eq_lem_960 (P : Plane M) (w : M) :
    deriv_prop_lem_64 P a b w = (P.matrix_linear_eq_lem_128 a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [deriv_prop_lem_64]

theorem artin_galois_eq_lem_1966 (P : Plane M) (ha : a ≠ 0) (matrix_eq_zero_lem_168 : P.matrix_linear_eq_lem_128 a b ≠ 0) (s t : M) :
    P.matrix_linear_eq_lem_128 s t / (s * t) = P.matrix_linear_eq_lem_128 a b / a * (artinGaloisDef_288 P a b s / s * (deriv_prop_lem_64 P a b t / t) -
      deriv_prop_lem_64 P a b s / s * (artinGaloisDef_288 P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [artin_galois_eq_lem_1486, artin_galois_eq_lem_1486, artin_galois_eq_lem_960, artin_galois_eq_lem_960]
  unfold Plane.matrix_linear_eq_lem_128 at matrix_eq_zero_lem_168 ⊢
  field_simp
  ring

end Jacobian

theorem artin_galois_prop_lem_344 {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have mvpoly_poly_coeff_eq_lem_106 : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← mvpoly_poly_coeff_eq_lem_106]
  obtain ⟨p, hp0, h_eq_hyp_6708⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at h_eq_hyp_6708
  convert h_eq_hyp_6708 using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end ArtinGaloisGaussNs

open ArtinGaloisGaussNs in
theorem finPlaceAbsDef : ArtinGaloisGaussNs := by
  intro hLog h_step_hyp_58680 h_step_hyp_37278 K _ _ P O hfin log_height_le_lem_26
  obtain ⟨hO, z, hz⟩ := log_height_le_lem_26
  obtain ⟨π, nat_deg_lt_fld_2, h_step_hyp_15080, h_val_lt_hyp_2, halg⟩ := h_step_hyp_37278 K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := h_step_hyp_58680 K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have h_supp_mem_hyp_54 : WittSubspaceNs64 O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have h_val_hyp_18 : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 h_step_hyp_15080
  have h_step_hyp_55788 : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 nat_deg_lt_fld_2
  have h_step_hyp_4280 := artin_galois_prop_lem_344 halg
  have h_step_hyp_5298 : ∀ u v, P'.matrix_linear_eq_lem_128 (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.matrix_linear_eq_lem_128 u v) := by
    intro u v
    simp only [Plane.matrix_linear_eq_lem_128, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := matrix_linear_ne_zero_lem_274 P' h_step_hyp_4280
  have matrix_eq_zero_lem_168 : P.matrix_linear_eq_lem_128 π z ≠ 0 := fun h => hJ' (by rw [h_step_hyp_5298, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 h_step_hyp_15080.le, z, val_mem_lem_68 O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, artinGaloisDef_288 P' a b g / g ∈ O' := by
    refine matrix_linear_mem_lem_926 h_val_hyp_18 h_step_hyp_55788 h_supp_mem_hyp_54 _ ?_ ?_
    · rw [artin_galois_eq_lem_1486, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.matrix_linear_eq_lem_128 a b by
        unfold Plane.matrix_linear_eq_lem_128; ring, div_mul_cancel₀ _ hJ', div_self h_step_hyp_55788]
      exact one_mem O'
    · rw [artin_galois_eq_lem_1486, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, deriv_prop_lem_64 P' a b g / g ∈ O' := by
    refine matrix_linear_mem_lem_926 h_val_hyp_18 h_step_hyp_55788 h_supp_mem_hyp_54 _ ?_ ?_
    · rw [artin_galois_eq_lem_960, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [artin_galois_eq_lem_960, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.matrix_linear_eq_lem_128 a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, artinGaloisDef_288 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (matrix_linear_mem_lem_1694 O' h_supp_mem_hyp_54) hA s (h_step_hyp_4280 s)
  have h2 : ∀ s, deriv_prop_lem_64 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (matrix_linear_mem_lem_1694 O' h_supp_mem_hyp_54) hB s (h_step_hyp_4280 s)
  set m := ∑ i, c i * (artinGaloisDef_288 P' a b (u i) / u i * (deriv_prop_lem_64 P' a b (v i) / v i) -
    deriv_prop_lem_64 P' a b (u i) / u i * (artinGaloisDef_288 P' a b (v i) / v i)) with hm
  have h_measurable_hyp_72 : algebraMap K _ φ = P'.matrix_linear_eq_lem_128 a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [artin_galois_eq_lem_1966 P' h_step_hyp_55788 hJ']
    ring
  have h_cont_hyp_126 : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    val_lt_lem_160 (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.matrix_linear_eq_lem_128 π z) = m := by
    rw [map_div₀, map_mul, ← h_step_hyp_5298, ← ha, ← hb, h_measurable_hyp_72]
    field_simp
  have h_step_hyp_47216 : O.valuation (φ * π / P.matrix_linear_eq_lem_128 π z) < 1 := (hlt _).1 (hm' ▸ h_cont_hyp_126)
  have hc' := h_val_lt_hyp_2 _ h_step_hyp_47216
  refine ⟨φ / P.matrix_linear_eq_lem_128 π z, ?_, (div_mul_cancel₀ φ matrix_eq_zero_lem_168).symm⟩
  rwa [show φ * π / P.matrix_linear_eq_lem_128 π z / π = φ / P.matrix_linear_eq_lem_128 π z by field_simp] at hc'

end Arithmetic2.Deduction.RationalValues
