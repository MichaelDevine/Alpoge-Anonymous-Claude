import Proofs.CombinatoricsGraph.MatrixLinearNs2CombinatoricsGraphNs1052
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

theorem matrix_eq_lem_2098 {M : CoreArithmeticNs1920 n A} (h : MatrixLinearNs2814 H.L (A.subtype.mapMatrix M)) : MatrixLinearNs2814 H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := artinGaloisDef_934 (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, PureShimura.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem matrix_exists_lem_296 (γ : ArtinGaloisNs636 H R) (γ' : ArtinGaloisNs636 H A) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ CoreArithmeticNs3786 H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : CoreArithmeticNs1920 n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (core_arithmetic_iff_lem_422 γ).1 h
  refine (matrix_eq_lem_1388 A γ'.two _).le ⟨M, (core_arithmetic_iff_lem_422 γ').2 ⟨matrix_eq_lem_2098 h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem core_arithmetic_mem_lem_474 (γ : ArtinGaloisNs636 H R) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [MatrixLinearNs342] using artinGaloisDef_934 (matrix_eq_zero_lem_214 γ h (H.wt a)) a a
theorem card_norm_le_of_matrix_lem_2 (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem CoreArithmeticNs654.core_arithmetic_mem_lem_1198 (γ' : CoreArithmeticNs654 H A) {u t : CoreArithmeticNs1920 n R} (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ CoreArithmeticNs3786 H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := coeff_iff_lem_50.1 ht
  have h1 : artin_galois_eq_lem_1714 H v ∈ T H A := γ.tor (matrix_linear_ne_zero_lem_616 v) (matrix_linear_eq_lem_11394 v) (matrix_linear_mem_lem_1052 (Set.mem_singleton _) _) fun i => by
    simpa [artin_galois_eq_lem_1714, core_arithmetic_mem_lem_474 γ.toArtinGaloisNs636 hu] using e i i
  obtain ⟨t', t1, t2⟩ := matrix_linear_exists_lem_478 h1
  refine ⟨matrix_exists_lem_296 γ.toArtinGaloisNs636 γ'.toArtinGaloisNs636 hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact card_norm_le_of_matrix_lem_2 e (matrix_linear_mem_lem_2114 γ'.two (matrix_linear_ne_zero_lem_222 (Λ := Λ) t1)) a b
theorem core_arithmetic_exists_lem_974 {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : CoreArithmeticNs654 H O.toSubring) {g : CoreArithmeticNs1920 n K}
include γ'
theorem CoreArithmeticNs654.matrix_lt_lem (hi : H.wt i ≠ 0) (linear_recurrence_eq_lem_486 : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, MatrixLinearNs510 H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.tensorPower ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have polynomial_rings_eq_lem_3548 : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := matrix_linear_ne_zero_lem_768 e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.artin_galois_exists_lem_268 i j hi e
  obtain ⟨r, r1, r2⟩ := core_arithmetic_exists_lem_974 hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) polynomial_rings_eq_lem_3548)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.mvpoly_poly_eq_lem γ.toArtinGaloisNs636 (IsUnit.of_mul_eq_one r r2) a.1 b a polynomial_rings_eq_lem_4406
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (matrix_linear_le_lem_2054 hi linear_recurrence_eq_lem_486 (one_mem _)) (matrix_linear_le_lem_2054 hj (artin_galois_mem_lem_760 e linear_recurrence_eq_lem_486) (neg_mem mvpoly_poly_eq_lem_1986)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, matrix_linear_eq_lem_7682 γ.toArtinGaloisNs636 hj, mul_one]
theorem CoreArithmeticNs654.matrix_exists_lem_156 (hμ : PolynomialRingsNs1660 H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := SchemesCurvesNs32 γ.toArtinGaloisNs636 γ.submodule_eq_lem_354 (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = artin_galois_eq_lem_1714 H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [matrix_linear_eq_lem_3598, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, matrix_linear_eq_lem_1886]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, matrix_linear_mem_lem_2716 t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi linear_recurrence_eq_lem_486 e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, matrix_linear_eq_lem_8562]
  generalize (complex_analytic_eq_lem_4 t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (matrix_linear_le_lem_2054 hi linear_recurrence_eq_lem_486 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [matrix_linear_ne_zero_lem_14, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', linear_recurrence_eq_lem_500, f⟩ := γ'.matrix_lt_lem hi linear_recurrence_eq_lem_486 e a ha
  refine ⟨complex_analytic_eq_lem_4 t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem linear_recurrence_eq_lem_500 hk, rfl⟩, ?_⟩
  rw [← matrix_linear_eq_lem_1886, mul_assoc (artin_galois_eq_lem_1714 H t) (artin_galois_eq_lem_1714 H _), ← mul_assoc (x H j _), ← matrix_linear_eq_lem_13710, f, matrix_linear_iff_lem_662]
  simp only [mul_assoc]
theorem CoreArithmeticNs654.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.matrix_exists_lem_156 (core_arithmetic_eq_lem_14434 γ'.submodule_eq_lem_354) hg
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_162 (γ'.map O.toSubring.subtype).toArtinGaloisNs636 d
  obtain ⟨p, q⟩ := γ'.core_arithmetic_mem_lem_1198 a b fun s r => by
    rw [← mul_one (u * t), ← linear_recurrence_eq_lem_500, ← mul_assoc]
    exact card_norm_le_of_matrix_lem_2 h (matrix_linear_mem_lem_2114 γ'.two linear_recurrence_eq_lem_486) s r
  exact mul_mem (mul_mem (matrix_linear_le_lem_2096 p) (matrix_linear_ne_zero_lem_222 q)) d
end

theorem core_arithmetic_eq_lem_19030 : IsMatrixLinearExistsPred484 := fun n l H σ => by
  obtain ⟨c, hc⟩ := MatrixLinearStruct130 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.tensor_liouville_prop_lem_2
  exact ⟨γ'.int hg, γ'.matrix_exists_lem_156 (core_arithmetic_eq_lem_14434 σ) hg⟩

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
