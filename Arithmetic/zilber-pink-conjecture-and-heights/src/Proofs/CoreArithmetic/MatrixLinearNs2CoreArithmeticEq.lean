import Proofs.CoreArithmetic.MatrixLinearNs2IntegralNeZero
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

theorem core_arithmetic_eq_of_prime_lem_90 {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (core_arithmetic_eq_lem_23628 : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem abs_ne_zero_lem_92 (γ : ArtinGaloisNs636 H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, matrix_linear_ne_zero_lem_14]
  | succ k ih => rw [pow_succ, ih, γ.coeff_abs_exists_lem_6 hi, Nat.cast_succ, add_mul, one_mul]
theorem core_arithmetic_eq_zero_lem_946 (γ : ArtinGaloisNs636 H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.convexMeasureDef_696 i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (CoreArithmeticNs1920 n R)}
theorem matrix_mem_lem_146 (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  polynomial_rings_le_lem_1844 (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from convex_measure_eq_of_matrix_lem_154 (H := H) φ ν u ▸ core_arithmetic_mem_lem_1110 ν _) h
theorem CoreArithmeticNs654.core_arithmetic_mem_of_matrix_lem_50 (γ : CoreArithmeticNs654 H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.toArtinGaloisNs636.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs ((core_arithmetic_iff_lem_422 γ.toArtinGaloisNs636).1 h)
  rw [mvpoly_poly_eq_lem_2496 _ γ.two] at e
  have := ((γ.map φ).toArtinGaloisNs636.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (integral_ne_zero_lem_4 s).symm⟩
  exact submodule_abs_mem_lem_6 fun i p => k i _ (matrix_linear_ne_zero_lem_148 ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem CoreArithmeticNs654.card_eq_lem_12 [IsLocalRing R] [Nontrivial R'] (γ : CoreArithmeticNs654 H R) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 1 g h (matrix_eq_lem_2896 f fun a b c z => (z.map φ).ne_zero
    ((artinGaloisDef_934 e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have polynomial_rings_le_lem_1128 := core_arithmetic_mem_lem_658 (core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) a3
  have mvpoly_poly_eq_lem_1986 : φ.mapMatrix u ∈ CoreArithmeticNs3786 H Λ ⊤ (-1) := matrix_le_lem_206 φ γ.two a1
  have polynomial_rings_eq_lem_4406 : φ.mapMatrix u' ∈ CoreArithmeticNs3786 H Λ ⊤ 1 := matrix_le_lem_206 φ γ.two a2
  obtain ⟨v, v1, v2⟩ := combinatorics_graph_eq_lem_2150 γ'.toArtinGaloisNs636 mvpoly_poly_eq_lem_1986
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.statement_type_bridge core_arithmetic_eq_lem_19852 (by rw [one_mul, mul_one, combinatorics_graph_lt_lem_458]) (matrix_linear_ne_zero_lem_222 (matrix_mem_lem_146 φ polynomial_rings_le_lem_1128)) (core_arithmetic_eq_lem_3398 (matrix_mem_lem_146 φ polynomial_rings_le_lem_1128)) v1 polynomial_rings_eq_lem_4406 e1
  rw [← e2, mul_one, one_mul] at e1
  have matrix_linear_eq_lem_9940 := core_arithmetic_eq_lem_17158 γ'.toArtinGaloisNs636 polynomial_rings_eq_lem_4406 (e1 ▸ v1)
  rw [← e2, matrix_linear_eq_lem_9940, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.core_arithmetic_mem_of_matrix_lem_50 φ k a1 e) (t m polynomial_rings_le_lem_1128 e2.symm)) (γ.core_arithmetic_mem_of_matrix_lem_50 φ k a2 matrix_linear_eq_lem_9940)
end
theorem ideal_matrix_prime_iff_lem_2 {I : Ideal R} : IsIdealMemPred4 I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (artinGaloisDef_934 h a b)⟩
theorem matrix_eq_of_ideal_prime_lem (γ : CoreArithmeticNs654 H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (core_arithmetic_eq_lem_23628 : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : IsIdealMemPred4 (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← matrix_eq_lem_446 ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, core_arithmetic_eq_of_prime_lem_90 hp core_arithmetic_eq_lem_23628 e1 e2 (core_arithmetic_eq_zero_lem_946 (γ.map ψ).toArtinGaloisNs636 hi _), sub_add_cancel, ← matrix_eq_lem_446 ψ γ.two, ← map_pow, abs_ne_zero_lem_92 γ.toArtinGaloisNs636 hi]
theorem CoreArithmeticNs654.matrix_linear_prop_lem_1014 [IsLocalRing R] (γ : CoreArithmeticNs654 H R) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsCoreArithmeticExistsPred130 H R Λ) {p : ℕ} (hp : p.Prime) (core_arithmetic_eq_lem_23628 : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (CoreArithmeticNs1920 n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, IsIdealMemPred4 (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, IsIdealMemPred4 (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.card_eq_lem_12 _ matrix_linear_mem_of_mvpoly_poly_lem_134 key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem witt_subspace_eq_lem_2272 hg) (by
      rw [map_mul, ideal_matrix_prime_iff_lem_2.1 s2, ← map_mul, mul_eq_one_comm.1 witt_subspace_eq_lem_3180, map_one])
    exact ⟨_, mul_mem s1 r1, ideal_matrix_prime_iff_lem_2.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, witt_subspace_eq_lem_3180, one_mul])⟩
  intro i a p1 p2 core_arithmetic_ne_zero_lem_70
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 core_arithmetic_ne_zero_lem_70)
  obtain ⟨r, r1, r2⟩ := h _ (matrix_linear_le_lem_2054 (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (matrix_eq_of_ideal_prime_lem γ ψ hp core_arithmetic_eq_lem_23628 ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem core_arithmetic_eq_lem_8442 (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) : IsMatrixLinearExistsPred404 := fun n l H σ => by
  obtain ⟨c, hc⟩ := finrank_submodule_le_lem_28 matrix_linear_mem_of_mvpoly_poly_lem_134 σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, IsIdealMemPred4 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.matrix_linear_prop_lem_1014 (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
