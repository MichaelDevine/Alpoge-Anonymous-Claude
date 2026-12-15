import Proofs.SchemesCurves.ArtinGaloisNs880SchemesCurvesStruct138
import Proofs.PolynomialRings.ConvexMeasureSitesNsEq110

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.M
open Matrix PureShimura.MatrixLinearNs806 PureShimura.Z.ConvexMeasureSitesNs PadicInt
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {σ τ : LinearRecurrenceNs94} {x x' y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u w : ℕ → CoreArithmeticNs1920 D.n ℤ} {M : ℕ}
  {γ : matrixLinearDef_768 D.n}

def matrix_linear_exists_lem_470 (j : ℕ) : CoreArithmeticNs1920 n ℤ_[p] →+* CoreArithmeticNs1920 n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def separable_eq_lem_16 (N : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod N) := (Int.castRingHom _).mapMatrix
def deriv_coeff_abs_mem_lem : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma matrix_zmod_iff_lem_10 (A : CoreArithmeticNs1920 n ℤ) : matrix_linear_exists_lem_470 j (deriv_coeff_abs_mem_lem (p := p) A) = separable_eq_lem_16 _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma ideal_matrix_zmod_iff_lem {a b : CoreArithmeticNs1920 n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ matrix_linear_exists_lem_470 j a = matrix_linear_exists_lem_470 j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma matrix_eq_lem_2808 {a b : CoreArithmeticNs1920 n ℤ_[p]} (h : ∀ j, matrix_linear_exists_lem_470 j a = matrix_linear_exists_lem_470 j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma norm_iff_lem_36 {i : ℕ} {a b : CoreArithmeticNs1920 n ℤ_[p]} (l : i ≤ j) (h : matrix_linear_exists_lem_470 j a = matrix_linear_exists_lem_470 j b) : matrix_linear_exists_lem_470 i a = matrix_linear_exists_lem_470 i b :=
  ideal_matrix_zmod_iff_lem.1 fun k k' => (pow_dvd_pow _ l).trans (ideal_matrix_zmod_iff_lem.2 h k k')
lemma ideal_matrix_norm_iff_lem {a b : CoreArithmeticNs1920 n ℤ_[p]} : matrix_linear_exists_lem_470 j a = matrix_linear_exists_lem_470 j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← ideal_matrix_zmod_iff_lem, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma norm_lt_lem_110 {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : CoreArithmeticNs1920 n ℤ_[p], matrix_linear_exists_lem_470 j a = matrix_linear_exists_lem_470 j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (ideal_matrix_norm_iff_lem.1 h k k').trans_lt l
lemma idealSumDef : 0 < p ^ j := pow_pos hp.out.pos j
lemma matrix_linear_mem_of_norm_lem_8 : 0 < 3 * p ^ j := Nat.mul_pos three_pos idealSumDef
variable {a b : CoreArithmeticNs1920 D.n ℤ_[p]}
lemma mk_iff : MatrixLinearNs2044 C σ y y' a ↔ ∃ w, C.SchemesCurvesNs244 σ y y' w ∧ ∀ j, matrix_linear_exists_lem_470 j a = separable_eq_lem_16 _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (ideal_matrix_zmod_iff_lem (b := deriv_coeff_abs_mem_lem (w (p ^ j)))).trans (by rw [matrix_zmod_iff_lem_10])
omit hp in
lemma core_arithmetic_ne_zero_lem_468 (m : C.SchemesCurvesNs244 σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : MatrixLinearNs774 N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma matrix_linear_eq_of_mvpoly_poly_lem_8 (m : C.SchemesCurvesNs244 σ y y' u) (m' : C.SchemesCurvesNs244 σ y y' w) {N : ℕ} (MatrixLinearNs996 : 0 < N) : MatrixLinearNs774 N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (matrixLinearDef_1564 C).matrix_linear_eq_lem_120 m (one_mem _) ((CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem L.card_abs_eq_lem_4 dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N MatrixLinearNs996
lemma witt_subspace_dvd_lem_40 (m : C.SchemesCurvesNs244 σ y y' w) : ∃ a : CoreArithmeticNs1920 D.n ℤ_[p], ∀ j, matrix_linear_exists_lem_470 j a = separable_eq_lem_16 _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast matrix_eq_lem_450 (core_arithmetic_ne_zero_lem_468 m idealSumDef (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma core_arithmetic_eq_lem_17568 (h : MatrixLinearNs2044 C σ y y' a) (m : C.SchemesCurvesNs244 σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : CoreArithmeticNs1920 D.n ℤ} (c : MatrixLinearNs774 M (u M) A) :
    matrix_linear_exists_lem_470 j a = separable_eq_lem_16 _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (matrix_norm_iff_of_prime_lem.1 (core_arithmetic_dvd_lem_168 (matrix_linear_eq_of_mvpoly_poly_lem_8 m m' idealSumDef) (core_arithmetic_dvd_lem_168 (core_arithmetic_ne_zero_lem_468 m M0 d) (core_arithmetic_eq_lem_21510 d c))))
lemma witt_subspace_eq_lem_3436 (h : MatrixLinearNs2044 C σ y y' a) (h' : MatrixLinearNs2044 C σ y y' b) : a = b := h.elim fun _ m => matrix_eq_lem_2808 fun _ =>
  (core_arithmetic_eq_lem_17568 h m.1 idealSumDef dvd_rfl artin_galois_eq_lem_6518).trans (core_arithmetic_eq_lem_17568 h' m.1 idealSumDef dvd_rfl artin_galois_eq_lem_6518).symm
lemma artin_galois_eq_lem_122 (h : MatrixLinearNs2044 C σ x y a) (h' : MatrixLinearNs2044 C τ y y' b) : MatrixLinearNs2044 C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : MatrixLinearNs2044 C 1 y (arithmeticAction γ y) (deriv_coeff_abs_mem_lem (p := p) γ.1) :=
  mk_iff.2 ⟨_, (matrixLinearDef_1564 C).one' m g, fun _ => matrix_zmod_iff_lem_10 _⟩
lemma artin_galois_ne_zero_lem_100 (h : MatrixLinearNs2044 C σ y y' a) : ∃ b, MatrixLinearNs2044 C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := witt_subspace_dvd_lem_40 (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, matrix_eq_lem_2808 fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (separable_eq_lem_16 (p ^ j))]; exact matrix_norm_iff_of_prime_lem.1 (c _ idealSumDef)⟩
lemma matrix_linear_mem_lem_710 (h : MatrixLinearNs2044 C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma witt_subspace_eq_lem_182 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : MatrixLinearNs2044 C σ y y a) (h' : MatrixLinearNs2044 C σ (arithmeticAction γ y) (arithmeticAction γ y) b) : b * deriv_coeff_abs_mem_lem γ.1 = deriv_coeff_abs_mem_lem γ.1 * a :=
  witt_subspace_eq_lem_3436 (σ := σ) (artin_galois_eq_lem_122 (mk_one (matrix_linear_mem_lem_710 h).1 g) h' :) (artin_galois_eq_lem_122 h (mk_one (matrix_linear_mem_lem_710 h).1 g) :)
lemma witt_subspace_eq_lem_2988 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : MatrixLinearNs2044 C σ y y a) : MatrixLinearNs2044 C σ (arithmeticAction γ y) (arithmeticAction γ y) (deriv_coeff_abs_mem_lem γ.1 * (a * deriv_coeff_abs_mem_lem γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (polynomial_rings_mem_lem_224 g (matrix_linear_mem_lem_710 h).1) (inv_mem g)
  rw [matrix_linear_eq_lem_4446] at this
  exact (artin_galois_eq_lem_122 (artin_galois_eq_lem_122 this h) (mk_one (matrix_linear_mem_lem_710 h).1 g) :)
omit hp in
lemma matrix_sum_eq_lem_132 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : IsPolynomialRingsEqPred490 D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma sum_eq_lem_322 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : CoreArithmeticNs1920 n R) (x : IsPolynomialRingsEqPred490 n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma witt_subspace_eq_lem_380 (h : MatrixLinearNs2044 C σ y y' a) : Lie.MatrixLinearNs34 D.L a := by
  obtain ⟨b, -, e⟩ := artin_galois_ne_zero_lem_100 h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => matrix_eq_lem_2808 fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : separable_eq_lem_16 _ _ = separable_eq_lem_16 _ _ := matrix_norm_iff_of_prime_lem.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (idealSumDef (p := p) (j := j)) z).1
  rw [map_mul, map_mul, separable_eq_lem_16, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, sum_eq_lem_322, ← separable_eq_lem_16, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, matrix_linear_exists_lem_470, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, sum_eq_lem_322]
  exact c
omit hp in
lemma witt_subspace_exists_lem_116 (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (linear_recurrence_le_lem (C.θ M) c₀ x i) = linear_recurrence_le_lem (C.θ M) c₀ x i) : ∃ w, C.SchemesCurvesNs244 σ x x w ∧ MatrixLinearNs774 M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 LinearRecurrenceNs110 z).1 x m
  have q := (C.ex M σ M0 LinearRecurrenceNs110 z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 LinearRecurrenceNs110).1.sep _ q.2.1 _ m).1 (matrix_linear_prop_lem_1048 ((artin_galois_eq_zero_lem_948 q _).2 n) n fun i => (h i).symm.trans (artin_galois_exists_lem_230 q _ i))
  have r := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) _ _ _ _ k).2.2.1 β (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : CoreArithmeticNs1920 D.n ℤ) ▸ matrix_dvd_lem_12 (core_arithmetic_mem_lem_1012 g) c⟩
lemma witt_subspace_eq_lem_3200 {F : Subfield ℂ} (r : WittSubspaceNs42 C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : CoreArithmeticNs1920 D.n ℤ_[p], MatrixLinearNs2044 C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := witt_subspace_exists_lem_116 three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (witt_subspace_dvd_lem_40 m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (core_arithmetic_eq_of_matrix_lem_476 : Z.CoreArithmeticNs2850) : IsPolynomialRingsEqPred18 := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (witt_subspace_dvd_lem_40 m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => witt_subspace_eq_lem_3436 h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => witt_subspace_eq_lem_380, fun F y r => ?_⟩
  choose! ρ h using fun σ f => witt_subspace_eq_lem_3200 (p := p) (σ := σ) r f
  refine ⟨ρ, h, witt_subspace_eq_lem_3436 (h 1 fun _ _ => rfl) (by simpa [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => witt_subspace_eq_lem_3436 (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (artin_galois_eq_lem_122 (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := norm_lt_lem_110 (p := p) (n := D.n) e
  have LinearRecurrenceNs110 := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ matrix_linear_mem_of_norm_lem_8 LinearRecurrenceNs110).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (linear_recurrence_le_lem (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ matrix_linear_mem_of_norm_lem_8 LinearRecurrenceNs110).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((core_arithmetic_eq_of_matrix_lem_476 D C _ 0 Fin.elim0 c₀ ⟨matrix_linear_mem_of_norm_lem_8, ⟨1, LinearRecurrenceNs110, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := witt_subspace_exists_lem_116 matrix_linear_mem_of_norm_lem_8 LinearRecurrenceNs110 (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [core_arithmetic_eq_lem_17568 (h σ f) m matrix_linear_mem_of_norm_lem_8 (dvd_mul_left _ _) c, map_one, map_one]

end PureShimura.ArtinGaloisNs880.M
