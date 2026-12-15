import Proofs.MatrixLinear.MMvpolyPolySupp

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.M
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.Z.ConvexMeasureSitesNs
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {S : CoreArithmeticNs3786 p → (LinearRecurrenceNs94 → CoreArithmeticNs1920 D.n ℤ_[p]) → CoreArithmeticNs1920 D.n ℂ} {u : CoreArithmeticNs3786 p}
  {ρ ρ' : LinearRecurrenceNs94 → CoreArithmeticNs1920 D.n ℤ_[p]} {y : IsPolynomialRingsEqPred490 D.n ℝ} {θ θ' : IsPolynomialRingsEqPred490 D.n ℂ} {b : Finset ℂ}

lemma matrix_eq_lem_502 (a b : CoreArithmeticNs1920 n ℤ_[p]) : matrix_linear_prop_lem_28 (a * b) = matrix_linear_prop_lem_28 a * matrix_linear_prop_lem_28 b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma cont_deriv_eq_lem_4 {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma core_arithmetic_le_lem_1050 {σ : LinearRecurrenceNs94} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma norm_prop_of_cont_deriv_lem (r : u.CoreArithmeticNs42 ∅ ρ) (a : u.PolynomialRingsNs410 b) : u.CoreArithmeticNs42 b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (core_arithmetic_le_lem_1050 s) τ (core_arithmetic_le_lem_1050 t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (core_arithmetic_le_lem_1050 s)⟩⟩
lemma polynomial_rings_exists_lem_598 (r : u.CoreArithmeticNs42 ∅ ρ) (j : ℕ) : ∃ b, u.PolynomialRingsNs410 b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → matrix_linear_exists_lem_470 j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (ideal_matrix_norm_iff_lem.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma core_arithmetic_eq_lem_9248 {g : CoreArithmeticNs1920 D.n ℂ} (i : IsUnit g) (a : MatrixLinearNs2814 D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  matrix_inj_exists_lem D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma deriv_sum_eq_of_coeff_lem (s : MatrixLinearNs1454 S) (r : u.CoreArithmeticNs42 ∅ ρ) (a : ∀ σ ∈ u.G ∅, MatrixLinearNs2814 D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have matrix_linear_prop_of_mvpoly_poly_lem_276 : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : CoreArithmeticNs1920 D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : CoreArithmeticNs1920 D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, sum_eq_lem_322, sum_prod_eq_lem_184, this]
  have linear_recurrence_eq_lem_486 : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (matrix_linear_prop_of_mvpoly_poly_lem_276 _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (artin_galois_eq_lem_9362 PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : CoreArithmeticNs1920 D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [matrix_linear_prop_of_mvpoly_poly_lem_276, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314,
        e, ← sum_prod_eq_lem_184 Polynomial.C, ← sum_eq_lem_322, ← matrix_sum_eq_lem_132, ← matrix_sum_eq_lem_132, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine matrix_linear_exists_of_matrix_lem_38 D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, linear_recurrence_eq_lem_486, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma mvpoly_poly_tot_deg_le_lem_236 {A : CoreArithmeticNs1920 n ℤ} {α : CoreArithmeticNs1920 n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : matrixMatrixDef_106 A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma artin_galois_eq_lem_8370 (fn : IsZetaLseriesExistsPred2) {σ : LinearRecurrenceNs94} {α : CoreArithmeticNs1920 D.n ℚ} {A : CoreArithmeticNs1920 D.n ℤ} {q : ℚ} (hA : matrixMatrixDef_106 A = q • α) (i : D.Hom D α) {a a' : CoreArithmeticNs1920 D.n ℤ_[p]}
    (m : MatrixLinearNs2044 C σ y y a) (m' : MatrixLinearNs2044 C σ (submoduleMatrixMatrixDef_2 α *ᵥ y) (submoduleMatrixMatrixDef_2 α *ᵥ y) a') :
    ∃ β B, matrixMatrixDef_106 B = q • β ∧ D.Hom D β ∧ submoduleMatrixMatrixDef_2 α *ᵥ y = submoduleMatrixMatrixDef_2 β *ᵥ y ∧ a' * deriv_coeff_abs_mem_lem A = deriv_coeff_abs_mem_lem B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : CoreArithmeticNs3900 w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : CoreArithmeticNs3900 w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := matrix_inj_eq_lem_12 l
  rw [matrix_eq_lem_62 w' fun _ => A₀, matrix_eq_lem_62 (fun _ => B₀) w, core_arithmetic_eq_of_matrix_lem_304, core_arithmetic_eq_of_matrix_lem_304, matrixMatrixDef_106, matrixMatrixDef_106, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    matrix_linear_eq_of_ideal_lem d0] at e1
  have e2 : artinGaloisDef_8 (fun N => w' N * A) = injDef_100 (q • β) * artinGaloisDef_8 w := by
    rw [matrix_eq_lem_62 w' fun _ => A, core_arithmetic_eq_of_matrix_lem_304, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := matrix_linear_exists_of_coprime_lem_2 ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [matrix_eq_lem_62 (fun N => w' N * A) v, e2, mul_assoc, ← matrix_eq_lem_62, matrix_inj_eq_lem_12 (v := fun _ => 1) fun N p => matrix_eq_lem_2002 (o N p), core_arithmetic_eq_lem_19852, mul_one])
  rw [hB, ← core_arithmetic_eq_of_matrix_lem_304, ← matrix_eq_lem_62] at e2
  exact ⟨β, B, hB.symm, j, e, matrix_eq_lem_2808 fun j => by
    rw [map_mul, map_mul, r, r', matrix_zmod_iff_lem_10, matrix_zmod_iff_lem_10, ← map_mul, ← map_mul]
    exact matrix_norm_iff_of_prime_lem.1 ((matrix_zmod_iff_lem_18 (c'.mul (.const A)) ((CoreArithmeticNs3900.const B).mul c)).2 e2 _ idealSumDef)⟩
lemma polynomial_rings_eq_lem_5740 (fn : IsZetaLseriesExistsPred2) (s : MatrixLinearNs1454 S) {q : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} (h : CoreArithmeticNs3762.ArtinGaloisNs3002 D D q α) (v : Val C S u y θ) (v' : Val C S u (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have witt_subspace_eq_lem_336 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 m)
  have IsMvpolyPolyCardExistsPred10 : ∀ β B, matrixMatrixDef_106 B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖submoduleMatrixMatrixDef_2 β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * submoduleMatrixMatrixDef_2 β k l := by simpa [submoduleMatrixMatrixDef_2] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (submoduleMatrixMatrixDef_2 β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (submodule_abs_mem_lem_16 j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖submoduleMatrixMatrixDef_2 α *ᵥ y‖)) + q * (K * (1 + ‖submoduleMatrixMatrixDef_2 α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_exists_lem_598 r N
  obtain ⟨b', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := polynomial_rings_exists_lem_598 r' N
  have al : u.PolynomialRingsNs410 (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (mvpoly_poly_eq_lem_1986 a) (polynomial_rings_eq_lem_3516 a)
  have c := s.val_exists_lem_92 u _ ρ ρ' (matrix_linear_prop_lem_28 (deriv_coeff_abs_mem_lem A)) (norm_prop_of_cont_deriv_lem r al) (norm_prop_of_cont_deriv_lem r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := artin_galois_eq_lem_8370 fn hA i (k σ (core_arithmetic_le_lem_1050 g)) (k' σ (core_arithmetic_le_lem_1050 g))
    have z : β.det ≠ 0 := fun z => a0 ((mvpoly_poly_tot_deg_le_lem_236 witt_subspace_eq_lem_336 hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, deriv_coeff_abs_mem_lem, ← RingHom.map_det, ← RingHom.map_det, (mvpoly_poly_tot_deg_le_lem_236 witt_subspace_eq_lem_336 h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (witt_subspace_eq_lem_380 (k' σ (core_arithmetic_le_lem_1050 g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (matrix_linear_exists_lem_470 N) e2
    rw [map_mul, map_mul, polynomial_rings_eq_lem_4406 σ (core_arithmetic_le_lem_1050 g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      polynomial_rings_exists_lem_690 σ (core_arithmetic_le_lem_1050 g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, matrix_zmod_iff_lem_10, matrix_zmod_iff_lem_10] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (matrix_norm_iff_of_prime_lem.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (IsMvpolyPolyCardExistsPred10 _ _ hA i a0 k l) (e1 ▸ IsMvpolyPolyCardExistsPred10 _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← matrix_eq_lem_502, ← matrix_eq_lem_502, e2]
  rw [t, t', show (matrix_linear_prop_lem_28 (deriv_coeff_abs_mem_lem A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact core_arithmetic_eq_lem_9248 (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (artin_galois_eq_lem_9362 _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma polynomial_rings_eq_lem_6692 (s : MatrixLinearNs1454 S) {u' : CoreArithmeticNs3786 p} {τ : LinearRecurrenceNs94} {y' : IsPolynomialRingsEqPred490 D.n ℝ} {a : CoreArithmeticNs1920 D.n ℤ_[p]} (i : MatrixLinearNs62 u u' τ) (m : MatrixLinearNs2044 C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (matrix_linear_prop_lem_28 a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := artin_galois_ne_zero_lem_100 m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.CoreArithmeticNs42 ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (norm_lt_lem_110 p).elim fun j q => (polynomial_rings_exists_lem_598 r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.val_exists_lem_92 u' ∅ _ ρ' (matrix_linear_prop_lem_28 a) r1 r' fun σ _ => by rw [← matrix_eq_lem_502, ← matrix_eq_lem_502, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => witt_subspace_eq_lem_3436
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      artin_galois_eq_lem_122 (artin_galois_eq_lem_122 m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from matrix_sum_eq_lem_132 τ.toRingHom θ] at c
  exact core_arithmetic_eq_lem_9248 ((witt_subspace_eq_lem_380 m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (artin_galois_eq_lem_9362 (u'.j.comp PadicInt.Coe.ringHom) (witt_subspace_eq_lem_380 m).2) c

omit hp in
theorem polynomial_rings_exists_lem_142 : IsSchemesCurvesEqPred354 := fun fn _ rep inr tensor_liouville_eq_lem_352 D C p _ S s => by
  have ex : ∀ (u : CoreArithmeticNs3786 p) y, WittSubspaceNs42 C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.CoreArithmeticNs42 ∅ ρ := ⟨by simp [CoreArithmeticNs3786.PolynomialRingsNs410], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (deriv_sum_eq_of_coeff_lem s r' fun σ g => (witt_subspace_eq_lem_380 (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => matrix_inj_exists_lem D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n val_fld_3528 => ?_⟩⟩
  · simpa [t, t'] using s.val_exists_lem_92 u ∅ ρ ρ' 1 r r' fun σ g => by rw [witt_subspace_eq_lem_3436 (k σ g) (k' σ g), one_mul, mul_one]
  · rw [polynomial_rings_eq_lem_6692 s j m v v', n Q i, ← mvpoly_poly_supp_le_lem_98]; rfl
  · rw [polynomial_rings_eq_lem_5740 fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (matrixDef_478 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrix_inj_exists_lem D.mem))
  obtain ⟨P, hP⟩ : ∃ P : MatrixLinearNs2040 D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (mvpoly_poly_supp_le_lem_98 _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := cont_deriv_eq_lem_4 u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) val_fld_3528
  obtain ⟨η', e1, h1⟩ := s.cont_deriv_eq_lem_4 u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := tensor_liouville_eq_lem_352 D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (arithmeticAction γ y') ⟨polynomial_rings_mem_lem_224 g v.1.1, v.1.2.1, fun i j => (core_arithmetic_eq_lem_20128 (core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := polynomial_rings_eq_lem_5740 (α := CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) fn s ⟨one_pos, (core_arithmetic_mem_lem_410 g).2.2, _, (core_arithmetic_mem_lem_410 (inv_mem g)).2.2, (matrix_linear_eq_lem_8980 γ).2, (matrix_linear_eq_lem_8980 γ).1, fun i j =>
    ⟨by simp, by simp [submoduleDef_162]⟩⟩ v ((core_arithmetic_mem_lem_614 γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end PureShimura.ArtinGaloisNs880.M
