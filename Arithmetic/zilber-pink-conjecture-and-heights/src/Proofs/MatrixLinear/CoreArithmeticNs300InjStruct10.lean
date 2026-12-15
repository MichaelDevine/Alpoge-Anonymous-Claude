import Proofs.MatrixLinear.CoreArithmeticNs300PolynomialRingsNs1928

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset
variable {n : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
theorem InjStruct10 (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra ℚ Z) (_ : StarRing Z) (_ : Algebra Z R) (_ : IsScalarTower ℚ Z R) (_ : StarModule Z R)
      (_ : Z →+* ℂ), Function.Injective (algebraMap Z R) ∧ ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x := by
  let Z := Subalgebra.center ℝ R
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal Z
  letI : Algebra Z R := ⟨Z.val.toRingHom, fun z x => (Subalgebra.mem_center_iff.1 z.2 x).symm, fun _ _ => rfl⟩
  letI : StarRing Z := {
    star z := ⟨star z.1, Subalgebra.mem_center_iff.2 fun x => by simpa using congrArg star (Subalgebra.mem_center_iff.1 z.2 (star x)).symm⟩
    star_involutive z := Subtype.ext (star_star _)
    star_mul x y := Subtype.ext (star_mul _ _)
    star_add x y := Subtype.ext (star_add _ _) }
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun z x => (star_mul _ _).trans
    (Subalgebra.mem_center_iff.1 (star z).2 _)⟩, (IsAlgClosed.lift (R := ℝ) (S := Z ⧸ 𝔪) (M := ℂ)).toRingHom.comp (Ideal.Quotient.mk 𝔪),
    Subtype.val_injective, fun x h => ⟨⟨x, Subalgebra.mem_center_iff.2 h⟩, rfl⟩⟩
theorem matrix_linear_prop_of_matrix_lem (f : MatrixLinearNs2076 ψ a e A C U Ψ) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ), S.Finite ∧ S'.Finite ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    ArtinGaloisNs3002 ψ a κ → ArtinGaloisNs1916 q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, CoreArithmeticNs2008, artinGaloisDef_152, UniformBounds⟩ := f.le
  obtain ⟨e1, e2, polynomialRingsDef_244⟩ := f.complexAnalyticDef_42
  obtain ⟨_, b, b', ν, hb, n1, polynomial_rings_not_lem_24⟩ := f.fx.nu_2
  obtain ⟨IsNormNormLePred, c, c', hc, -⟩ := abs_le_lem_2302 f.nd
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have discrDef_14 : ∀ x ∈ C₀, matrix_linear_le_lem_12 ψ x ∈ C₀ := fun x p => ⟨f.discrDef_14 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (matrix_linear_le_lem_12 ψ) (show e * x * e = x from p.2)⟩
  obtain ⟨_, d, hd, d0⟩ := linear_recurrence_exists_lem_102 (U := C₀) (matrix_linear_le_lem_12 ψ) discrDef_14 sk.mvpoly_poly_det_exists_lem_2 (fun x y => by rw [← sk.mvpoly_poly_eq_lem_4, sk.mul, sk.mvpoly_poly_det_exists_lem_2]) fun x p h => by_contra fun z =>
    (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (discrDef_14 x p)))
  have polynomial_rings_lt_lem_158 : ∀ i, 0 < (matrix_linear_le_lem_12 ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (matrix_linear_le_lem_12 ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd polynomial_rings_lt_lem_158
  have h_step_hyp_906 : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.polynomialRingsDef_124 y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.polynomialRingsDef_124 y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.polynomialRingsDef_124 y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.polynomialRingsDef_124 y p).2, ← mul_assoc, this]⟩
  have MatrixLinearNs922 : ∀ x, ∑ i, d i * x * w i • matrix_linear_le_lem_12 ψ (d i) ∈ A := fun x => linear_recurrence_mem_of_submodule_lem_8 f.nd fun y p => (hd.polynomialRingsDef_124 (h_step_hyp_906 y p) x).symm
  have h_le_hyp_2858 : ∀ i, d i ∈ B a ∧ w i • matrix_linear_le_lem_12 ψ (d i) ∈ B a := fun i => ⟨CoreArithmeticNs2008 (hd.m i).1, CoreArithmeticNs2008 (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1⟩ := mvpoly_poly_card_le_lem_2 fun i : (Fin IsNormNormLePred ⊕ Fin IsNormNormLePred) × Fin n × Fin n => i.1.elim c c' i.2.1 i.2.2
  choose c₂ c2 norm_le_lem_26 using fun i : Fin n × Fin n => witt_subspace_eq_of_mvpoly_poly_lem (Ψ i.1 i.2)
  refine ⟨{1, ∑ i, w i • matrix_linear_le_lem_12 ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • matrix_linear_le_lem_12 ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), Set.toFinite _, Set.toFinite _, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (h_le_hyp_2858 i).2 (h_le_hyp_2858 i).1, hb.m i, (B a).mul_mem (hb.m' i) (polynomial_rings_not_lem_24 a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, MatrixLinearNs922 _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 val_iff_lem_160 hS hS' N g u MatrixLinearNs996 eg h_step_hyp_16918 g1 g2 coreArithmeticDef_2204 mvpolyPolyDef_420
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, artin_galois_eq_of_matrix_lem⟩ := InjStruct10 R
  obtain ⟨s, π, t, hT⟩ := mvpolyPolyDef_720 f.fx hb n1 polynomial_rings_not_lem_24 k inj artin_galois_eq_of_matrix_lem
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans val_iff_lem_160
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) MatrixLinearNs996
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.matrix_linear_le_lem_2338, t.matrix_linear_le_lem_2338, trace_mul_comm]
  have MatrixLinearNs352 : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.val_lt_lem_128
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have PolynomialRingsNs1402 : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using MatrixLinearNs352 _ (mul_mem (hS' y p) m)
  have PolynomialRingsNs736 : ∀ (z : Fin IsNormNormLePred → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have h_mem_hyp_3274 : ∀ (i : Fin IsNormNormLePred ⊕ Fin IsNormNormLePred) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans val_iff_lem_160
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, linear_recurrence_eq_lem_166, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.sum_eq_of_submodule_lem_8 fun y p => (sc (CoreArithmeticNs2008 (f.polynomialRingsDef_124 y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • matrix_linear_le_lem_12 ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • matrix_linear_le_lem_12 ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have PolynomialRingsNs244 : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.mvpolyPolyIdealDef_138 (P x), ← ex _ fun y p => ?_]
    · refine PolynomialRingsNs736 _ 3 fun j => ?_
      convert PolynomialRingsNs1402 _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (h_le_hyp_2858 _).1 (mul_mem cm.2 (h_le_hyp_2858 _).2), k.mul cm.2 (h_le_hyp_2858 _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • matrix_linear_le_lem_12 ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • matrix_linear_le_lem_12 ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.core_arithmetic_eq_lem_20328 (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (h_step_hyp_906 y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (CoreArithmeticNs2008 (f.polynomialRingsDef_124 y p).1) (h_le_hyp_2858 _).2,
      k.mul (h_le_hyp_2858 _).1 (CoreArithmeticNs2008 (f.polynomialRingsDef_124 y p).1)] using this
  have h_mem_hyp_852 : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem h_step_hyp_16918 _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have polynomialRingsDef_228 : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (PolynomialRingsNs244 _ (r.st u h_step_hyp_16918).1) h_mem_hyp_852) (nsmul_mem (mul_mem (PolynomialRingsNs244 1 (one_mem _)) h_step_hyp_16918) q))
    have := matrix_linear_eq_of_sum_lem_48 r.core_arithmetic_eq_lem_17954 r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨polynomial_rings_lt_lem_158 i, (mvpolyPolyDef_420 _ (hd.m i).1 (hd.m i).2).1, (mvpolyPolyDef_420 _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.prod_eq_of_matrix_sum_lem (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (h_le_hyp_2858 _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (h_le_hyp_2858 _).2 (h_le_hyp_2858 _).1, map_smul, k.st (h_le_hyp_2858 _).1] using matrix_linear_mem_of_mvpoly_poly_lem_134 _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have h_eq_hyp_7516 := mul_pos (pow_pos q0 8) MatrixLinearNs996
  have IsSubmoduleAbsExistsPred82 : ∀ {x}, Commute x g → Commute x u := fun h => matrix_linear_eq_lem_11028 h_eq_hyp_7516 (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have val_exists_lem_42 : u * κ e = u := (sub_eq_zero.1 (matrix_linear_eq_lem_11028 h_eq_hyp_7516 (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at coreArithmeticDef_2204))).symm
  have tot_deg_le_lem_164 := ex u fun y p => by
    have h1 := IsSubmoduleAbsExistsPred82 (polynomialRingsDef_228 e ⟨polynomialRingsDef_244, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (IsSubmoduleAbsExistsPred82 (polynomialRingsDef_228 _ (h_step_hyp_906 y p e ⟨polynomialRingsDef_244, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (CoreArithmeticNs2008 (f.polynomialRingsDef_124 y p).1) (CoreArithmeticNs2008 polynomialRingsDef_244), mul_assoc, h1.eq, val_exists_lem_42, ← k.mul (CoreArithmeticNs2008 (f.polynomialRingsDef_124 y p).1) (CoreArithmeticNs2008 polynomialRingsDef_244), ← (f.polynomialRingsDef_124 y p).2,
      k.mul (CoreArithmeticNs2008 polynomialRingsDef_244) (CoreArithmeticNs2008 (f.polynomialRingsDef_124 y p).1), ← mul_assoc, val_exists_lem_42] at h2
  have core_arithmetic_le_lem_1694 : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← tot_deg_le_lem_164, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (PolynomialRingsNs1402 _ (.inr (.inl ⟨l, rfl⟩)) u h_step_hyp_16918) (h_mem_hyp_3274 (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + IsPolynomialRingsExistsPred102 (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (core_arithmetic_le_lem_1694 i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (core_arithmetic_le_lem_1694 i j) q) this
  have core_arithmetic_mem_lem_248 : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := artin_galois_eq_of_matrix_lem (κ a) (k.artin_galois_eq_of_matrix_lem _ fun y p => (k.mul p core_arithmetic_mem_lem_248).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul core_arithmetic_mem_lem_248 p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl core_arithmetic_mem_lem_248 x).1, ← (t.sl core_arithmetic_mem_lem_248 x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * IsPolynomialRingsExistsPred102 (s x) = -l • IsPolynomialRingsExistsPred102 (s x) := fun x => by
    simpa only [map_mul, matrix_eq_lem_1210, matrix_linear_eq_lem_2776, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st core_arithmetic_mem_lem_248, f.fx.as, map_neg])] using congrArg IsPolynomialRingsExistsPred102 (a1 x).1
  have matrix_linear_le_lem_2040 : ∀ x y, s x * IsPolynomialRingsExistsPred102 (s y) = 0 := fun x y => by
    refine (((f.fx.polynomialRingsDef_528 a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (matrix_linear_eq_lem_11028 two_pos ?_)
    have := mul_assoc (s x) (up Z a) (IsPolynomialRingsExistsPred102 (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have polynomial_rings_le_lem_1078 : ∀ x y, IsPolynomialRingsExistsPred102 (s x) * s y = 0 := fun x y => by simpa only [map_mul, core_arithmetic_eq_lem_14122, map_zero] using congrArg IsPolynomialRingsExistsPred102 (matrix_linear_le_lem_2040 x y)
  have polynomialRingsDef_692 : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.matrix_linear_le_lem_2338, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + IsPolynomialRingsExistsPred102 (s x)).det = star (1 + s x).det := by
    rw [show 1 + IsPolynomialRingsExistsPred102 (s x) = IsPolynomialRingsExistsPred102 (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := matrix_det_eq_lem_276 core_arithmetic_le_lem_1694 (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((matrix_linear_eq_of_sum_lem_48 r.core_arithmetic_eq_lem_17954 r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.cen _ fun _ => (Algebra.commutes _ _).symm).1, (r.cen _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.mvpoly_poly_eq_lem, ← t.prop_fld_2304, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using matrix_linear_mem_of_mvpoly_poly_lem_134 _ (.inl (.inl rfl)) 2
  have matrix_linear_eq_lem_9940 : 1 + s x + IsPolynomialRingsExistsPred102 (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + IsPolynomialRingsExistsPred102 (s u)) := by
    simp only [← hx, map_nsmul]; module
  have coreArithmeticDef_1180 : s x * up Z e = s x := by rw [← (t.sl (CoreArithmeticNs2008 polynomialRingsDef_244) x).2, ← hx, smul_mul_assoc, val_exists_lem_42]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (r.cen _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := artin_galois_eq_of_matrix_lem ↑v⁻¹ fun y => Commute.units_inv_right (core_arithmetic_eq_lem_15176 ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← core_arithmetic_eq_lem_15176, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + IsPolynomialRingsExistsPred102 (s u))) rfl (by rw [matrix_linear_eq_lem_9940, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (matrix_linear_le_lem_2040 x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have log_sum_prod_exists_lem := congrArg IsPolynomialRingsExistsPred102 m1
      simp only [map_mul, map_add, map_one] at log_sum_prod_exists_lem
      rw [map_add, map_add, sk.mvpoly_poly_eq_lem, ← t.prop_fld_2304, show matrix_linear_le_lem_12 ψ (s x) = IsPolynomialRingsExistsPred102 (s (star x)) by rw [t.prop_fld_2304, polynomial_rings_eq_lem_6472, core_arithmetic_eq_lem_14122]]
      linear_combination (norm := noncomm_ring) m1 + log_sum_prod_exists_lem + matrix_linear_le_lem_2040 (star x) x + polynomial_rings_le_lem_1078 (star x) x) (by
      have := congrArg IsPolynomialRingsExistsPred102 coreArithmeticDef_1180
      rw [map_mul, matrix_eq_lem_1210] at this
      linear_combination (norm := noncomm_ring) -coreArithmeticDef_1180 - this) fun y p h => by
      have := sc (CoreArithmeticNs2008 p) (hx ▸ (IsSubmoduleAbsExistsPred82 (polynomialRingsDef_228 y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [matrix_eq_lem_1210] using this.map IsPolynomialRingsExistsPred102)
  have bG : IsPolynomialRingsExistsPred102 (PolynomialRingsNs1928 Ψ (1 + s x + IsPolynomialRingsExistsPred102 (s x))) = PolynomialRingsNs1928 Ψ (1 + s x + IsPolynomialRingsExistsPred102 (s x)) := by
    rw [witt_subspace_eq_lem_746, map_add, map_add, map_one, core_arithmetic_eq_lem_14122, add_right_comm]
  obtain ⟨y, h_val_hyp_172, IsWittSubspaceLtPred50⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ PolynomialRingsNs1928 Ψ (1 + s x + IsPolynomialRingsExistsPred102 (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y h_val_hyp_172 IsWittSubspaceLtPred50 using fun i => (norm_le_lem_26 i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + IsPolynomialRingsExistsPred102 (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v core_arithmetic_eq_lem_15176 using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans val_iff_lem_160
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (h_val_hyp_172 _) _, ?_⟩
    rw [matrix_linear_eq_lem_9940]
    nth_rw 2 [← f.mvpoly_poly_eq_lem]
    ext i j
    refine matrix_linear_eq_lem_11028 (c2 (i, j)) ((IsWittSubspaceLtPred50 (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ _), ← core_arithmetic_eq_lem_15176, ← mul_assoc, ← pow_succ']
    rfl
  generalize PolynomialRingsNs1928 Ψ (1 + s x + IsPolynomialRingsExistsPred102 (s x)) = G at h1 h2 h3 h4 bG IsWittSubspaceLtPred50
  have aG := h3 a artinGaloisDef_152
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have coreArithmeticDef_1832 : star (π G) = π (matrix_linear_le_lem_12 ψ G) := by rw [← t.prop_fld_1730 aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [IsWittSubspaceLtPred50, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [coreArithmeticDef_1832, ← t.pm (sk.polynomialRingsDef_124 (by rw [matrix_linear_eq_lem_2800, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.sum_eq_of_submodule_lem_8 (X := y) fun z p => matrix_linear_eq_lem_11028 (mul_pos (pow_pos q0 2) MatrixLinearNs996) (by
      simpa only [IsWittSubspaceLtPred50, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.polynomialRingsDef_124 z p).1).symm.eq)]
    refine PolynomialRingsNs736 _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (h_mem_hyp_3274 (.inr i) j l) (h_val_hyp_172 l j)
  · have : π (IsPolynomialRingsExistsPred102 (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.mvpolyPolyIdealDef_138 1, ← t.pm (polynomialRingsDef_692 1), ← mul_assoc, matrix_linear_le_lem_2040, zero_mul, map_zero]
    rw [← t.pu (CoreArithmeticNs2008 polynomialRingsDef_244), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (polynomialRingsDef_692 x)), map_add, p1,
      t.mvpolyPolyIdealDef_138, eg, hx]
  · rw [← t.pu (CoreArithmeticNs2008 p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (CoreArithmeticNs2008 p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, core_arithmetic_eq_lem_15176, complexAnalyticDef_58⟩ := h4 j y p
  have h_eq_hyp_2044 := congrArg IsPolynomialRingsExistsPred102 complexAnalyticDef_58
  simp only [map_mul, polynomial_rings_eq_lem_6472, bG, matrix_eq_lem_1210, map_sum, matrix_linear_eq_lem_2776] at h_eq_hyp_2044
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [coreArithmeticDef_1832, ← t.pu (UniformBounds j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (UniformBounds j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) complexAnalyticDef_58 h_eq_hyp_2044, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (UniformBounds j _ (core_arithmetic_eq_lem_15176 i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (core_arithmetic_eq_lem_15176 i)

end PureShimura.CoreArithmeticNs300
