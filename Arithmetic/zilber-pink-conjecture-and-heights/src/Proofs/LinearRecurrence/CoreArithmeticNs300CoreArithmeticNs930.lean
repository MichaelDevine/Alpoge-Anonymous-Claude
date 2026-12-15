import Proofs.MatrixLinear.CoreArithmeticNs300MatrixCardStruct8

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset
variable {n Q : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
  {S S' : Set (M n ℚ)}
def CoreArithmeticNs930 (Q : ℕ) (A : Subalgebra ℚ (M n ℚ)) : Prop := ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, LinearRecurrenceNs138 A.toSubmodule b b' ∧ ∀ i, MatrixLinearNs1188 7 Q (b i) ∧ MatrixLinearNs1188 7 Q (b' i)
variable (g₀ : CoreArithmeticNs1418.ContainsSpecialLinear Q) (h_eq_hyp_8096 : n * n ≤ Q) (lin : MatrixCardStruct8)
include g₀ h_eq_hyp_8096 lin
theorem artin_galois_le_lem_46 (f : MatrixLinearNs2076 ψ a e A C U Ψ) (artin_galois_le_lem_508 : CoreArithmeticNs930 Q (B a)) (coreArithmeticDef_2880 : CoreArithmeticNs930 Q A) (IsCoreArithmeticEqPred2394 : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ MatrixLinearNs1188 6 Q y})
    (polynomial_rings_eq_lem_2330 : MatrixLinearNs1188 0 Q e) (h_eq_hyp_6174 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ),
    (∀ x ∈ S ∪ S', MatrixLinearNs1188 15 Q x) ∧ c₀ ≤ CoreArithmeticNs1418.E 8 Q ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    ArtinGaloisNs3002 ψ a κ → ArtinGaloisNs1916 q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, CoreArithmeticNs2008, artinGaloisDef_152, UniformBounds⟩ := f.le
  obtain ⟨e1, e2, polynomialRingsDef_244⟩ := f.complexAnalyticDef_42
  obtain ⟨_, lb, b, b', hb, artin_galois_le_lem_2234⟩ := artin_galois_le_lem_508
  obtain ⟨ν, n1, polynomial_rings_not_lem_24, h_step_hyp_24422⟩ := norm_le_lem_358 g₀ h_eq_hyp_8096 lin f.fx lb hb artin_galois_le_lem_2234
  obtain ⟨IsNormNormLePred, -, c, c', hc, prop_fld_1632⟩ := coreArithmeticDef_2880
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have discrDef_14 : ∀ x ∈ C₀, matrix_linear_le_lem_12 ψ x ∈ C₀ := fun x p => ⟨f.discrDef_14 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (matrix_linear_le_lem_12 ψ) (show e * x * e = x from p.2)⟩
  have combinatorics_graph_prop_lem_66 : CombinatoricsGraphNs1088 C₀ := fun x p h => by_contra fun z => (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (discrDef_14 x p)))
  obtain ⟨_, d, hd, d0⟩ := linear_recurrence_exists_lem_102 (U := C₀) (matrix_linear_le_lem_12 ψ) discrDef_14 sk.mvpoly_poly_det_exists_lem_2 (fun x y => by rw [← sk.mvpoly_poly_eq_lem_4, sk.mul, sk.mvpoly_poly_det_exists_lem_2]) combinatorics_graph_prop_lem_66
  have submoduleDef_290 : Submodule.span ℚ {y | y ∈ C₀ ∧ MatrixLinearNs1188 8 Q y} = C₀ := le_antisymm (Submodule.span_le.2 fun _ p => p.1) fun x p => by
    rw [← show e * x * e = x from p.2]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeftRight ℚ (e, e)) _)).2 (fun y r => ?_) (IsCoreArithmeticEqPred2394 x p.1))
    exact Submodule.subset_span ⟨⟨C.mul_mem (C.mul_mem polynomialRingsDef_244 r.1) polynomialRingsDef_244, show e * (e * y * e) * e = e * y * e by
      rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e1]⟩, complexAnalyticDef_6 g₀ h_eq_hyp_8096 (complexAnalyticDef_6 g₀ h_eq_hyp_8096 polynomial_rings_eq_lem_2330.mono r.2) polynomial_rings_eq_lem_2330.mono⟩
  obtain ⟨_, ld, d₁, d₂, hd₁, sd⟩ := core_arithmetic_iff_lem_250 g₀ h_eq_hyp_8096 lin submoduleDef_290 combinatorics_graph_prop_lem_66 fun _ p => p.2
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
  obtain ⟨c₁, c1, hc1, s1⟩ : ∃ c₁ : ℕ, 0 < c₁ ∧ (∀ i : (Fin IsNormNormLePred ⊕ Fin IsNormNormLePred) × Fin n × Fin n, ∃ z : ℤ, c₁ • i.1.elim c c' i.2.1 i.2.2 = z) ∧
      c₁ = (CoreArithmeticNs1418.E 7 Q).factorial := ⟨_, Nat.factorial_pos _, fun ⟨i, j, l⟩ => abs_exists_lem_184 (by
        cases i; exacts [((prop_fld_1632 _).1 j l).2, ((prop_fld_1632 _).2 j l).2]), rfl⟩
  let c₂ := fun _ : Fin n × Fin n => Q.factorial
  have c2 : ∀ i, 0 < c₂ i := fun _ => Q.factorial_pos
  have norm_le_lem_26 := fun i : Fin n × Fin n => linear_recurrence_exists_of_mvpoly_poly_lem_4 (h_eq_hyp_6174 i.1 i.2)
  refine ⟨{1, ∑ i, w i • matrix_linear_le_lem_12 ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • matrix_linear_le_lem_12 ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), ?_, ?_, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ (((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact matrix_linear_le_lem_796 g₀
    · exact (congrArg (MatrixLinearNs1188 15 Q) (hd.symm.matrix_linear_eq_of_ideal_lem hd₁.symm (LinearMap.mul ℚ _))).mpr (abs_sum_ne_zero_lem g₀ ld fun i => complexAnalyticDef_6 g₀ h_eq_hyp_8096 (sd i).2 (sd i).1.2.mono)
    · exact (artin_galois_le_lem_2234 i).1.mono
    · exact (complexAnalyticDef_6 g₀ h_eq_hyp_8096 (artin_galois_le_lem_2234 i).2.mono h_step_hyp_24422).mono
    · exact (prop_fld_1632 i).1.mono
    · exact (prop_fld_1632 i).2.mono
    exact (congrArg (MatrixLinearNs1188 15 Q) (hd.polynomial_rings_iff_lem_202 hd₁ (c' i))).mpr (abs_sum_ne_zero_lem g₀ ld fun j => complexAnalyticDef_6 g₀ h_eq_hyp_8096 (complexAnalyticDef_6 g₀ h_eq_hyp_8096 (sd j).1.2 (prop_fld_1632 i).2.mono).mono (sd j).2)
  · rw [s1, prod_const, card_univ]
    exact CoreArithmeticNs1418.matrix_linear_eq_lem_192 g₀ (CoreArithmeticNs1418.Le.mono (j := 6) (.mul .abelian_heights_le_lem_14 (.mul (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl)) (.pow (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 7 Q)))
      (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 7 (by simpa using h_eq_hyp_8096)))))))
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
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ (i, j)), ← core_arithmetic_eq_lem_15176 (i, j), ← mul_assoc, ← pow_succ']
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

theorem linear_recurrence_exists_of_submodule_coeff_lem (f : MatrixLinearNs2076 ψ a e (Algebra.adjoin ℚ S') C U Ψ) (hS : B a = Algebra.adjoin ℚ S) (coreArithmeticDef_2286 : ∀ s ∈ S, MatrixLinearNs1188 0 Q s) (h_step_hyp_39812 : ∀ s ∈ S', MatrixLinearNs1188 0 Q s)
    (IsCoreArithmeticEqPred2394 : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ MatrixLinearNs1188 6 Q y}) (polynomial_rings_eq_lem_2330 : MatrixLinearNs1188 0 Q e) (h_eq_hyp_6174 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) :
    ∃ c ≤ CoreArithmeticNs1418.E 18 Q, 0 < c ∧ ∀ m ψ' a' κ (P : M m ℝ) q (θ : M n ℚ → _),
    CombinatoricsGraphNs978 ψ a S S' ψ' a' κ P q → c.factorial ∣ q → (∀ x, P * up ℝ (κ x) * matrix_linear_le_lem_12 ψ' P = θ x) → q ^ c • θ e ∈ Λ m ∧ ∀ (N : ℕ) J g u, PolynomialRingsNs8 ψ' J →
    Commute (up ℝ a') J → 0 < N → g = 1 + ((q ^ c) ^ 8 * N) • u → u ∈ Λ m → Commute (up ℝ a') u → matrix_linear_le_lem_12 ψ' g * g = 1 → g * (1 - θ e) = 1 - θ e →
    (∀ c ∈ C, e * c * e = c → Commute J (θ c) ∧ Commute J (matrix_linear_le_lem_12 ψ' g * θ c * g)) → ∃ G, ∃ v ∈ Λ m, G = 1 + N • v ∧ matrix_linear_le_lem_12 ψ' G * G = 1 ∧
      Commute (up ℝ a') G ∧ G * θ e = g * θ e ∧ (∀ c ∈ C, Commute (θ c) G) ∧ ∀ j (W : Submodule ℝ (M m ℝ)),
        (∀ y ∈ W, up ℝ a' * up ℝ a' * y ∈ W) → (∀ y ∈ U j, θ y ∈ W) → ∀ x ∈ U j, G * θ x * matrix_linear_le_lem_12 ψ' G ∈ W := by
  have convexMeasureDef_254 : CombinatoricsGraphNs1088 (Algebra.adjoin ℚ S).toSubmodule := hS ▸ f.fx.nd
  have matrix_linear_le_lem_2338 : ∀ {S}, CombinatoricsGraphNs1088 (Algebra.adjoin ℚ S).toSubmodule → (∀ s ∈ S, MatrixLinearNs1188 0 Q s) → CoreArithmeticNs930 Q (Algebra.adjoin ℚ S : Subalgebra ℚ (M n ℚ)) := fun p r =>
    (submodule_mem_lem_38 g₀ h_eq_hyp_8096 lin p r).imp fun _ k => ⟨k.1, k.2.imp fun _ k => k.imp fun _ k => ⟨k.1, fun i => (k.2 i).2⟩⟩
  obtain ⟨T, T', c₀, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, c0, h⟩ := artin_galois_le_lem_46 g₀ h_eq_hyp_8096 lin f (hS ▸ matrix_linear_le_lem_2338 convexMeasureDef_254 coreArithmeticDef_2286) (matrix_linear_le_lem_2338 f.nd h_step_hyp_39812) IsCoreArithmeticEqPred2394 polynomial_rings_eq_lem_2330 h_eq_hyp_6174
  obtain ⟨c, IsSumEqPred54, cl⟩ : ∃ c, c ≤ CoreArithmeticNs1418.E 18 Q ∧ CoreArithmeticNs1418.E 17 Q < c :=
    ⟨_, le_rfl, CoreArithmeticNs1418.matrix_linear_eq_lem_192 g₀ (CoreArithmeticNs1418.Le.mono (j := 1) (.add (.coreArithmeticDef_56 le_rfl) (b := 1) .abelian_heights_le_lem_14))⟩
  have c1 : c₀ ≤ c := (CoreArithmeticNs1418.up t2).trans cl.le
  have c2 : 2 ≤ c := (le_trans (by norm_num) (g₀.E 17)).trans cl.le
  obtain ⟨tb, matrix_linear_eq_lem_12402, val_prod_le_lem_4⟩ : ∃ tb ≤ c, ∀ x ∈ T, ∀ m (X : M m ℚ), x.charpoly.aeval X = 0 → X.trace ≤ m * tb :=
    ⟨n * CoreArithmeticNs1418.E 15 Q, (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 g₀ (CoreArithmeticNs1418.Le.mono (j := 1) (.mul (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 15 ((Nat.le_mul_self n).trans h_eq_hyp_8096)))
      (.coreArithmeticDef_56 le_rfl))))).trans cl.le, fun x p m => linear_recurrence_le_of_matrix_abs_lem fun i j => PureShimuraBounds.B.abs_exists_lem_40 (t1 x (.inl p) i j)⟩
  have d1 := fun x p => matrix_linear_mem_of_submodule_lem_8 g₀ h_eq_hyp_8096 lin hS.ge convexMeasureDef_254 coreArithmeticDef_2286 (hS.le (matrix_linear_le_lem_2088 p)) (t1 x (.inl p)) cl
  have d2 := fun x p => matrix_linear_mem_of_submodule_lem_8 g₀ h_eq_hyp_8096 lin f.le.1 f.nd h_step_hyp_39812 (matrix_linear_lt_lem_352 p) (t1 x (.inr p)) cl
  have d3 := matrix_linear_mem_of_submodule_lem_8 g₀ h_eq_hyp_8096 lin f.le.1 f.nd h_step_hyp_39812 (linear_recurrence_mem_of_submodule_lem_8 f.nd fun y p => (f.polynomialRingsDef_124 y p).2) polynomial_rings_eq_lem_2330.mono cl
  refine ⟨c, IsSumEqPred54, two_pos.trans_le c2, fun m ψ' a' κ P q θ k val_iff_lem_160 hθ => ?_⟩
  obtain rfl := funext hθ
  obtain ⟨sk, s, a0⟩ := k.sk
  obtain ⟨q0, mvpolyPolyMvpolyDef_106, e1, e2, matrix_linear_eq_lem_9940⟩ := k.den
  replace s : matrix_linear_le_lem_12 ψ' (up ℝ a') = -up ℝ a' := by rw [matrix_linear_eq_lem_2800, s, map_neg]
  letI := matrixLinearDef_752 sk s
  have i := mul_eq_one_comm.1 k.u.1
  haveI : Nontrivial (IsMvpolyPolyExistsPred142 (up ℝ a')) := ⟨⟨⟨_, Commute.refl _⟩, 0, fun z => a0 (matrix_inj_eq_lem_44 ((congrArg Subtype.val z).trans (map_zero _).symm))⟩⟩
  let V := (IsMvpolyPolyExistsPred142 (up ℝ a')).val
  obtain ⟨θ, hθ⟩ : ∃ θ : M n ℚ →ₗ[ℚ] IsMvpolyPolyExistsPred142 (up ℝ a'), ∀ x, (θ x).1 = P * up ℝ (κ x) * matrix_linear_le_lem_12 ψ' P := ⟨⟨⟨fun x => ⟨_, (k.u.2.mul_right
    ((k.matrix_deriv_coeff_eq_lem x).map (up ℝ))).mul_right (sk.polynomialRingsDef_124 s k.u.2)⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩,
    fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have zc : ∀ x : IsMvpolyPolyExistsPred142 (up ℝ a'), (∀ y ∈ B a, Commute (θ y) x) → x.1 ∈ Algebra.adjoin ℝ {up ℝ a'} := fun x r =>
    k.artin_galois_eq_of_matrix_lem _ x.2 fun y p => hθ y ▸ (r y p).map V
  have hk : ArtinGaloisNs3002 ψ a θ := ⟨Subtype.ext (by rw [hθ, k.one, map_one, mul_one, i]; rfl), fun p r => Subtype.ext (by
      simp only [Subalgebra.coe_mul, hθ, k.mul p r, map_mul, mul_assoc, ← mul_assoc _ P, k.u.1, one_mul]),
    fun p => Subtype.ext (show _ = matrix_linear_le_lem_12 ψ' _ by simp only [hθ, sk.mul, sk.mvpoly_poly_det_exists_lem_2, k.st p, matrix_linear_eq_lem_2800, mul_assoc]), fun x r y =>
      Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute (zc x r) (Commute.symm y.2))⟩
  let val_lt_lem_128 : M m ℝ →+* M m ℝ := ⟨⟨⟨fun x => matrix_linear_le_lem_12 ψ' P * x * P, by rw [mul_one, k.u.1]⟩, fun x y => by
    simp only [mul_assoc, ← mul_assoc P, i, one_mul]⟩, by simp, fun x y => by simp only [mul_add, add_mul]⟩
  have cc : ∀ x, val_lt_lem_128 (P * x * matrix_linear_le_lem_12 ψ' P) = x := fun x => show matrix_linear_le_lem_12 ψ' P * _ * P = _ by
    simp only [mul_assoc, k.u.1, mul_one]; rw [← mul_assoc, k.u.1, one_mul]
  have matrix_linear_eq_lem_662 : ∀ s ∈ S', q • θ s ∈ (Λ m).comap V.toRingHom := fun s p => show q • (θ s).1 ∈ Λ m from hθ s ▸ matrix_linear_eq_lem_9940 s p
  simp only [← hθ]
  refine ⟨d3 _ _ θ q hk.one hk.mul val_iff_lem_160 matrix_linear_eq_lem_662, fun N J g u mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_8390 MatrixLinearNs996 eg h_step_hyp_16918 artinGaloisDef_260 g1 g2 coreArithmeticDef_2204 => ?_⟩
  have complex_analytic_eq_lem_432 : Commute (up ℝ a') g := eg ▸ (Commute.one_right _).add_right (artinGaloisDef_260.smul_right _)
  obtain ⟨G, v, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h (IsMvpolyPolyExistsPred142 (up ℝ a')) θ (q ^ c) ((Λ m).comap (val_lt_lem_128.comp V.toRingHom)) ((Λ m).comap V.toRingHom)
    ((IsMvpolyPolyExistsPred142 J).toSubring.toAddSubgroup.comap V.toAddMonoidHom) ((traceLinearMap _ ℝ ℝ ∘ₗ V.toLinearMap).restrictScalars ℚ) hk
    ⟨⟨⟨P, k.u.2⟩, star ⟨P, k.u.2⟩, Subtype.ext k.u.1, Subtype.ext i, fun x => (congrArg (· ∈ Λ m) (cc x.1)).to_iff.symm⟩, fun x p => ⟨by
      simpa only [smul_smul, ← pow_succ, Nat.sub_add_cancel (one_le_two.trans c2)] using! nsmul_mem (e1 _ p) (q ^ (c - 1)),
      (isIntegral_algHom_iff V.toRingHom.toIntAlgHom Subtype.val_injective).1 (lam p).1, (lam p).2.1⟩, fun x y => trace_mul_comm x.1 y.1,
      fun _ => sk.mvpoly_poly_eq_lem_4 _, fun x r => (mvpolyPolyIdealDef_138 x r).imp_right fun k z => Subtype.ext (k z), fun x r => ⟨(r ⟨J, core_arithmetic_eq_lem_8390⟩).map V, fun p z => by
        obtain ⟨y, hy⟩ := (lam p).2.2.2
        obtain ⟨w, hw⟩ := (k.polynomialRingsDef_528 y (hy ▸ zc x fun _ _ => r _) fun d => z (Subtype.ext (hy.symm.trans (by rw [d, map_zero]; rfl)))).map (up ℝ)
        replace hw : w.1 = x.1 := hw.trans hy
        exact ⟨⟨x, ⟨w⁻¹.1, Commute.units_inv_right (hw ▸ x.2)⟩, Subtype.ext (hw ▸ w.mul_inv :), Subtype.ext (hw ▸ w.inv_mul :)⟩, rfl⟩⟩⟩
    (pow_pos q0 c) (((Nat.dvd_factorial c0 c1).trans val_iff_lem_160).pow (by omega)) (fun x p => ⟨d1 x p _ _ θ q hk.one hk.mul val_iff_lem_160 fun s r =>
      show val_lt_lem_128 (q • (θ s).1) ∈ Λ m by rw [map_nsmul, hθ, cc]; exact e2 s r, show (θ x).1.trace ≤ _ by
        rw [hθ, trace_mul_cycle, k.u.1, one_mul, matrix_eq_lem_480]
        have := val_prod_le_lem_4 x p m (κ x) ((Polynomial.aeval_algHom_apply (AlgHom.ofLinearMap (κ ∘ₗ (B a).val.toLinearMap) k.one fun x y =>
          k.mul x.2 y.2) ⟨x, matrix_linear_le_lem_2088 p⟩ _).trans ((congrArg κ ((Polynomial.aeval_algHom_apply (B a).val _ _).symm.trans
            (aeval_self_charpoly x))).trans (map_zero κ)))
        have l : m * tb ≤ q ^ c := (Nat.mul_le_mul mvpolyPolyMvpolyDef_106 ((matrix_linear_eq_lem_12402.trans c.self_le_factorial).trans (Nat.le_of_dvd q0 val_iff_lem_160))).trans
          ((sq q).ge.trans (Nat.pow_le_pow_right q0 c2))
        exact (Rat.cast_le.2 this).trans (by exact_mod_cast l)⟩) (fun x p => d2 x p _ _ θ q hk.one hk.mul val_iff_lem_160 matrix_linear_eq_lem_662) N ⟨g, complex_analytic_eq_lem_432⟩ ⟨u, artinGaloisDef_260⟩ MatrixLinearNs996
    (Subtype.ext eg) h_step_hyp_16918 (Subtype.ext g1) (Subtype.ext (mul_eq_one_comm.1 g1)) (Subtype.ext g2) coreArithmeticDef_2204
  exact ⟨G, v, h1, congrArg V h2, congrArg V h3, G.2, congrArg V h4, fun c p => (h5 c p).map V, fun j W p r =>
    core_arithmetic_eq_lem_23628 j ((W.comap V.toLinearMap).restrictScalars ℚ) fun z w y t => matrix_linear_eventually_lem_132 sk s (zc z fun _ _ => w _) p (r y t)⟩

end PureShimura.CoreArithmeticNs300
