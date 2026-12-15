import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 S : Set (Fin l → ℤ)} {g t : CoreArithmeticNs1920 n R}

variable (H R) in
structure MatrixLinearNs2206 : Prop extends ArtinGaloisNs636 H R where
  submodule_eq_lem_354 : Std H
  artin_galois_exists_lem_268 : ∀ {i j m ν}, MatrixLinearNs510 H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem MatrixLinearNs510.matrix_linear_eq_lem_6890 (c : MatrixLinearNs510 H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.matrix_linear_le_of_matrix_lem_2 i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.convexMeasureDef_464 (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, MatrixLinearNs510 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → MatrixLinearNs2206 H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, MatrixLinearNs510 H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.matrix_linear_eq_lem_6890]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(PureShimura.matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.tac_step_4 (le_of_add_le_left e) u, σ, fun d => val_mem_lem_76 u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      val_mem_lem_76 u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem MatrixLinearNs2206.map (γ : MatrixLinearNs2206 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : MatrixLinearNs2206 H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [det_le_lem_38, ← map_intCast φ, ← det_le_lem_38]; exact γ.matrix_linear_mem_lem_2370.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.submodule_eq_lem_354.convexMeasureDef_696 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from deriv_coeff_nat_deg_eq_lem_10 i] at this
      rw [deriv_coeff_nat_deg_eq_lem_10]; exact this⟩, γ.submodule_eq_lem_354, fun d => map_intCast φ _ ▸ (γ.artin_galois_exists_lem_268 d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.matrix_linear_exists_lem_1036 (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, MatrixLinearNs510 H i j m ν := ⟨_, σ.artin_galois_exists_lem_268 hi (σ.matrix_linear_eq_lem_3368 i).choose_spec.1⟩

theorem matrix_linear_ne_zero_lem_592 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem matrix_linear_ne_zero_lem_494 (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.tensorPower ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem core_arithmetic_le_lem_1444 {M : Submonoid (CoreArithmeticNs1920 n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem polynomial_rings_le_lem_1844 {M : Submonoid (CoreArithmeticNs1920 n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.tensorPower ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem matrix_linear_ne_zero_lem_324 (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ h_step_hyp_19362) : U H A Ψ ≤ U H A h_step_hyp_19362 := core_arithmetic_le_lem_1444 fun i a b _ c => matrix_linear_ne_zero_lem_592 a (h i a b) c
theorem matrix_linear_ne_zero_lem_222 : T H A ≤ G H Λ A := le_sup_left
theorem matrix_linear_le_lem_1520 : U H A Λ ≤ G H Λ A := le_sup_right
theorem matrix_linear_le_lem_2096 : CoreArithmeticNs3786 H Λ A ν ≤ G H Λ A := (matrix_linear_ne_zero_lem_324 fun _ _ a => a.1).trans matrix_linear_le_lem_1520
theorem matrix_linear_le_lem_2054 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := matrix_linear_le_lem_1520 (matrix_linear_ne_zero_lem_592 hi h ha)
theorem matrix_linear_le_lem_906 {Λ' : ArtinGaloisFramesNs l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (matrix_linear_ne_zero_lem_324 fun _ _ a => h a) _
theorem matrix_linear_prop_lem_2156 {p : CoreArithmeticNs1920 n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def MatrixLinearNs2386 {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨b' * a', mul_mem mvpoly_poly_eq_lem_1986 a1,
    by rw [mul_assoc, ← mul_assoc b, polynomial_rings_eq_lem_4406, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, polynomial_rings_eq_lem_3516]⟩
theorem matrix_linear_exists_lem_478 : T H A ≤ MatrixLinearNs2386 (T H A) := polynomial_rings_le_lem_1844 fun ν u a b => ⟨_, matrix_linear_ne_zero_lem_494 ν (u := u⁻¹) b a, by simp [core_arithmetic_eq_lem_826, core_arithmetic_eq_lem_22838]⟩
theorem ArtinGaloisNs636.combinatorics_graph_eq_lem_2150 (γ : ArtinGaloisNs636 H R) : U H A Ψ ≤ MatrixLinearNs2386 (U H A Ψ) := core_arithmetic_le_lem_1444 fun i a b c d =>
  ⟨_, matrix_linear_ne_zero_lem_592 a b (neg_mem d), by simp [γ.coeff_abs_exists_lem_6 a, matrix_linear_ne_zero_lem_14]⟩
theorem ArtinGaloisNs636.matrix_linear_exists_lem_162 (γ : ArtinGaloisNs636 H R) : G H Λ A ≤ MatrixLinearNs2386 (G H Λ A) :=
  sup_le (fun _ h => (matrix_linear_exists_lem_478 h).imp fun _ a => ⟨matrix_linear_ne_zero_lem_222 a.1, a.2⟩) fun _ h => (γ.combinatorics_graph_eq_lem_2150 h).imp fun _ a => ⟨matrix_linear_le_lem_1520 a.1, a.2⟩
theorem matrix_linear_mem_lem_910 (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ PolynomialRingsNs1658 H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem submodule_mem_lem_108 (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ PolynomialRingsNs1658 H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_1540 h)) (Submodule.smul_mem _ _
    (matrix_abs_lt_lem_56 (matrix_linear_eq_zero_lem_1540 (S := {H.wt i}) rfl) (matrix_linear_eq_zero_lem_1540 (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem matrix_linear_mem_lem_1042 (h0 : 0 ∈ S) (h : g - 1 ∈ PolynomialRingsNs1658 H R S) : g ∈ PolynomialRingsNs1658 H R S := sub_add_cancel g 1 ▸ add_mem h (matrix_linear_mem_lem_910 h0 _)
variable (H R) in
def ArtinGaloisNs2080 (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {g | MatrixLinearNs2814 H.L g ∧ g ∈ PolynomialRingsNs1658 H R C}
  one_mem' := ⟨core_arithmetic_eq_lem_19852, matrix_linear_mem_lem_910 (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, matrix_abs_lt_lem_56 a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem matrix_linear_ne_zero_lem_396 (C) : T H A ≤ ArtinGaloisNs2080 H R C := polynomial_rings_le_lem_1844 fun ν u _ _ => ⟨matrix_linear_eq_lem_12336 ν u, matrix_linear_mem_lem_910 (zero_mem C) _⟩
theorem ArtinGaloisNs636.matrix_linear_le_lem_968 (γ : ArtinGaloisNs636 H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ ArtinGaloisNs2080 H R C :=
  core_arithmetic_le_lem_1444 fun i a b c _ => ⟨γ.matrix_linear_eq_lem_4884 a c, matrix_linear_mem_lem_1042 (zero_mem C) (submodule_mem_lem_108 (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem ArtinGaloisNs636.matrix_linear_le_lem_1216 (γ : ArtinGaloisNs636 H R) : G H Λ A ≤ ArtinGaloisNs2080 H R Λ.toAddSubmonoid := sup_le (matrix_linear_ne_zero_lem_396 _) (γ.matrix_linear_le_lem_968 fun _ _ a => a)
theorem ArtinGaloisNs636.matrix_linear_prop_lem_1686 (γ : ArtinGaloisNs636 H R) (h : g ∈ G H Λ A) : Lie.MatrixLinearNs34 H.L g :=
  let ⟨g', _, a, b⟩ := γ.matrix_linear_exists_lem_162 h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.matrix_linear_le_lem_1216 h).1⟩
theorem matrix_linear_mem_lem_2114 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (core_arithmetic_eq_of_inj_lem_56 A h2 Λ).ge h; exact (g a b).2
theorem matrix_linear_exists_lem_670 (h : MatrixLinearNs2814 H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := matrix_linear_lt_lem_144 (by
  rw [h, ← smul_mul_assoc, ← matrix_linear_eq_zero_lem_1314]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem matrix_linear_exists_lem_568 (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (polynomial_rings_le_lem_1844 (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem matrix_linear_eq_lem_1000 (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  matrix_linear_exists_lem_670 (matrix_linear_ne_zero_lem_396 ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := matrix_linear_exists_lem_568 h; exact diagonal_apply_ne _ e) a
theorem ArtinGaloisNs636.matrix_linear_iff_lem_258 (γ : ArtinGaloisNs636 H R) : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν ↔ MatrixLinearNs2814 H.L g ∧ g - 1 ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 Λ ν 0) :=
  have := γ.card_eq_lem_386 (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem MatrixLinearNs2206.matrix_linear_mem_lem_14 (γ : MatrixLinearNs2206 H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.submodule_eq_lem_354.det_eq_lem_278 hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ PolynomialRingsNs1658 H R (S 1 0) := submodule_mem_lem_108 ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ PolynomialRingsNs1658 H R (S 0 1) := submodule_mem_lem_108 ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.coeff_abs_exists_lem_6 hi, γ.coeff_abs_exists_lem_6 hj, matrix_linear_ne_zero_lem_14]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), matrix_linear_ne_zero_lem_324 (fun _ _ a => a.1) ((γ.card_eq_lem_386 (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.matrix_linear_eq_lem_4884 hi _).mul (γ.matrix_linear_eq_lem_4884 hj _)).mul ((γ.matrix_linear_eq_lem_4884 hi _).mul (γ.matrix_linear_eq_lem_4884 hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine mono_le_lem_8 (matrix_abs_lt_lem_56 (matrix_abs_lt_lem_56 (matrix_linear_mem_lem_1042 o (mono_le_lem_8 (P _) (z _ _))) (matrix_linear_mem_lem_1042 o (mono_le_lem_8 (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (matrix_abs_lt_lem_56 (P a) (Q b) (k 1 0 0 1)) (matrix_abs_lt_lem_56 (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem matrix_linear_eq_lem_10742 (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, ArtinGaloisNs1828.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem ArtinGaloisNs688 : MvpolyPolyStruct108 := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.convexMeasureDef_464
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.tensor_liouville_prop_lem_2
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨matrix_linear_eq_lem_10742 γ'.two, fun g h => ⟨γ'.matrix_linear_prop_lem_1686 h, matrix_linear_mem_lem_2114 γ.two h, (γ'.matrix_linear_exists_lem_162 h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.coeff_abs_exists_lem_6 hi, (σ.matrix_linear_eq_lem_3368 i).imp fun _ a => a.1, fun ν u a => matrix_linear_eq_zero_lem_672 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.matrix_linear_mem_lem_14 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (matrix_eq_lem_1388 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, matrix_eq_lem_446 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.artin_galois_exists_lem_268 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.mvpoly_poly_eq_lem γ'.toArtinGaloisNs636 (γ'.artin_galois_exists_lem_268 d)⟩

theorem witt_subspace_eq_lem_2484 (z : ℤ) (ν) (u : Rˣ) : H.tensorPower (z • ν) u = H.tensorPower ν (u ^ z) := by
  simp only [ArtinGaloisNs1828.tensorPower, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem convex_measure_eq_lem_7308 (ν) (u : Rˣ) (c : ℕ) : H.tensorPower ν u ^ c = H.tensorPower ν (u ^ c) := by
  induction c with
  | zero => simp [core_arithmetic_eq_lem_22838]
  | succ c ih => rw [pow_succ, ih, core_arithmetic_eq_lem_826, pow_succ]
theorem MatrixLinearNs2206.matrix_linear_mem_lem_792 (γ : MatrixLinearNs2206 H R) (c : MatrixLinearNs510 H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.tensorPower ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.artin_galois_exists_lem_268 c).exists_right_inv
  have := c.mvpoly_poly_eq_lem γ.toArtinGaloisNs636 (γ.artin_galois_exists_lem_268 c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.tensorPower ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.coeff_abs_exists_lem_6 c.matrix_linear_ne_zero_lem_6]; simp [mul_assoc, γ.coeff_abs_exists_lem_6 c.polynomial_rings_prop_lem_12, matrix_linear_ne_zero_lem_14]]
  exact mul_mem (mul_mem (matrix_linear_ne_zero_lem_592 c.matrix_linear_ne_zero_lem_6 hj trivial) (mul_mem (matrix_linear_ne_zero_lem_592 c.polynomial_rings_prop_lem_12 hi trivial) (matrix_linear_ne_zero_lem_592 c.matrix_linear_ne_zero_lem_6 hj trivial))) (matrix_linear_ne_zero_lem_592 c.polynomial_rings_prop_lem_12 hi trivial)
theorem Std.artin_galois_exists_of_prod_lem (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ MatrixLinearNs510 H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.matrix_linear_exists_lem_1036 (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).nat_deg_exists_lem_2.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, core_arithmetic_eq_lem_15176] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem matrix_linear_eq_lem_402 : CurveReduction := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.convexMeasureDef_464
  obtain ⟨V, v0, hV⟩ := σ.artin_galois_exists_of_prod_lem
  have matrix_linear_eq_lem_12938 := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le matrix_linear_eq_lem_12938, fun _ R _ A ok => ?_⟩
  have γ := c2 _ matrix_linear_eq_lem_12938 _ ok.tensor_liouville_prop_lem_2
  have γ' := c2 _ matrix_linear_eq_lem_12938 _ ok.unit'
  refine ⟨fun g hg => matrix_linear_prop_lem_2156 (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((matrix_linear_eq_lem_10742 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_exists_lem_478 b
    refine ⟨t, b, _, mul_mem (matrix_linear_ne_zero_lem_592 (Ψ := Set.univ) hi trivial (mul_mem (matrix_linear_mem_lem_2114 γ.two (matrix_linear_ne_zero_lem_222 (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, matrix_linear_eq_lem_1000 t1, mul_assoc, mul_assoc, ← mul_assoc t', matrix_linear_le_lem_2088, one_mul]
  obtain ⟨t, h, rfl⟩ := (matrix_eq_lem_952 A).ge ht
  refine (matrix_eq_lem_1388 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_568 ha
    obtain ⟨b, rfl⟩ := matrix_linear_exists_lem_568 hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [convex_measure_eq_lem_7308, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← witt_subspace_eq_lem_2484, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.tensorPower ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← core_arithmetic_eq_lem_15122]; exact mul_mem c d)
      (by simp [ArtinGaloisNs1828.tensorPower]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [witt_subspace_eq_lem_2484]; exact γ.matrix_linear_mem_lem_792 (Ψ := Set.univ) d trivial trivial _

end PureShimura.MatrixLinearNs1452
