import Proofs.LinearRecurrence.CoreArithmeticNs1734CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs1734CoeffExists34

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878 val_iff_lem_160)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [hp : Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
theorem matrix_mem_lem_252 {k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (h : k ∈ matrix_linear_exists_lem_1216 D p 3) : k ∈ e.IsAbsExistsPred234 := ⟨1, 1, k, h, complex_analytic_ne_zero_lem_18, by rw [convex_measure_eq_lem_3208, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [CoreArithmeticNs3762.coeff_deg_sum_mem_lem, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem core_arithmetic_mem_lem_518 {k : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (h : k ∈ matrix_linear_exists_lem_1216 D p 3) (q : primeDef_186 p) : CoreArithmeticNs816 q 1 k ∧ CoreArithmeticNs816 q 1 k⁻¹ :=
  ⟨(norm_le_lem_270.1 h.2.1 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 3) matrix_linear_mem_lem_1998, by simpa using norm_le_lem_270.1 h.2.2 q⟩
theorem artin_galois_eq_lem_4074 {n j : ℕ} {β : CoreArithmeticNs1920 n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : primeDef_186 p) : CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, polynomial_rings_exists_of_coeff_lem_6 hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem artin_galois_eq_lem_7850 {N : ℕ} {θ : CoreArithmeticNs1920 D.n ℚ} (h : CoreArithmeticNs3762.ArtinGaloisNs3002 D D N θ) : CoreArithmeticNs3878 N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem artin_galois_le_lem_1790 {c k : ℕ} (hk : 0 < k) : val_iff_lem_160 c p * k ∣ val_iff_lem_160 (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold val_iff_lem_160
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def CoreArithmeticNs286 (e : ConvexMeasureNs1330 D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → LinearRecurrenceNs158 D 𝔱 x → C.SchemesCurvesNs244 (e.v.σ ^ f) x x u →
  ∃ δ, LinearRecurrenceNs20 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, ConvexMeasureSitesNs p M → Eqv p M δ (matrixMatrixDef_106 (u M))) ∧
  ∀ x 𝔱 δ' (g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (f : ℕ), 0 < f → LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 δ' → Lie.MatrixLinearNs34 D.L g → (∀ a ∈ 𝔱, g *ᵥ coreArithmeticDef_2748 p a = coreArithmeticDef_2748 p a) →
    g ^ f = matrix_linear_prop_lem_860 p δ' → ∃ δ, LinearRecurrenceNs20 D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (matrix_linear_prop_lem_860 p δ).map (· q) = (g ^ c').map (· q)
def ArtinGaloisNs1534 (e : ConvexMeasureNs1330 D C p) : Prop := ∀ a ∈ e.IsAbsExistsPred234, Lie.MatrixLinearNs34 D.L a ∧ a⁻¹ ∈ e.IsAbsExistsPred234 ∧ ∀ b ∈ e.IsAbsExistsPred234, a * b ∈ e.IsAbsExistsPred234
theorem ArtinGaloisNs1534.core_arithmetic_eq_lem_90 (G : ArtinGaloisNs1534 e) {a} (h : a ∈ e.IsAbsExistsPred234) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : ArtinGaloisNs1088 e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : MatrixLinearNs1520 D.n} {r₀ c c' : ℕ}
theorem bitonicNetworkValid.artin_galois_exists_lem_704 (R : CoreArithmeticNs286 e r₀ c c') (h3 : 3 < p) (mvpolyPolyIdealDef_138 : bitonicNetworkValid Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : LinearRecurrenceNs158 D 𝔱 Z.y) :
    ∃ δ, LinearRecurrenceNs20 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ matrix_linear_prop_lem_860 p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := mvpolyPolyIdealDef_138.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, matrix_eq_of_prime_lem_26 hp.out h3 fun M l => norm_le_lem_270.2 fun q =>
    (norm_le_lem_270.1 (core_arithmetic_eq_of_prime_lem_62 hp.out (k M l)) q).trans (norm_le_lem_270.1 (h2 M l.1 l.2.2) q)]
theorem bitonicNetworkValid.core_arithmetic_eq_lem_18274 (R : CoreArithmeticNs286 e r₀ c c') (G : ArtinGaloisNs1534 e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ matrix_linear_exists_lem_1216 D p 3)
    (mvpolyPolyIdealDef_138 : bitonicNetworkValid Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : LinearRecurrenceNs158 D 𝔱 Z.y) (ta : combinatoricsGraphDef_604 Z.a 𝔱 γ) {x w' E j} (mv : CombinatoricsGraphNs820 (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : CoreArithmeticNs1920 D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ CoreArithmeticNs3878 (p ^ j) α ∧ Z.a = matrix_linear_prop_lem_860 p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, CoreArithmeticNs816 q 1 w'⁻¹) ∧ LinearRecurrenceNs158 D (𝔱.map β.mulVecLin) x ∧
      (∀ g, combinatoricsGraphDef_604 Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ coreArithmeticDef_2748 p z = w' *ᵥ coreArithmeticDef_2748 p z) ∧
      ∃ δ, LinearRecurrenceNs20 D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * matrix_linear_prop_lem_860 p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : primeDef_186 p, q.1.1 ∣ r₀ → (w' * matrix_linear_prop_lem_860 p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, mvpolyPolyMvpolyDef_202, matrix_linear_eq_lem_13958, -⟩ := mv
  have dα := artin_galois_eq_lem_7850 hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := matrix_mem_lem_252 (e := e) mvpolyPolyIdealDef_138.on.1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := G.core_arithmetic_eq_lem_90 hz
  have witt_subspace_eq_lem_336 : matrix_linear_prop_lem_860 p β * matrix_linear_prop_lem_860 p α = 1 := by rw [← matrix_eq_lem_1392, e1, convex_measure_eq_lem_3208]
  have matrix_linear_eq_lem_9940 : w'⁻¹ = matrix_linear_prop_lem_860 p β * Z.a := by rw [matrix_linear_eq_lem_13958, ← Matrix.mul_assoc, witt_subspace_eq_lem_336, Matrix.one_mul]
  have matrix_linear_eq_lem_662 : w'⁻¹ * (Z.a⁻¹ * matrix_linear_prop_lem_860 p α) = 1 := by rw [matrix_linear_eq_lem_9940, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, matrix_linear_mem_lem_1776, Matrix.one_mul, witt_subspace_eq_lem_336]
  have matrix_linear_eq_lem_8308 : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ matrix_linear_eq_lem_662)))
  have core_arithmetic_eq_lem_18972 : w' * matrix_linear_prop_lem_860 p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← matrix_linear_mem_lem_1776, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← matrix_linear_eq_lem_9940, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 matrix_linear_eq_lem_8308, Matrix.one_mul]
  have h_eq_hyp_5750 : Z.a⁻¹ * matrix_linear_prop_lem_860 p α = w' := by rw [← core_arithmetic_eq_lem_18972, Matrix.mul_assoc, witt_subspace_eq_lem_336, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos mvpolyPolyIdealDef_138.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := mvpolyPolyIdealDef_138.artin_galois_exists_lem_704 R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38) γ n).symm
  have hw : ∀ n : ℕ, w' * (matrix_linear_prop_lem_860 p β * (Z.a * γ * Z.a⁻¹) ^ n * matrix_linear_prop_lem_860 p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_eq_lem_18972, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_ne_zero_lem_38, Matrix.one_mul,
      Matrix.mul_assoc, h_eq_hyp_5750]
  have linear_recurrence_eq_lem_500 : (Z.a * γ * Z.a⁻¹) ^ (f * c) = matrix_linear_prop_lem_860 p δ' := by rw [hg, ← k', Matrix.mul_assoc, matrix_linear_mem_lem_1776, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (matrix_mem_lem_252 hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, matrix_linear_eq_lem_13958, matrix_linear_eq_lem_8308, fun q => matrix_linear_eq_lem_9940 ▸ (artin_galois_eq_lem_4074 (fun i i' => (den i' i).2) q).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_mem_lem_518 mvpolyPolyIdealDef_138.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [mvpolyPolyMvpolyDef_202, ← core_arithmetic_eq_lem_9512, e1, matrix_linear_ne_zero_lem_240] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← core_arithmetic_eq_lem_22026, mulVec_mulVec _ w', core_arithmetic_eq_lem_18972]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, matrix_linear_ne_zero_lem_38, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← core_arithmetic_eq_lem_22026, mulVec_mulVec _ w', core_arithmetic_eq_lem_18972] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, matrix_linear_mem_lem_1776, one_mulVec]
  · have := map_isIntegral_int (val_lt_lem_128 e1 e2) (linear_recurrence_eq_lem_724 hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, linear_recurrence_eq_lem_320, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show val_lt_lem_128 e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (val_lt_lem_128 e1 e2) _ _).symm, linear_recurrence_eq_lem_320, matrix_eq_lem_1392, matrix_eq_lem_1392, matrix_eq_lem_2774, ← linear_recurrence_eq_lem_500,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * matrix_linear_prop_lem_860 p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, matrix_eq_lem_1392, matrix_eq_lem_1392, matrix_eq_lem_2774, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (matrix_linear_prop_lem_860 p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem tensor_liouville_le_lem_202 {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    MatrixLinearNs1452.G H Λ A ≤ MatrixLinearNs1452.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem artin_galois_mem_lem_520 {e : Loc p} {Λ b} (h : ∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) :
    b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ e.artinGaloisDef_1172 Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (tensor_liouville_le_lem_202 le_top le_top hk) ((le_sup_left : MatrixLinearNs1452.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem convex_measure_eq_lem_7126 {n : ℕ} (ν : ℂ → ℝ) (ϱ : CoreArithmeticNs1920 n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem ArtinGaloisNs1004.pow {q η} (h : ArtinGaloisNs1004 (p := p) D q η) {m : ℕ} (hm : 0 < m) : ArtinGaloisNs1004 D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem matrix_linear_mem_lem_2534 {n : ℕ} (y : IsPolynomialRingsEqPred490 n ℝ) : y ∈ matrixLinearDef_666 (⊤ : MatrixLinearNs1520 n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [matrix_linear_prop_of_prime_lem_26, Pi.single_apply]; split_ifs <;> simp⟩)
theorem ArtinGaloisNs1958.surj_eq_lem {c x h} (a : ArtinGaloisNs1958 P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, matrix_linear_eq_lem_9940⟩, -, E₀, on, matrix_linear_eq_lem_662⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨CoreArithmeticNs3762.coeff_deg_sum_mem_lem β *ᵥ z', ?_⟩
  rw [← matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, mulVec_mulVec, Matrix.mul_assoc, show CoreArithmeticNs3762.coeff_deg_sum_mem_lem α * CoreArithmeticNs3762.coeff_deg_sum_mem_lem β = CoreArithmeticNs3762.coeff_deg_sum_mem_lem (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, CoreArithmeticNs3762.coeff_deg_sum_mem_lem, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem polynomial_rings_eq_lem_6746 (h : ComplexAnalyticNs18 P b γ) : GeneralPosition D ⊤ 0 P.y ∧ IsMvpolyPolyMatrixExistsPred106 ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534 _⟩, trivial, fun z _ => by simp [ad, submoduleDef_248], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.surj_eq_lem (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, matrix_linear_mem_lem_2534 _, funext fun j => by
    simp only [mvpoly_poly_eq_lem_10, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem matrix_linear_eq_lem_8956 {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrixLinearDef_666 U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem convex_measure_le_lem_1108 {n : ℕ} {θ z : CoreArithmeticNs1920 n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem artin_galois_eq_lem_634 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := coeff_exists_lem_34 (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem artin_galois_eq_lem_9318 : IsArtinGaloisEqPred538 := by
  rintro S ⟨env, rec, root, core_arithmetic_prop_lem_288, grp, -, sum_eq_lem_2258, base, rat, core_arithmetic_eq_lem_19560, core_arithmetic_le_lem_1400, tor, pass, polynomial_rings_eq_lem_4332, theta, matrix_linear_eq_of_det_lem, den, ord, -, -⟩ hb cen D IsCoreArithmeticExistsPred526 r₀ hr h2
  obtain ⟨g, c1, ζ, matrix_linear_mem_lem_1776, env⟩ := env D IsCoreArithmeticExistsPred526
  obtain ⟨matrixDef_284, ζ', hR, matrix_linear_ne_zero_lem_38, rec⟩ := rec D IsCoreArithmeticExistsPred526
  obtain ⟨convexMeasureDef_830, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := artin_galois_eq_lem_634 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨abelianHeightsDef_244, hY, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, grp⟩ := grp D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, base⟩ := base D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, rat⟩ := rat D _ g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_19560⟩ := core_arithmetic_eq_lem_19560 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1382, -, core_arithmetic_le_lem_1400⟩ := core_arithmetic_le_lem_1400 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1058, -, tor⟩ := tor g.toPolynomialRingsNs1658
  obtain ⟨mvpoly_poly_eq_lem_1628, hP, pass⟩ := pass D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12148, -, polynomial_rings_eq_lem_4332⟩ := polynomial_rings_eq_lem_4332 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨h_mem_hyp_3274, -, ord⟩ := ord D _ g IsCoreArithmeticExistsPred526
  obtain ⟨core_arithmetic_eq_lem_17624, -, hb⟩ := hb D _ g IsCoreArithmeticExistsPred526
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨cont_deriv_norm_eq_lem_4, den⟩ := den D
  have h0 : 0 < convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284) := by positivity
  obtain ⟨mvpoly_poly_coeff_le_lem_92, -, cen⟩ := cen r₀ _ hr.out.pos h0 D _ g IsCoreArithmeticExistsPred526
  refine ⟨_, c1 + matrixDef_284 + abelianHeightsDef_244 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + mvpoly_poly_eq_lem_1628 + matrix_linear_eq_lem_12148 + h_mem_hyp_3274 + core_arithmetic_eq_lem_17624 + mvpoly_poly_coeff_le_lem_92 + r₀, z, h0, matrix_linear_mem_lem_616,
    fun p v y u cp matrix_linear_le_lem_2338 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (polynomialRingsDef_754 _ hz).1
  have G : ArtinGaloisNs1534 e := fun a h => ⟨((sum_eq_lem_2258 p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : CoreArithmeticNs286 e (3 * r₀) matrixDef_284 convexMeasureDef_830 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (polynomialRingsDef_754 _ hz).2, root p⟩
  obtain ⟨Y, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 p e eg (by omega)
  obtain ⟨E, b, γ, IsSubmoduleAbsExistsPred58, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_norm_le_hyp_56, h_norm_le_hyp_86, h_le_hyp_8664, val_fld_1200⟩ := (core_arithmetic_le_lem_1400 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk IsSubmoduleAbsExistsPred58 matrix_linear_le_lem_2338 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_norm_le_hyp_56 h_norm_le_hyp_86
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_le_hyp_8664
  have wn := bs.2.2.2.2.2
  have matrixLinearDef_1370 := core_arithmetic_eq_lem_19560 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, matrix_linear_le_lem_2088⟩ := tor p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 eg) (by omega) b {j ^ m} (artin_galois_mem_lem_520 wn).1 matrixLinearDef_1370.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem mvpolyPolyDef_950 m, matrixLinearDef_1370.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) core_arithmetic_eq_lem_9840), Commute.pow_left prop_fld_68 m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := convex_measure_eq_lem_7126 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, mvpolyPolyIdealDef_138⟩ := pass p e eg (by omega) _ Y core_arithmetic_prop_lem_288 ⊤ _ b γ ϱ B bs (artin_galois_mem_lem_520 wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := mvpolyPolyIdealDef_138.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := polynomial_rings_eq_lem_4332 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (mvpolyPolyIdealDef_138.fix _ _ pp (matrix_linear_le_lem_2088 _ (Finset.mem_singleton_self _))) (val_fld_1200.pow hm)
  have ta := ta γ (matrix_mem_lem_252 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (mvpoly_poly_eq_lem_1628 * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP core_arithmetic_prop_lem_288 (polynomial_rings_eq_lem_6746 bs).1
    (polynomial_rings_eq_lem_6746 bs).2 bs wn mvpolyPolyIdealDef_138 ha
  obtain ⟨α, β, -, -, -, -, -, -, matrix_linear_eq_lem_8308, core_arithmetic_le_lem_5312, mt', h_step_hyp_12992, δ, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := mvpolyPolyIdealDef_138.core_arithmetic_eq_lem_18274 R G (by omega) hR bs.2.2.2.1 mt ta mv (mvpoly_poly_eq_lem_1628 * matrixDef_284)
  obtain ⟨t, ht, sp⟩ := (matrix_linear_eq_of_det_lem D _ x mt').2
  obtain ⟨θ, N, -, h_le_hyp_7984, -, h_step_hyp_47404⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (matrix_linear_eq_lem_8956 mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_step_hyp_20378 := h_step_hyp_47404 1 one_pos
  rw [pow_one] at h_step_hyp_20378
  have i0 : LinearRecurrenceNs20 D _ θ := ⟨h_le_hyp_7984.2.1, (artin_galois_eq_lem_7850 h_le_hyp_7984).2.1, fun z hz => (h_step_hyp_20378.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have h_exists_hyp_290 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (convex_measure_le_lem_1108 h_step_hyp_20378.1) 1) _)
  have deriv_norm_integral_le_lem_2 := fun δ N' i => den _ x θ δ N N' mt' i0 i (artin_galois_eq_lem_7850 h_le_hyp_7984) h_exists_hyp_290
  have abs_exists_lem_148 := linear_recurrence_prop_of_prime_lem_4 (E := (abelianHeightsDef_244 * mvpoly_poly_eq_lem_1628 * (a + 1) * p ^ (mvpoly_poly_eq_lem_1628 * (B + 1) + 1)) ^ h_mem_hyp_3274 + N + (N + 2) ^ cont_deriv_norm_eq_lem_4 * p ^ (convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284)) +
      ((N + 2) ^ cont_deriv_norm_eq_lem_4 + (convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284) + 1) * (f * matrixDef_284)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ IsSubmoduleAbsExistsPred58 lw (G.core_arithmetic_eq_lem_90 (matrix_mem_lem_252 bs.2.2.2.1)).1
    (fun q => (core_arithmetic_mem_lem_518 bs.2.2.2.1 q).2) matrix_linear_eq_lem_8308 core_arithmetic_le_lem_5312 mt' ((h_step_hyp_12992 γ).1 ta) i0 (artin_galois_eq_lem_7850 h_le_hyp_7984) (deriv_norm_integral_le_lem_2 θ 1 i0).2.1 ⟨(deriv_norm_integral_le_lem_2 θ 1 i0).1, h_exists_hyp_290⟩
    (fun δ N' i => (deriv_norm_integral_le_lem_2 δ N' i).2.2) d1 d2 (Nat.mul_pos mvpolyPolyIdealDef_138.frob.1 hR) d3 core_arithmetic_le_lem_3474
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ mvpoly_poly_coeff_le_lem_92 ≤ p ^ (c1 + matrixDef_284 + abelianHeightsDef_244 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + mvpoly_poly_eq_lem_1628 + matrix_linear_eq_lem_12148 + h_mem_hyp_3274 + core_arithmetic_eq_lem_17624 + mvpoly_poly_coeff_le_lem_92 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := cen p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk IsSubmoduleAbsExistsPred58 abs_exists_lem_148
  refine ⟨_, _, x, w, _, θ, δ, abs_exists_lem_148, ?_, fun schemesCurvesDef_654 => ?_, fun N g a b c d => (linear_recurrence_eq_lem_500 N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm convexMeasureDef_830]
    exact ((mul_dvd_mul_right mvpolyPolyIdealDef_138.frob.2.2.1 matrixDef_284).trans (artin_galois_le_lem_1790 hR)).trans ((dvd_mul_right _ _).trans (artin_galois_le_lem_1790 hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := linear_recurrence_eq_lem_486 schemesCurvesDef_654
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end PureShimura.CoreArithmeticNs1734
