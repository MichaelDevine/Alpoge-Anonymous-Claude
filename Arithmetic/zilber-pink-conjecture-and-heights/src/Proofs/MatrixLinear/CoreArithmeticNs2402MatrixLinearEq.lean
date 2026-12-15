import Proofs.MatrixLinear.CoreArithmeticNs2402MatrixLinearNs898
import Proofs.MatrixLinear.MatrixLinearNs1720MatrixLinearMvpoly
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
open Matrix Set PureShimura.MatrixLinearNs1452.MatrixLinearNs1444 Filter Topology
open IsNilpotent (exp)
open E (CoreArithmeticNs1252 ArtinGaloisNs2082 core_arithmetic_eq_lem_218)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : CoreArithmeticNs632 n K} {B B' g ω ε T : CoreArithmeticNs1920 n K} {h s y : IsPolynomialRingsEqPred490 n K}
theorem matrix_linear_eq_of_mvpoly_poly_lem {κ : Type} {W : κ → Submodule K (IsPolynomialRingsEqPred490 n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : CoreArithmeticNs1920 n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (IsPolynomialRingsEqPred490 n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (IsPolynomialRingsEqPred490 n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem det_ne_zero_of_lin_indep_lem (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * mvpoly_poly_tot_deg_le_lem_236 K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, mvpoly_poly_tot_deg_le_lem_236, matrix_linear_eq_lem_9580, mulVec_smul]⟩
theorem MatrixLinearNs1262.matrix_eq_lem_1490 (t : MatrixLinearNs1262 T) : ∃ B B' c, B * B' = 1 ∧ B * mvpoly_poly_tot_deg_le_lem_236 K c = T * B :=
  let ⟨B, B', e, k⟩ := matrix_linear_eq_of_mvpoly_poly_lem t; let ⟨c, f⟩ := det_ne_zero_of_lin_indep_lem fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem MatrixLinearNs1262.gen (t : MatrixLinearNs1262 T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.matrix_eq_lem_1490
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, mvpoly_poly_tot_deg_le_lem_236, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases polynomial_rings_lt_lem_158 : w = 0
  · exact ⟨0, by simp [polynomial_rings_lt_lem_158]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 polynomial_rings_lt_lem_158
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, matrix_linear_iff_lem_868.1 (show w ∈ LinearRecurrenceNs128 K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem MatrixLinearNs2444.matrix_linear_exists_lem_792 (l : MatrixLinearNs2444 A) (h : IsPolynomialRingsEqPred490 n K) : ∃ B B' : CoreArithmeticNs1920 n K, B * B' = 1 ∧ ∀ s, PolynomialRingsNs1066 A h s → ∃ c, B * mvpoly_poly_tot_deg_le_lem_236 K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := matrix_linear_eq_of_mvpoly_poly_lem (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // PolynomialRingsNs1066 A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.matrix_linear_le_of_matrix_lem_2 _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => det_ne_zero_of_lin_indep_lem fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def val_lt_lem_128 (e : B * B' = 1) : CoreArithmeticNs1920 n K →+* CoreArithmeticNs1920 n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem core_arithmetic_eq_lem_24244 (g) : val_lt_lem_128 e g = B' * g * B := rfl
theorem matrix_linear_eq_lem_3128 (g y) : val_lt_lem_128 e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [core_arithmetic_eq_lem_24244, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem artin_galois_mem_lem_802 {e' : B' * B = 1} (g) : val_lt_lem_128 e' (val_lt_lem_128 e g) = g := by rw [core_arithmetic_eq_lem_24244, core_arithmetic_eq_lem_24244, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem abs_le_of_sum_lem (y : IsPolynomialRingsEqPred490 n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem artin_galois_eq_of_matrix_lem (x : IsPolynomialRingsEqPred490 n K) : ∃ y, x = B' *ᵥ y := ⟨_, (abs_le_of_sum_lem (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : IsPolynomialRingsEqPred490 n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← abs_le_of_sum_lem e y, z, abs_le_of_sum_lem e]
theorem matrix_linear_eq_zero_lem_1580 (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def PolynomialRingsNs756 : Prop := ∀ y, A' (B' *ᵥ y) = val_lt_lem_128 e (A y)
theorem matrix_linear_exists_lem_626 (A : CoreArithmeticNs632 n K) : ∃ A', PolynomialRingsNs756 A A' e := ⟨matrixLinearDef_444 B' (submodule_iff_lem_122 B (matrix_linear_mem_lem_2048 B A)), fun y => by rw [matrix_linear_eq_lem_11476, matrix_linear_eq_lem_4584, matrix_linear_eq_lem_1124, abs_le_of_sum_lem e, core_arithmetic_eq_lem_24244, mul_assoc]⟩
variable {e} (ρ : PolynomialRingsNs756 A A' e)
include ρ
theorem PolynomialRingsNs756.symm (e' : B' * B = 1) : PolynomialRingsNs756 A' A e' := fun x => by rw [← abs_le_of_sum_lem e' x, ρ, artin_galois_mem_lem_802, abs_le_of_sum_lem e']
theorem PolynomialRingsNs756.artinGaloisDef_8 (a : MatrixLinearNs2814 A g) : MatrixLinearNs2814 A' (val_lt_lem_128 e g) := fun x => by
  obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem e x; rw [matrix_linear_eq_lem_3128, ρ, ρ, ← map_mul, ← map_mul, a]
theorem PolynomialRingsNs756.coeff_eq_lem_6 (a : ω ∈ MatrixLinearNs730 A) : val_lt_lem_128 e ω ∈ MatrixLinearNs730 A' := mvpoly_poly_eq_lem_914.2 fun x => by
  obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem e x; rw [ρ, ← map_mul, ← map_mul, mvpoly_poly_eq_lem_914.1 a]
theorem PolynomialRingsNs756.witt_subspace_eq_lem_6 (a : g ∈ MatrixLinearNs898 A ε) : val_lt_lem_128 e g ∈ MatrixLinearNs898 A' (val_lt_lem_128 e ε) := ⟨matrix_linear_prop_lem_208 (P := fun g => val_lt_lem_128 e g ∈ PolynomialRingsNs654 A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (val_lt_lem_128 e), ← map_sub, ← map_mul, a.2]⟩
theorem PolynomialRingsNs756.subsetLogPrice (a : PolynomialRingsNs1066 A h s) : PolynomialRingsNs1066 A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.matrix_eq_lem_1490
  refine ⟨submodule_eq_lem_30 (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, core_arithmetic_eq_lem_24244, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem e x
  rw [ρ, matrix_linear_eq_lem_3128] at z ⊢
  rw [a.2 y (matrix_linear_eq_zero_lem_1580 e z), mulVec_zero]
theorem PolynomialRingsNs756.la (l : MatrixLinearNs2444 A) : MatrixLinearNs2444 A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := artin_galois_eq_of_matrix_lem e x
  · obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem e y; rw [ρ, ρ, matrix_linear_eq_lem_3128, matrix_linear_eq_lem_3128, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem e y; rw [ρ, matrix_linear_eq_lem_3128, ρ, ρ, l.matrix_linear_le_of_matrix_lem_2, map_sub (val_lt_lem_128 e), map_mul (val_lt_lem_128 e), map_mul (val_lt_lem_128 e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (val_lt_lem_128 e), core_arithmetic_eq_lem_24244, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem matrix_linear_prop_lem_2464 {Λ : MatrixMatrixSumStruct n} (a : ∀ α : CoreArithmeticNs1920 n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ MatrixLinearNs730 (L.matrixDef_478 Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.matrixDef_478 Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.matrix_linear_eq_lem_13338]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (artinGaloisDef_934 (e ▸ mvpoly_poly_eq_lem_914.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem artin_galois_prop_of_val_lem_6 (ex : CoreArithmeticNs3740.ConvexMeasureStruct90) (fx : IsFinrankSubmoduleAbsExistsPred2) {A : CoreArithmeticNs632 n ℚ_[p]} {ε : CoreArithmeticNs1920 n ℚ_[p]} {h : IsPolynomialRingsEqPred490 n ℚ_[p]} (l : MatrixLinearNs2444 A) (t : MatrixLinearNs1262 (A h)) (cen : ε ∈ MatrixLinearNs730 A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (polynomialRingsDef_528 : ∀ ω ∈ MatrixLinearNs730 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (prod_mem_of_submodule_lem_12 : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ MatrixLinearNs730 A, ∃ s, PolynomialRingsNs1066 A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (CoreArithmeticNs1920 n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, MatrixLinearNs2814 A g.1 ∧ ∀ ω ∈ MatrixLinearNs730 A, Commute ω g.1)
    (g2 : ∀ g : (CoreArithmeticNs1920 n ℚ_[p])ˣ, g.1 ∈ MatrixLinearNs898 A ε → g ∈ G) (coreArithmeticDef_2204 : ∀ g ∈ G, ArtinGaloisNs2372 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, ArtinGaloisNs2372 R g.1) → ∃ x ∈ MatrixLinearNs898 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, ArtinGaloisNs2372 C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.matrix_linear_exists_lem_792 h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := matrix_linear_exists_lem_626 e A
  have ρ' := ρ.symm e'
  have matrixDetMatrixDef_20 : ∀ s, PolynomialRingsNs1066 A h s → ∃ c, A' (B' *ᵥ s) = mvpoly_poly_tot_deg_le_lem_236 _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, core_arithmetic_eq_lem_24244, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := matrixDetMatrixDef_20 h ⟨t, fun _ => id⟩
  have σ : IsMultiplicativeSpectrumPoint A' (val_lt_lem_128 e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.coeff_eq_lem_6 cen, by rw [← map_mul, idem], by rw [matrix_linear_eq_lem_3128, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem e y
    · rw [← artin_galois_mem_lem_802 (e := e') (e' := e) ω] at c ⊢
      rw [matrix_linear_eq_lem_3128] at a c
      rw [← map_mul, polynomialRingsDef_528 _ (ρ'.coeff_eq_lem_6 w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (matrix_linear_eq_zero_lem_1580 e c), map_zero]
    · rw [ρ] at b
      rw [matrix_linear_eq_lem_3128] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (prod_mem_of_submodule_lem_12 y (inj e a) (matrix_linear_eq_zero_lem_1580 e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.coeff_eq_lem_6 w, _, ρ.subsetLogPrice q, (matrix_linear_eq_lem_3128 ω s).symm⟩
    · exact matrixDetMatrixDef_20 y (by simpa only [abs_le_of_sum_lem e] using ρ'.subsetLogPrice a)
  obtain ⟨c, b⟩ := norm_iff_lem_56.1 (ConvexMeasureNs2218.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := norm_iff_lem_56.1 (ConvexMeasureNs2218.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (CoreArithmeticNs1920 n ℚ_[p])ˣ →* (CoreArithmeticNs1920 n ℚ_[p])ˣ, ∀ g, (φ g).1 = val_lt_lem_128 e' g.1 := ⟨Units.map (val_lt_lem_128 e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, core_arithmetic_ne_zero_lem_70⟩ : ∃ φ : (CoreArithmeticNs1920 n ℚ_[p])ˣ →* (CoreArithmeticNs1920 n ℚ_[p])ˣ, ∀ g, (φ g).1 = val_lt_lem_128 e g.1 := ⟨Units.map (val_lt_lem_128 e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = val_lt_lem_128 e (φ g).1 := fun g => by rw [p1, artin_galois_mem_lem_802]
  have coreArithmeticDef_2492 : ∀ x ∈ MatrixLinearNs898 A' (val_lt_lem_128 e ε), val_lt_lem_128 e' x ∈ MatrixLinearNs898 A ε := fun x q => by have := ρ'.witt_subspace_eq_lem_6 q; rwa [artin_galois_mem_lem_802] at this
  have complexAnalyticDef_134 : ∀ {R g}, ArtinGaloisNs2372 R g → ArtinGaloisNs2372 (n * (n * (c' * R) * c)) (val_lt_lem_128 e g) := fun q => core_arithmetic_eq_lem_25378 (core_arithmetic_eq_lem_25378 (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.matrix_linear_prop_of_matrix_lem ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.artinGaloisDef_8 (g1 _ q).1, fun ω w => ?_⟩
      rw [← artin_galois_mem_lem_802 (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.coeff_eq_lem_6 w)).map (val_lt_lem_128 e))
    (fun g q => g2 (φ g) (by rw [p1]; exact coreArithmeticDef_2492 _ q)) (norm_iff_lem_56.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (val_lt_lem_128 e), ← map_sub, ← map_mul]
      exact complexAnalyticDef_134 (coreArithmeticDef_2204 _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact complexAnalyticDef_134 (r _ a)⟩
  refine ⟨val_lt_lem_128 e' x, coreArithmeticDef_2492 x x1, val_lt_lem_128 e' x', by rw [← map_mul, core_arithmetic_le_lem_5742, map_one], fun g a => ?_⟩
  rw [← artin_galois_mem_lem_802 (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← core_arithmetic_ne_zero_lem_70]
  exact core_arithmetic_eq_lem_25378 (core_arithmetic_eq_lem_25378 (b ()) (core_arithmetic_le_lem_5916 (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, core_arithmetic_ne_zero_lem_70, artin_galois_mem_lem_802])]))) (b' ())
theorem matrix_linear_eq_lem_400 {a b : CoreArithmeticNs1920 n ℚ_[p]} (s : ArtinGaloisNs2372 1 a) (t : ArtinGaloisNs2372 1 b) : ArtinGaloisNs2372 1 (a * b) := card_norm_le_of_matrix_lem_2 (S := PadicInt.subring p) s t
theorem matrix_linear_eq_lem_7526 {a b : CoreArithmeticNs1920 n ℚ_[p]} (s : ArtinGaloisNs2372 1 a) (t : ArtinGaloisNs2372 1 b) : ArtinGaloisNs2372 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem cont_eventually_lem_18 : ArtinGaloisNs2372 1 (1 : CoreArithmeticNs1920 n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem matrix_linear_eventually_of_cont_lem_2 {F : CoreArithmeticNs1920 n ℚ_[p] → CoreArithmeticNs1920 n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, ArtinGaloisNs2372 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem matrix_linear_eq_lem_3984 (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) {D : PolynomialRingsNs280} (s : W.IsPolynomialRingsNeZeroPred D) : E.ArtinGaloisNs452 D := fun a z => by
  obtain ⟨⟨U, c1, c2, matrix_linear_eq_lem_12938⟩, -⟩ := prod_mem_of_submodule_lem_12 D
  obtain ⟨t, y, -⟩ := matrix_linear_eq_lem_12938 _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.cen U by rw [c1.sup_eq_top]; trivial)
    rw [L.matrix_linear_eq_lem_7480, add_mulVec, L.matrix_eq_lem_1910 w, L.matrix_linear_iff_lem_1120.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.submodule_iff_lem_198 (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem matrix_linear_eq_lem_7684 {Λ : MatrixMatrixSumStruct n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem matrix_linear_eq_lem_11062 (ex : CoreArithmeticNs3740.ConvexMeasureStruct90) (fx : IsFinrankSubmoduleAbsExistsPred2) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) : IsLinearRecurrenceExistsPred6 := by
  intro D p _ M ε matrix_linear_le_lem_2338 LinearRecurrenceNs110 cp _ ⟨⟨idem, cen, mvpolyPolySumDef_62⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : MatrixLinearNs2444 (L.matrixDef_478 D.L ℚ_[p]) := ⟨L.matrix_eq_lem_1910, L.matrix_linear_eq_lem_4996, fun y z => polynomial_rings_dvd_of_mvpoly_poly_lem (L.det_ne_zero_lem_14 D.mem) fun x => (L.matrix_linear_eq_lem_12614 x y).trans (z x)⟩
  have ce : ε ∈ MatrixLinearNs730 (L.matrixDef_478 D.L ℚ_[p]) := mvpoly_poly_eq_lem_914.2 fun x => (cen x).symm
  have c1 := sub_mem (one_mem _) ce
  have matrix_linear_eq_lem_9940 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have matrix_linear_eq_lem_4104 : ArtinGaloisNs2372 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (cont_eventually_lem_18 i j) (be i j)
  have mvpoly_poly_le_lem_86 : ∀ {a b : CoreArithmeticNs1920 D.n ℚ_[p]}, Commute (1 - ε) a → ArtinGaloisNs2372 1 ((1 - ε) * a) → ArtinGaloisNs2372 1 ((1 - ε) * b) → ArtinGaloisNs2372 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := matrix_linear_eq_lem_400 s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_9940, mul_assoc] at this
  have polynomial_rings_eq_lem : ∀ {x x' : CoreArithmeticNs1920 D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (CoreArithmeticNs1920 D.n ℚ_[p])ˣ :=
    { carrier := {g | (MatrixLinearNs2814 (L.matrixDef_478 D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ MatrixLinearNs730 (L.matrixDef_478 D.L ℚ_[p]), Commute ω g.1) ∧ ArtinGaloisNs2372 1 ((1 - ε) * g.1) ∧ ArtinGaloisNs2372 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.core_arithmetic_le_lem_90 (one_mem _), fun ω _ => .one_right ω⟩, matrix_linear_eq_lem_400 matrix_linear_eq_lem_4104 cont_eventually_lem_18, matrix_linear_eq_lem_400 matrix_linear_eq_lem_4104 cont_eventually_lem_18⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, mvpoly_poly_le_lem_86 (a.1.2 _ c1) a.2.1 b.2.1,
        mvpoly_poly_le_lem_86 (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.core_arithmetic_eq_lem_90 g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := artin_galois_prop_of_val_lem_6 ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (mvpolyPolySumDef_62.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.submodule_matrix_mem_lem_6 ce v).symm)⟩
      show ω *ᵥ L.matrixDef_478 D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.submodule_matrix_mem_lem_6 w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, mvpoly_poly_eq_lem_914.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [sum_eq_lem_1748, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.matrixDef_478 D.L ℚ_[p] (Pi.single i 1) = E.MatrixLinearNs1720.coeff_deg_sum_mem_lem _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.matrix_linear_eq_lem_13338, matrix_linear_eq_lem_7684, matrix_linear_eq_lem_7684]; ext; simp]
      exact congrArg _ ((map_mul (E.MatrixLinearNs1720.coeff_deg_sum_mem_lem _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.MatrixLinearNs1720.coeff_deg_sum_mem_lem _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.core_arithmetic_le_lem_90 a.1, fun ω => matrix_linear_mem_lem_1672 a.1⟩, a.2.symm ▸ matrix_linear_eq_lem_4104, (polynomial_rings_eq_lem a.2 g.mul_inv).symm ▸ matrix_linear_eq_lem_4104⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => matrix_linear_prop_lem_2464 (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.MatrixLinearNs1720.subsetEqualIndicator p D M).topologicalClosure := matrix_linear_prop_lem_208 (P := (· ∈ (E.MatrixLinearNs1720.subsetEqualIndicator p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := matrix_linear_eq_lem_1756 D p M z (matrix_linear_eq_lem_3984 prod_mem_of_submodule_lem_12 matrix_linear_le_lem_2338) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse core_arithmetic_le_lem_5742).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((matrix_linear_eventually_of_cont_lem_2 continuousAt_id).and ((matrix_linear_eventually_of_cont_lem_2 ci).and
    ((matrix_linear_eventually_of_cont_lem_2 (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (matrix_linear_eventually_of_cont_lem_2 (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.MatrixLinearNs1720.core_arithmetic_iff_lem_988 (Fact.out : p.Prime).pos).1 s
  have iq : (E.MatrixLinearNs1720.coeff_deg_sum_mem_lem ℚ_[p] β)⁻¹ = core_arithmetic_eq_lem_218 β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.MatrixLinearNs1720.coeff_deg_sum_mem_lem _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742, id] at r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950
  have val_exists_lem_42 : ∀ {a b : CoreArithmeticNs1920 D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → ArtinGaloisNs2372 1 (a - b) → ArtinGaloisNs2372 1 (ε + (1 - ε) * a) := fun q r => by
    convert matrix_linear_eq_lem_7526 cont_eventually_lem_18 (matrix_linear_eq_lem_400 matrix_linear_eq_lem_4104 r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, val_exists_lem_42 x1.2 r1, val_exists_lem_42 (polynomial_rings_eq_lem x1.2 core_arithmetic_le_lem_5742) r2⟩, fun g q => ?_⟩
  convert core_arithmetic_eq_lem_25378 (core_arithmetic_eq_lem_25378 (matrix_linear_eq_lem_7526 matrix_linear_le_lem_238 cont_eventually_lem_18) (core_arithmetic_le_lem_5916 g q)) (matrix_linear_eq_lem_7526 matrix_linear_le_lem_1950 cont_eventually_lem_18) using 1
  have core_arithmetic_le_lem_306 : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 core_arithmetic_le_lem_5742, one_mul]
  simp only [sub_add_cancel, mul_assoc, core_arithmetic_le_lem_306]
  rfl

end PureShimura.PolynomialRingsNs606.CoreArithmeticNs2402
