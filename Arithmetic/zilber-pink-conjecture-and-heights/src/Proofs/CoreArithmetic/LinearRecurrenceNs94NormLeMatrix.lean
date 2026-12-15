import Proofs.ArtinGalois.SchemesCurvesNsCoreArithmeticNs1070
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs.LinearRecurrenceNs94
open Matrix Complex PureShimura.L

section
variable {ι : Type} {n : ℕ} (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 n ℂ)) {A : CoreArithmeticNs1920 n ℂ} {d : ι → ℂ} {w : IsPolynomialRingsEqPred490 n ℂ} {μ : ℂ} {j k : ι}
theorem norm_le_of_matrix_abs_lem_2 (h : ∀ i, A *ᵥ e i = d i • e i) (w : IsPolynomialRingsEqPred490 n ℂ) (k : ι) : e.repr (A *ᵥ w) k = d k * e.repr w k :=
  LinearMap.congr_fun (e.ext (f₁ := e.coord k ∘ₗ A.mulVecLin) (f₂ := d k • e.coord k) fun i => by
    classical
    simp only [LinearMap.comp_apply, mulVecLin_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with q <;> simp [q]) w
theorem core_arithmetic_eq_zero_lem_128 (h : ∀ i, A *ᵥ e i = d i • e i) (q : A *ᵥ w = μ • w) (n : d k ≠ μ) : e.repr w k = 0 := by
  have := norm_le_of_matrix_abs_lem_2 e h w k
  rw [q, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n.symm
theorem mvpoly_poly_eq_lem (h : ∀ k, k ≠ j → e.repr w k = 0) : w = e.repr w j • e j := e.repr.injective (Finsupp.ext fun k => by
  classical
  rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_apply]
  split_ifs with q
  · simp [q]
  · simp [h k (Ne.symm q)])
theorem matrix_eq_lem_776 {B : CoreArithmeticNs1920 n ℂ} (h : ∀ i, A *ᵥ e i = B *ᵥ e i) : A = B :=
  ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := A.mulVecLin) (f₂ := B.mulVecLin) h))
end

variable {D : PolynomialRingsNs280} {r : ℕ} {e : Module.Basis (Fin r × Fin 3) ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} {σ τ : Fin r} {w : IsPolynomialRingsEqPred490 D.n ℂ}
def wt (σ : Fin r) (i : Fin r × Fin 3) : ℂ := if σ = i.1 then 1 - (i.2.1 : ℂ) else 0
theorem weighted_homog_sum_iff_lem (σ : Fin r) (a : Fin 3) : wt σ (σ, a) = 1 - (a.1 : ℂ) := if_pos rfl
theorem abs_eq_lem_1320 {i : Fin r × Fin 3} (h : σ ≠ i.1) : wt σ i = 0 := if_neg h
theorem nz {a : Fin 3} (n : a ≠ 1) : 1 - (a.1 : ℂ) ≠ 0 := fun z => n (Fin.ext (Nat.cast_eq_one.1 (sub_eq_zero.1 z).symm))
def matrix_linear_le_of_matrix_lem_2 (c : ℂ) (p q : Fin 3 → ℂ) : Fin 3 → ℂ := ![p 1 * q 0 - p 0 * q 1, c * (p 0 * q 2 - p 2 * q 0), p 2 * q 1 - p 1 * q 2]
variable (e) in
def MatrixLinearNs1676 : Prop := ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = wt σ i • e i
variable (e) in
def suppCoeffDef (σ : Fin r) (p : Fin 3 → ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := p 0 • e (σ, 0) + p 1 • e (σ, 1) + p 2 • e (σ, 2)
theorem sum_eq_lem_2308 (x : IsPolynomialRingsEqPred490 D.n ℂ) : ∃ p : Fin r → Fin 3 → ℂ, x = ∑ σ, suppCoeffDef e σ (p σ) := ⟨fun σ a => e.repr x (σ, a),
  (e.sum_repr x).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _))⟩
variable (h : MatrixLinearNs1676 e)
include h
theorem core_arithmetic_eq_lem_23762 (σ i j) : ad D.L ℂ (e (σ, 1)) *ᵥ ad D.L ℂ (e i) *ᵥ e j = (wt σ i + wt σ j) • ad D.L ℂ (e i) *ᵥ e j := by
  have := congrArg (· *ᵥ e j) (matrix_linear_eq_lem_4996 (L := D.L) (e (σ, 1)) (e i))
  simp only [h σ, matrix_linear_eq_zero_lem_1314, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul] at this
  rw [add_smul]
  exact (eq_sub_iff_add_eq.1 this).symm
theorem polynomial_rings_eq_lem_4406 (n : σ ≠ τ) (a b : Fin 3) : ad D.L ℂ (e (σ, a)) *ᵥ e (τ, b) = 0 := by
  rcases eq_or_ne a 1 with rfl | p
  · rw [h, abs_eq_lem_1320 n, zero_smul]
  rcases eq_or_ne b 1 with rfl | q
  · rw [matrix_eq_lem_1910, h, abs_eq_lem_1320 n.symm, zero_smul, neg_zero]
  refine e.forall_coord_eq_zero_iff.1 fun k => ?_
  rcases eq_or_ne σ k.1 with rfl | s
  · exact core_arithmetic_eq_zero_lem_128 e (h τ) (core_arithmetic_eq_lem_23762 h τ _ _) (by rw [abs_eq_lem_1320 n.symm, abs_eq_lem_1320 (i := (k.1, a)) n.symm, weighted_homog_sum_iff_lem, zero_add]; exact (nz q).symm)
  · exact core_arithmetic_eq_zero_lem_128 e (h σ) (core_arithmetic_eq_lem_23762 h σ _ _) (by rw [abs_eq_lem_1320 s, abs_eq_lem_1320 (i := (τ, b)) n, weighted_homog_sum_iff_lem, add_zero]; exact (nz p).symm)
theorem tor (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) : (∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0) ∧
    ∀ σ a, ad D.L ℂ w *ᵥ e (σ, a) = (e.repr w (σ, 1) * (1 - (a.1 : ℂ))) • e (σ, a) := by
  have a : ∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0 := fun k n =>
    core_arithmetic_eq_zero_lem_128 e (h k.1) ((z _).trans (zero_smul ℂ w).symm) ((weighted_homog_sum_iff_lem k.1 k.2).trans_ne (nz n))
  refine ⟨a, fun σ b => ?_⟩
  conv_lhs => rw [← e.sum_repr w, sum_mem_lem_2116, sum_mulVec]
  rw [Finset.sum_eq_single (σ, 1) (fun k _ n => ?_) (by simp), matrix_linear_eq_zero_lem_1314, smul_mulVec, h, weighted_homog_sum_iff_lem, smul_smul]
  rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]
  rcases eq_or_ne k.2 1 with q | q
  · exact smul_eq_zero_of_right _ (polynomial_rings_eq_lem_4406 h (fun s => n (Prod.ext s q)) k.2 b)
  · exact smul_eq_zero_of_left (a k q) _
theorem core_arithmetic_eq_lem_5314 (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) (q : ∀ τ, σ ≠ τ → ad D.L ℂ w *ᵥ e (τ, 0) = 0) :
    w = e.repr w (σ, 1) • e (σ, 1) := mvpoly_poly_eq_lem e fun ⟨τ, a⟩ n => by
  rcases eq_or_ne a 1 with rfl | p
  · simpa [e.ne_zero] using ((tor h z).2 τ 0).symm.trans (q τ fun s => n (by rw [s]))
  · exact (tor h z).1 _ p
theorem sum_eq_lem_104 : ∃ c : Fin r → ℂ, ∀ p q : Fin r → Fin 3 → ℂ,
    ad D.L ℂ (∑ σ, suppCoeffDef e σ (p σ)) *ᵥ ∑ σ, suppCoeffDef e σ (q σ) = ∑ σ, suppCoeffDef e σ (matrix_linear_le_of_matrix_lem_2 (c σ) (p σ) (q σ)) := by
  choose c hc using fun σ => (⟨_, core_arithmetic_eq_lem_5314 h (fun τ => by
      rw [core_arithmetic_eq_lem_23762 h]
      rcases eq_or_ne τ σ with rfl | n
      · rw [weighted_homog_sum_iff_lem, weighted_homog_sum_iff_lem]; norm_num
      · rw [abs_eq_lem_1320 n, abs_eq_lem_1320 n, add_zero, zero_smul]) fun τ n => by
      rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, polynomial_rings_eq_lem_4406 h n, polynomial_rings_eq_lem_4406 h n, mulVec_zero, mulVec_zero, sub_zero]⟩ :
    ∃ c : ℂ, ad D.L ℂ (e (σ, 0)) *ᵥ e (σ, 2) = c • e (σ, 1))
  refine ⟨c, fun p q => ?_⟩
  rw [sum_mem_lem_2116, sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 0) = e (σ, 0) := by rw [h, weighted_homog_sum_iff_lem]; simp
  have b : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 2) = -e (σ, 2) := by rw [h, weighted_homog_sum_iff_lem]; norm_num
  rw [mulVec_sum, Finset.sum_eq_single σ (fun τ _ n => by
    simp only [suppCoeffDef, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, polynomial_rings_eq_lem_4406 h n.symm, smul_zero, add_zero]) (by simp)]
  simp only [suppCoeffDef, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, matrix_linear_eq_zero_lem_986, a, b, hc, matrix_linear_le_of_matrix_lem_2, cons_val,
    matrix_eq_lem_1910 (e (σ, 0)) (e (σ, 1)), matrix_eq_lem_1910 (e (σ, 2)) (e (σ, 1)), matrix_eq_lem_1910 (e (σ, 2)) (e (σ, 0))]
  module
theorem log_norm_eventually_lem_2 (x u v : IsPolynomialRingsEqPred490 D.n ℂ) : ad D.L ℂ x *ᵥ ad D.L ℂ (ad D.L ℂ x *ᵥ u) *ᵥ ad D.L ℂ x *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := sum_eq_lem_104 h
  obtain ⟨x, rfl⟩ := sum_eq_lem_2308 (e := e) x
  obtain ⟨u, rfl⟩ := sum_eq_lem_2308 (e := e) u
  obtain ⟨v, rfl⟩ := sum_eq_lem_2308 (e := e) v
  rw [hc, hc, hc, hc]
  exact Finset.sum_eq_zero fun σ _ => by simp only [suppCoeffDef, matrix_linear_le_of_matrix_lem_2, cons_val]; module
theorem core_arithmetic_eq_lem_8082 (a : Fin r → ℂ) : ∃ Ω : CoreArithmeticNs1920 D.n ℂ, (∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) ∧ ∀ i, Ω *ᵥ e i = a i.1 • e i := by
  obtain ⟨c, hc⟩ := sum_eq_lem_104 h
  obtain ⟨Ω, q⟩ : ∃ Ω : CoreArithmeticNs1920 D.n ℂ, ∀ i, Ω *ᵥ e i = a i.1 • e i := ⟨LinearMap.toMatrix' (e.constr ℂ fun i => a i.1 • e i),
    fun i => (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis ℂ _ i)⟩
  have s : ∀ p : Fin r → Fin 3 → ℂ, Ω *ᵥ ∑ σ, suppCoeffDef e σ (p σ) = ∑ σ, suppCoeffDef e σ (a σ • p σ) := fun p => by
    simp only [mulVec_sum, suppCoeffDef, mulVec_add, mulVec_smul, q, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ω, fun x => ext_iff_mulVec.2 fun y => ?_, q⟩
  obtain ⟨x, rfl⟩ := sum_eq_lem_2308 (e := e) x
  obtain ⟨y, rfl⟩ := sum_eq_lem_2308 (e := e) y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, s, s, hc]
  exact Finset.sum_congr rfl fun σ _ => by simp only [suppCoeffDef, matrix_linear_le_of_matrix_lem_2, cons_val, Pi.smul_apply, smul_eq_mul]; module
theorem core_arithmetic_eq_lem_19928 {Ω : CoreArithmeticNs1920 D.n ℂ} (c : ∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) (i : Fin r × Fin 3) :
    Ω *ᵥ e i = e.repr (Ω *ᵥ e (i.1, 1)) (i.1, 1) • e i := by
  obtain ⟨σ, a⟩ := i
  have k : ∀ x y, ad D.L ℂ (Ω *ᵥ x) *ᵥ y = Ω *ᵥ ad D.L ℂ x *ᵥ y := fun x y => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, ← c, ← mulVec_mulVec, matrix_eq_lem_1910 x, mulVec_neg]
  have z : ∀ τ, ad D.L ℂ (e (τ, 1)) *ᵥ Ω *ᵥ e (σ, 1) = 0 := fun τ => by
    rw [matrix_eq_lem_1910, k, h]; simp [wt]
  rcases eq_or_ne a 1 with rfl | n
  · exact core_arithmetic_eq_lem_5314 h z fun τ q => by rw [k, polynomial_rings_eq_lem_4406 h q, mulVec_zero]
  have := (tor h z).2 σ a
  rw [k, h, weighted_homog_sum_iff_lem, mulVec_smul, mul_comm, mul_smul] at this
  exact smul_right_injective _ (nz n) this
theorem core_arithmetic_eq_lem_7054 {g : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs2814 D.L g) (f : ∀ σ, g *ᵥ e (σ, 1) = e (σ, 1)) (i : Fin r × Fin 3) : ∃ l : ℂ, g *ᵥ e i = l • e i := by
  obtain ⟨σ, b⟩ := i
  rcases eq_or_ne b 1 with rfl | n
  · exact ⟨1, (f σ).trans (one_smul _ _).symm⟩
  refine ⟨_, mvpoly_poly_eq_lem e fun ⟨τ, c⟩ q => core_arithmetic_eq_zero_lem_128 e (h σ) (μ := 1 - (b.1 : ℂ)) (by rw [← f σ, ← a.matrix_linear_le_of_matrix_lem_2, h, weighted_homog_sum_iff_lem, mulVec_smul]) ?_⟩
  rcases eq_or_ne σ τ with rfl | s
  · exact fun z => q (Prod.ext rfl (Fin.ext (Nat.cast_injective (sub_right_injective ((weighted_homog_sum_iff_lem _ _).symm.trans z)))))
  · exact (abs_eq_lem_1320 s).trans_ne (nz n).symm

end PureShimura.SchemesCurvesNs.LinearRecurrenceNs94
