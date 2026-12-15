import Proofs.MatrixLinear.PMatrixLinearNs1360

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.U
open Matrix Finset Complex Filter Topology PureShimura PureShimura.L PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P
open MatrixLinearNs826 (CoreArithmeticNs812)
open MatrixLinearNs826.Ab (complex_analytic_iff_lem_56 poly_iff_lem_26)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)

theorem complex_analytic_exists_of_surj_lem {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W) (s : Function.Surjective f) (c : ∀ v, f (A v) = B (f v)) {w : W}
    (h : B w = 0) : ∃ v m, f v = w ∧ (A ^ (m + 1)) v = 0 := by
  obtain ⟨m, ⟨a, b⟩, m0⟩ := ((A.eventually_isCompl_ker_pow_range_pow.and B.eventually_isCompl_ker_pow_range_pow).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  have p : ∀ k v, f ((A ^ k) v) = (B ^ k) (f v) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun v => by rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, c]
  obtain ⟨v, rfl⟩ := s w
  obtain ⟨v₀, h0, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (a.sup_eq_top.ge (Submodule.mem_top (x := v)))
  have : (B ^ (m + 1)) (f (v₀ + (A ^ (m + 1)) x)) = 0 := by rw [pow_succ B, Module.End.mul_apply, h, map_zero]
  rw [map_add, map_add, ← p, LinearMap.mem_ker.1 h0, map_zero, zero_add] at this
  exact ⟨v₀, m, by rw [map_add, Submodule.disjoint_def.1 b.disjoint _ this ⟨_, (p _ x).symm⟩, add_zero], h0⟩
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n : ℕ} {c : MatrixLinearNs2048.MatrixLinearNs44 μ n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}
local notation "AlgClosureLoc2" => algebraMap ℂ (MatrixLinearNs186.M μ)
theorem convex_measure_prop_lem_8 (hy : y ∈ D.X) {S : Set μ.M} (h : ∀ a ∈ S, PolynomialRingsNs1928 μ y a 0 ∧ ∀ z, μ.ξ z a ∈ S) {a} (m : a ∈ S) : a = 0 := by
  have matrix_linear_eq_lem_6810 := fun {x} (p : x ∈ D.X) {a} (o : a ∈ μ.O x) => (complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 p).1 ((μ.hom x p).2.2.2 a o).2.2.2.1
  have k : ∀ w (j : ℕ), ∀ x ∈ D.X, a ∈ μ.O x → PolynomialRingsNs1928 μ x ((μ.ξ (K.B *ᵥ w))^[j] a)
      (iteratedFDeriv ℂ j (fun v => μ.val (K.pt v) a) (K.cd x) fun _ => w) := fun w j => by
    induction j with
    | zero => exact fun x p o => ⟨o, by simp [(K.bij.2 x p).2.1]⟩
    | succ j ih =>
      intro x p o
      rw [Function.iterate_succ_apply', iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
        (AnalyticOnNhd.iteratedFDeriv (s := {K.cd x}) (fun _ e => e ▸ matrix_linear_eq_lem_6810 p o) j _ rfl).differentiableAt]
      refine ⟨matrix_linear_mem_lem_930 p (ih x p o).1 _, (((μ.hom x p).2.2.2 _ (ih x p o).1).2.2.2.2.2 w).symm.trans (congrArg (fun L : _ →L[ℂ] ℂ => L w)
        (EventuallyEq.fderiv_eq ((((poly_iff_lem_26 K.toComplexAnalyticNs30 p).1 ((μ.hom x p).2.2.2 a o).2.2.1).and
          (K.op.1.eventually_mem (K.bij.2 x p).1)).mono fun v q => ?_)))⟩
      have := (ih _ (K.bij.1 v q.2).1 q.1).2
      rwa [(K.bij.1 v q.2).2] at this
  obtain ⟨p, r, b⟩ := matrix_linear_eq_lem_6810 hy (h a m).1.1
  refine ((μ.hom y hy).2.2.2 a (h a m).1.1).2.2.2.2.1 ((poly_iff_lem_26 K.toComplexAnalyticNs30 hy).2 ?_)
  filter_upwards [Metric.eball_mem_nhds _ b.r_pos] with v q
  have := b.hasSum_iteratedFDeriv (y := v - K.cd y) (by simpa [edist_eq_enorm_sub] using q)
  have it : ∀ j : ℕ, (μ.ξ (K.B *ᵥ (v - K.cd y)))^[j] a ∈ S := fun j => by
    induction j with
    | zero => exact m
    | succ j ih => rw [Function.iterate_succ_apply']; exact (h _ ih).2 _
  simp only [fun j => (k (v - K.cd y) j y hy (h a m).1.1).2.symm.trans (h _ (it j)).1.2, smul_zero, add_sub_cancel] at this
  exact this.unique hasSum_zero
theorem complex_analytic_eq_of_submodule_lem (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hy : y ∈ D.X) (W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) (core_arithmetic_le_lem_4580 : ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W)
    (p : ∀ x, D.pm y *ᵥ x ∈ W) (k : ∀ x, MatrixLinearNs650 D x → x ∈ W) : W = ⊤ := by
  by_contra ne
  obtain ⟨f, linear_recurrence_eq_lem_96, le⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 ne)
  obtain ⟨z, hz⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (CombinatoricsGraphNs1064.P.det_eq_lem_170 (D := D))) fun i => f (Pi.single i 1)
  have e : ∀ x, z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x = f x := fun x => by
    rw [dotProduct_mulVec, show _ ᵥ* _ = _ from hz, f.pi_apply_eq_sum_univ]
    exact sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (x i * f ·) (funext fun j => by simp [Pi.single_apply, eq_comm]))
  have w : MatrixLinearNs650 D (star z) := matrix_linear_eq_lem_1558 ch artinGaloisDef_260 artin_galois_le_of_submodule_sum_lem hy fun Z _ => by
    rw [← star_star Z, ← core_arithmetic_eq_lem_14418, ← core_arithmetic_eq_lem_22990, star_eq_zero]
    refine eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun u => ?_)
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    refine (ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216 y _ u).symm.trans ((toBilin'_apply' _ _ _).trans ?_)
    have a := core_arithmetic_le_lem_4580 (star Z) _ (p u)
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, matrix_eq_lem_1636, e,
      show f _ = 0 from le (p u), show f _ = 0 from le a, show f _ = 0 from le (core_arithmetic_le_lem_4580 (star Z) _ a), neg_zero, smul_zero, add_zero]
  have := core_arithmetic_eq_zero_lem_792 w (by rw [star_star, e]; exact le (k _ w))
  exact linear_recurrence_eq_lem_96 (LinearMap.ext fun x => by rw [← e, star_eq_zero.1 this]; exact zero_dotProduct _)
section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : Fin n → Matrix σ σ μ.M} {A : Matrix σ σ μ.M} {l : Fin n → σ → μ.M}
variable (c Γ) in
def absDef (i : Fin n) : (σ → μ.M) →ₗ[ℂ] σ → μ.M := (c.δ i).toLinearMap.compLeft σ + (Γ i).vecMulLinear.restrictScalars ℂ
omit [DecidableEq σ] in
theorem card_le_lem_1030 (i s) : absDef c Γ i s = c.δ i ∘ s + s ᵥ* Γ i := rfl
omit [DecidableEq σ] in
theorem complex_analytic_mem_lem_102 (i) (f : μ.M) (s) : absDef c Γ i (f • s) = c.δ i f • s + f • absDef c Γ i s := funext fun k => by
  simp [card_le_lem_1030, smul_vecMul]; ring
theorem witt_eq_lem_22 (p : μ.MatrixLinearNs760 α π) (f : submoduleMatrixMatrixDef_2 α *ᵥ y = y) (hy : y ∈ D.X) {a} (h : a ∈ μ.O y) : PolynomialRingsNs1928 μ y (π a) (μ.val y a) :=
  have := ((p a).2 y hy).1.2 (f.symm ▸ h); ⟨this, (((p a).2 y hy).2 this).trans (congrArg (μ.val · a) f)⟩
theorem matrix_linear_prop_of_matrix_lem (r : c.MatrixLinearNs2330 y) (p : μ.MatrixLinearNs760 α π) (f : submoduleMatrixMatrixDef_2 α *ᵥ y = y) (o : ∀ i j, l i j ∈ μ.O y ∧ ∀ k, Γ i j k ∈ μ.O y) {A₀} (h_step_hyp_42044 : MatrixLinearNs1360 μ y A A₀)
    (fl : ∀ i, A.map (c.δ i) + A * Γ i = (∑ j, c.δ i (π (c.t j)) • (Γ j).map π) * A)
    (IsDerivExistsPred14 : ∀ b, (π ∘ l b) ᵥ* A = ∑ i, c.δ i (π (c.t b)) • l i) {V : ValuationSubring ℂ} {e : ℂ} (e0 : e ≠ 0) (e1 : V.valuation e < 1)
    {x : Fin n → IsPolynomialRingsEqPred490 D.n ℂ} {z : Fin n → ℂ} (matrixLinearDef_166 : ∀ a, V.valuation (z a) = V.valuation e ∧ coeff_deg_sum_mem_lem α *ᵥ x a = z a • x a)
    (d : (of fun b a => μ.val y (μ.ξ (x a) (c.t b))).det ≠ 0) {u : σ → ℂ} {z₀ : ℂ} {m : ℕ} (v : V.valuation z₀ = V.valuation e)
    (g : (A₀ - z₀ • 1) ^ m *ᵥ u = 0) (u0 : ∀ b, (μ.val y ∘ l b) ⬝ᵥ u = 0) : ∃ S : Submodule (μ.O y) (σ → μ.M),
      (∀ b, l b ∈ S) ∧ ∀ s ∈ S, (∀ i, absDef c Γ i s ∈ S) ∧ PolynomialRingsNs1928 μ y (s ⬝ᵥ (AlgClosureLoc2 ∘ u)) 0 := by
  have hy := r.1
  have h_card_subset_hyp_2 := fun b a => matrix_linear_mem_lem_930 hy (r.2 b).1 (x a)
  obtain ⟨du, h_step_hyp_17594⟩ := MatrixLinearNs1360.core_arithmetic_eq_lem_90 hy (S := of fun b a => μ.ξ (x a) (c.t b)) (fun b a => ⟨h_card_subset_hyp_2 b a, rfl⟩) d
  have polynomialRingsDef_1016 := mul_nonsing_inv _ du
  have MatrixLinearNs2698 := nonsing_inv_mul _ du
  generalize (of fun b a => μ.ξ (x a) (c.t b))⁻¹ = G at h_step_hyp_17594 polynomialRingsDef_1016 MatrixLinearNs2698
  let IsCombinatoricsGraphLePred60 : Fin n → (σ → μ.M) →ₗ[ℂ] σ → μ.M := fun a => ∑ i, μ.ξ (x a) (c.t i) • absDef c Γ i
  let Q : (σ → μ.M) →ₗ[ℂ] σ → μ.M := A.vecMulLinear.restrictScalars ℂ ∘ₗ π.toLinearMap.compLeft σ
  have hQ : ∀ s, Q s = (π ∘ s) ᵥ* A := fun _ => rfl
  have Qs : ∀ (f : μ.M) s, Q (f • s) = π f • Q s := fun f s => by
    rw [hQ, hQ, ← smul_vecMul]; exact congrArg (· ᵥ* A) (funext fun k => map_mul π _ _)
  have h_sum_hyp_54 : ∀ a f, ∑ i, μ.ξ (x a) (c.t i) * c.δ i (π f) = z a • π (μ.ξ (x a) f) := fun a f => by
    rw [← c.ch, (p f).1, (matrixLinearDef_166 a).2, map_smul, Derivation.smul_apply, map_smul]
  have cm : ∀ a s, IsCombinatoricsGraphLePred60 a (Q s) = z a • Q (IsCombinatoricsGraphLePred60 a s) := fun a s => by
    have : ∀ i, absDef c Γ i (Q s) = (c.δ i ∘ π ∘ s) ᵥ* A + ∑ j, c.δ i (π (c.t j)) • Q (s ᵥ* Γ j) := fun i => by
      rw [card_le_lem_1030, hQ, show c.δ i ∘ ((π ∘ s) ᵥ* A) = (c.δ i ∘ π ∘ s) ᵥ* A + (π ∘ s) ᵥ* A.map (c.δ i) from funext fun k => by
        simp [vecMul, dotProduct, ← sum_add_distrib, add_comm, mul_comm], vecMul_vecMul, add_assoc, ← vecMul_add, fl, ← vecMul_vecMul,
        vecMul_sum, sum_vecMul]
      exact congrArg _ (sum_congr rfl fun j _ => by
        rw [vecMul_smul, smul_vecMul, hQ]; exact congrArg (_ • · ᵥ* A) (funext fun k => (π.toRingHom.map_vecMul _ _ k).symm))
    simp only [IsCombinatoricsGraphLePred60, LinearMap.sum_apply, LinearMap.smul_apply, this, card_le_lem_1030 (s := s), smul_add, sum_add_distrib, map_add, smul_sum, smul_smul]
    congr 1
    · simp only [← smul_vecMul, ← sum_vecMul, hQ]
      rw [← algebraMap_smul μ.M]
      exact congrArg (· ᵥ* A) (funext fun k => by simp [h_sum_hyp_54, c.ch (x a) (s k), Algebra.smul_def])
    · rw [sum_comm]
      simp only [← sum_smul, h_sum_hyp_54, map_sum, Qs, smul_sum, smul_assoc]
  let s : List (Fin n) × Fin n → σ → μ.M := fun w => w.1.foldr (IsCombinatoricsGraphLePred60 · ·) (∑ b, G w.2 b • l b)
  have eg : ∀ w a, (∀ k, s (w, a) k ∈ μ.O y) ∧ (w.map z).prod • Q (s (w, a)) = z a • s (w, a) := fun w a => by
    induction w with
    | nil =>
      refine ⟨fun k => (congrArg (· ∈ _) (Finset.sum_apply k univ fun b => G a b • l b)).mpr <| sum_mem fun b _ => mul_mem (h_step_hyp_17594 a b).1 (o b k).1, ?_⟩
      have : G.map π * (of fun b i => c.δ i (π (c.t b))) = diagonal (AlgClosureLoc2 ∘ z) * G := by
        rw [← mul_one (of _), ← polynomialRingsDef_1016, ← mul_assoc (of _), show (of fun b i => c.δ i (π (c.t b))) * (of fun b a => μ.ξ (x a) (c.t b)) =
          (of fun b a => μ.ξ (x a) (c.t b)).map π * diagonal (AlgClosureLoc2 ∘ z) from Matrix.ext fun b a => by
            simpa [mul_apply (M := of _), mul_comm, Algebra.smul_def] using h_sum_hyp_54 a (c.t b), ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, MatrixLinearNs2698]
        simp
      simp only [s, List.foldr_nil, List.map_nil, List.prod_nil, one_smul, map_sum, Qs, fun b => (hQ (l b)).trans (IsDerivExistsPred14 b), smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        rw [← sum_smul, ← smul_assoc, Algebra.smul_def (z a)]; exact congrArg (· • l i) ((congrFun₂ this a i).trans (diagonal_mul _ _ _ _))
    | cons j w ih =>
      refine ⟨fun k => ?_, by rw [List.map_cons, List.prod_cons, mul_comm, mul_smul]; erw [← cm, ← map_smul, ih.2, map_smul]; rfl⟩
      show IsCombinatoricsGraphLePred60 j (s (w, a)) k ∈ _
      simp only [IsCombinatoricsGraphLePred60, LinearMap.sum_apply, Finset.sum_apply]
      exact sum_mem fun i _ => mul_mem (h_card_subset_hyp_2 i j) (add_mem ((r.2 i).2 _ (ih.1 k)) (sum_mem (t := univ) fun q _ => mul_mem (ih.1 q) ((o i q).2 k)))
  have IsCoreArithmeticLtPred24 : ∀ {S : Submodule (μ.O y) (σ → μ.M)} {f : Fin n → μ.M} {t : Fin n → σ → μ.M}, (∀ a, f a ∈ μ.O y) → (∀ a, t a ∈ S) →
      ∑ a, f a • t a ∈ S := fun h h' => sum_mem fun a _ => Submodule.smul_mem _ ⟨_, h a⟩ (h' a)
  refine ⟨.span _ (Set.range s), fun b => ?_, fun t h => ?_⟩
  · convert IsCoreArithmeticLtPred24 (h_card_subset_hyp_2 b) fun a => Submodule.subset_span (Set.mem_range_self (f := s) ([], a))
    simp only [s, List.foldr_nil, smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, fun i => (show ∑ a, μ.ξ (x a) (c.t b) * G a i = _ from congrFun₂ polynomialRingsDef_1016 b i), one_apply]
  induction h using Submodule.span_induction with
  | zero => exact ⟨fun i => (map_zero (absDef c Γ i)).symm ▸ zero_mem _, (zero_dotProduct (AlgClosureLoc2 ∘ u)).symm ▸ PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy⟩
  | add _ _ _ _ a b => exact ⟨fun i => (map_add (absDef c Γ i) _ _).symm ▸ add_mem (a.1 i) (b.1 i), by simpa using a.2.add hy b.2⟩
  | smul f t m a => exact ⟨fun i => (complex_analytic_mem_lem_102 i f.1 t).symm ▸ add_mem (Submodule.smul_mem _ ⟨_, (r.2 i).2 _ f.2⟩ m)
      (Submodule.smul_mem _ f (a.1 i)), (smul_dotProduct f.1 t _).symm ▸ mul_zero (μ.val y f) ▸ PolynomialRingsNs1928.mul hy ⟨f.2, rfl⟩ a.2⟩
  | mem t m =>
    obtain ⟨⟨w, a⟩, rfl⟩ := m
    refine ⟨fun i => ?_, ?_⟩
    · convert IsCoreArithmeticLtPred24 (fun j => (h_step_hyp_17594 j i).1) fun j => Submodule.subset_span (Set.mem_range_self (f := s) (j :: w, a))
      show _ = ∑ j, G j i • IsCombinatoricsGraphLePred60 j (s (w, a))
      simp only [IsCombinatoricsGraphLePred60, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, smul_smul]
      rw [sum_comm]
      simp [← sum_smul, fun q => (show ∑ a, G a i * μ.ξ (x a) (c.t q) = _ from
        (sum_congr rfl fun _ _ => mul_comm _ _).trans (congrFun₂ polynomialRingsDef_1016 q i)), one_apply]
    rcases w with _ | ⟨j, w⟩
    · simpa [s, sum_dotProduct] using PolynomialRingsNs1928.sum_eq_zero_lem_46 hy fun b => ⟨(h_step_hyp_17594 a b).1,
        u0 b ▸ PolynomialRingsNs1928.sum_eq_lem_42 hy (fun k => ⟨(o b k).1, rfl⟩) fun k => PolynomialRingsNs1928.const hy (u k)⟩
    obtain ⟨matrix_linear_le_lem_2040, q⟩ := eg (j :: w) a
    have κ : ∀ w : List (Fin n), V.valuation (w.map z).prod = V.valuation e ^ w.length := fun w => by
      induction w with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, (matrixLinearDef_166 i).1, List.length_cons, pow_succ']
    have h_mem_hyp_2270 := (κ (j :: w)).trans_lt (pow_lt_one₀ zero_le' e1 w.length.succ_ne_zero)
    generalize ((j :: w).map z).prod = inf_place_fld_8 at q h_mem_hyp_2270
    have q' : inf_place_fld_8 • (μ.val y ∘ s (j :: w, a)) ᵥ* (A₀ - z₀ • 1) = (z a - inf_place_fld_8 * z₀) • (μ.val y ∘ s (j :: w, a)) := by
      rw [vecMul_sub, vecMul_smul, vecMul_one, smul_sub, sub_smul, smul_smul]
      exact congrArg (· - _) (funext fun k => ((PolynomialRingsNs1928.sum_eq_lem_42 hy (fun i => witt_eq_lem_22 p f hy (matrix_linear_le_lem_2040 i)) fun i => h_step_hyp_42044 i k).smul hy inf_place_fld_8).2.symm.trans
        ((congrArg _ (congrFun q k)).trans (PolynomialRingsNs1928.smul hy _ ⟨matrix_linear_le_lem_2040 k, rfl⟩).2))
    refine (?_ : (μ.val y ∘ s (j :: w, a)) ⬝ᵥ u = 0) ▸ PolynomialRingsNs1928.sum_eq_lem_42 hy (fun k => ⟨matrix_linear_le_lem_2040 k, rfl⟩) fun k => PolynomialRingsNs1928.const hy (u k)
    generalize μ.val y ∘ s (j :: w, a) = ρ at q'
    have tensorPower : ∀ m : ℕ, inf_place_fld_8 ^ m • ρ ᵥ* (A₀ - z₀ • 1) ^ m = (z a - inf_place_fld_8 * z₀) ^ m • ρ := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ' inf_place_fld_8, pow_succ, mul_smul, ← vecMul_vecMul, ← smul_vecMul (inf_place_fld_8 ^ m), ih, smul_vecMul, smul_comm, q', smul_smul, pow_succ]
    have := congrArg (· ⬝ᵥ u) (tensorPower m)
    simp only [smul_dotProduct, ← dotProduct_mulVec, g, dotProduct_zero, smul_zero] at this
    refine (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.2 fun h => h_mem_hyp_2270.ne ?_))
    exact mul_right_cancel₀ ((map_ne_zero V.valuation).2 e0) (by rw [one_mul, ← v, ← map_mul, ← h, (matrixLinearDef_166 a).1, v])
end
def SchemesCurvesNs450 (a : μ.M) : Prop := ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ π, μ.MatrixLinearNs760 (submoduleDef_162 γ) π → π a = a
theorem complex_analytic_prop_of_submodule_val_lem (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (lv : F.CanonicalHeights) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (core_arithmetic_eq_lem_13698 : ∀ W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ x, MatrixLinearNs650 D x → x ∈ W) →
      (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ W, coeff_deg_sum_mem_lem (submoduleDef_162 γ) *ᵥ x ∈ W) → ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W) {N : ℕ} {P : MatrixLinearNs1610 μ.M N n} {e Z : CoreArithmeticNs1920 N μ.M}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (is : D.MatrixLinearNs62 D α) (f : submoduleMatrixMatrixDef_2 α *ᵥ y = y) {V : ValuationSubring ℂ} {ε : ℂ}
    (e0 : ε ≠ 0) (e1 : V.valuation ε < 1)
    (le : LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation ε, Module.End.eigenspace (coeff_deg_sum_mem_lem α).mulVecLin l)
    (p : μ.MatrixLinearNs760 α π) (r : c.MatrixLinearNs2330 y) (h1 : ∀ i, P.t i = c.t i ∧ SchemesCurvesNs450 (c.t i) ∧ ∀ a, P.d i a = c.δ i a)
    (h2 : ∀ i j, (P.l i j ∈ μ.O y ∧ SchemesCurvesNs450 (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ SchemesCurvesNs450 (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ SchemesCurvesNs450 (Z j k))
    (h3 : Z * (of fun i => P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i)) = 1) (rk : (P.l.map (μ.val y)).rank = n)
    (fl : ∀ i, e.map (P.d i) + e * P.Γ i = P.convex_measure_le_lem_46 π.toRingHom (P.d i) * e) (IsDerivExistsPred14 : P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l)
    (u a) : c.row u a = (P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i) := by
  have hy := r.1
  have matrixLinearDef_96 := (matrix_linear_eq_lem_678 is).1
  have h_step_hyp_24560 : ∀ i, ⇑(P.d i) = c.δ i := fun i => funext (h1 i).2.2
  simp only [MatrixLinearNs1610.convex_measure_le_lem_46, h_step_hyp_24560, fun i => (h1 i).1] at fl IsDerivExistsPred14
  let R₀ := of fun b => μ.val y ∘ c.row [] b
  let E := {x | ∃ z, V.valuation z = V.valuation ε ∧ coeff_deg_sum_mem_lem α *ᵥ x = z • x}
  have sp : ∀ W : Submodule ℂ _, E ⊆ W → ∀ x, D.pm y *ᵥ x ∈ W := fun W h x =>
    (le.trans (iSup₂_le fun z v x m => h ⟨z, v, Module.End.mem_eigenspace_iff.1 m⟩)) ⟨x, rfl⟩
  have top : Submodule.span ℂ (R₀.mulVecLin '' E) = ⊤ := top_unique fun v _ => by
    rw [← Submodule.map_span, ← one_mulVec v, ← combinatorics_graph_eq_lem_462 r, ← mulVec_mulVec]
    generalize (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) *ᵥ v = x
    refine ⟨_, sp _ Submodule.subset_span x, sub_eq_zero.1 ((mulVec_sub R₀ _ x).symm.trans (funext fun b =>
      (((idealSubmoduleDef D K μ n c).2 y r).1 _).1.2 ?_ [] b le_rfl))⟩
    rw [mulVec_sub, MatrixLinearNs806.Ab.core_arithmetic_eq_lem_6354 hy, sub_self]
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ (R₀.mulVecLin '' E)
  rw [show Module.finrank ℂ (Submodule.span ℂ (R₀.mulVecLin '' E)) = n by rw [top]; simp] at this
  obtain ⟨g, g1, -, g2⟩ := this
  choose x hx using g1
  choose z hz using fun a => (hx a).1
  have dt : (of fun b a => μ.val y (μ.ξ (x a) (c.t b))).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (by
    convert g2 using 1; ext a b; exact (matrix_linear_prop_lem_1022 r [] b (x a)).2.trans (congrFun (hx a).2 b)))).ne_zero
  have mvpolyPolyDef_950 : ∀ b, (π ∘ c.row [] b) ᵥ* (coeff_deg_sum_mem_lem α).map (algebraMap ℂ μ.M) = ∑ i, c.δ i (π (c.t b)) • c.row [] i := fun b =>
    (matrix_linear_eq_of_det_lem_74 c matrixLinearDef_96 p [] b).symm.trans (funext fun k => (c.ch _ _).trans (by simp [MatrixLinearNs2048.MatrixLinearNs44.row, pull, mul_comm]))
  have h_eq_hyp_8022 : MatrixLinearNs1360 μ y (of fun b i => c.δ i (π (c.t b))) _ := fun b i => ⟨(r.2 i).2 _ (witt_eq_lem_22 p f hy (r.2 b).1).1, rfl⟩
  have ev : ∀ {κ : Type} [Fintype κ] {L : Matrix (Fin n) κ μ.M} {A : Matrix κ κ μ.M} {A₀}, (∀ i j, L i j ∈ μ.O y) → MatrixLinearNs1360 μ y A A₀ →
      L.map π * A = (of fun b i => c.δ i (π (c.t b))) * L →
      L.map (μ.val y) * A₀ = (of fun b i => μ.val y (c.δ i (π (c.t b)))) * L.map (μ.val y) := fun o h_step_hyp_42044 q => Matrix.ext fun i j =>
    (MatrixLinearNs1360.mul hy (fun i j => witt_eq_lem_22 p f hy (o i j)) h_step_hyp_42044 i j).2.symm.trans ((congrArg (μ.val y) (congrFun₂ q i j)).trans
      (MatrixLinearNs1360.mul hy h_eq_hyp_8022 (fun i j => ⟨o i j, rfl⟩) i j).2)
  have polynomial_rings_exists_lem_684 : MatrixLinearNs1360 μ y e (e.map (μ.val y)) := fun j k => ⟨((h2 a j).2 k).2.2.1, rfl⟩
  have v1 := ev (L := of (c.row [])) (coeff_le_lem_120 r []) (MatrixLinearNs1360.const hy (coeff_deg_sum_mem_lem α)) (Matrix.ext fun b k => (congrFun (mvpolyPolyDef_950 b) k).trans (Finset.sum_apply _ _ _))
  have v2 := ev (fun i j => (h2 i j).1.1) polynomial_rings_exists_lem_684 IsDerivExistsPred14
  obtain ⟨X, hX⟩ := matrix_eq_lem_28 rk
  have h_surj_hyp_38 : ∀ u a k, P.mvpoly_poly_ideal_eq_zero_lem_10 u a k ∈ μ.O y ∧ SchemesCurvesNs450 (P.mvpoly_poly_ideal_eq_zero_lem_10 u a k) := fun u a => by
    induction u with
    | nil => exact fun k => (h2 a k).1
    | cons i u ih =>
      refine fun k => ⟨add_mem ((congrArg (· ∈ _) ((h1 i).2.2 _)).mpr ((r.2 i).2 _ (ih k).1)) (sum_mem (t := univ) fun q _ => mul_mem (ih q).1 ((h2 i q).2 k).1), fun γ m π p =>
        (map_add π _ _).trans (congrArg₂ _ ?_ ((map_sum π _ univ).trans (sum_congr rfl fun q _ => (map_mul π _ _).trans
          (congrArg₂ _ ((ih q).2 γ m π p) (((h2 i q).2 k).2.1 γ m π p)))))⟩
      have complexAnalyticDef_138 := (matrix_linear_eq_lem_678 ((lv D 3).2 γ (((lv D 3).1 γ).1 m).1)).1
      have := sum_eq_lem_792 c (pull c complexAnalyticDef_138 p) i (P.mvpoly_poly_ideal_eq_zero_lem_10 u a k)
      simp only [fun j => (congrArg ((pull c complexAnalyticDef_138 p).δ i) ((h1 j).2.1 γ m π p)).symm.trans ((pull c complexAnalyticDef_138 p).dt i j), ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, if_true] at this
      rw [h_step_hyp_24560]
      exact (det_eq_lem_286 _ _).symm.trans ((congrArg _ ((ih k).2 γ m π p)).trans this)
  have coeff_exists_lem_24 : ∀ k, (P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* Z) k ∈ μ.O y ∧ SchemesCurvesNs450 ((P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* Z) k) := fun k =>
    ⟨sum_mem (t := univ) fun q _ => mul_mem (h_surj_hyp_38 u a q).1 ((h2 a q).2 k).2.2.2.1, fun γ m π p => (map_sum π _ univ).trans (sum_congr rfl fun q _ =>
      (map_mul π _ _).trans (congrArg₂ _ ((h_surj_hyp_38 u a q).2 γ m π p) (((h2 a q).2 k).2.2.2.2 γ m π p)))⟩
  have mvpoly_poly_mem_lem_158 : (P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* Z) ᵥ* (of fun i => P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i)) = P.mvpoly_poly_ideal_eq_zero_lem_10 u a := by rw [vecMul_vecMul, h3, vecMul_one]
  generalize P.mvpoly_poly_ideal_eq_zero_lem_10 u a ᵥ* Z = η at coeff_exists_lem_24 mvpoly_poly_mem_lem_158 ⊢
  let ρ := c.row u a - ∑ i, η i • c.row (w i) (b i)
  let W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := LinearMap.ker ((dotProductBilin μ.M μ.M ρ).restrictScalars ℂ ∘ₗ (Algebra.linearMap ℂ μ.M).compLeft _)
  have coreArithmeticDef_1512 : ∀ x, x ∈ W ↔ ρ ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0 := fun _ => Iff.rfl
  have IsNormNormLePred : ∀ x, MatrixLinearNs650 D x → x ∈ W := fun x k => by simp [coreArithmeticDef_1512, ρ, sum_dotProduct, (idealSubmoduleDef D K μ n c).1 x k]
  have := complex_analytic_eq_of_submodule_lem ch artinGaloisDef_260 hy W (core_arithmetic_eq_lem_13698 W IsNormNormLePred fun γ m x q => ?_) (sp W fun x₀ ⟨z₀, v, q⟩ => ?_) IsNormNormLePred
  · refine funext fun k => sub_eq_zero.1 ?_
    simpa [ρ, dotProduct, Pi.single_apply, apply_ite (algebraMap ℂ μ.M), vecMul] using (coreArithmeticDef_1512 _).1 (this.ge (Submodule.mem_top (x := Pi.single k 1)))
  · have polynomial_rings_eq_lem_4404 := (lv D 3).2 γ (((lv D 3).1 γ).1 m).1
    obtain ⟨π, p⟩ := μ.pull _ (mvpoly_poly_tot_deg_exists_lem_18 polynomial_rings_eq_lem_4404)
    rw [core_arithmetic_eq_lem_24296] at p
    have fx := matrix_linear_eq_of_det_lem_34 (matrix_linear_eq_lem_678 polynomial_rings_eq_lem_4404).1 p fun b => (h1 b).2.1 γ m π p
    have : (π ∘ ρ) ᵥ* (coeff_deg_sum_mem_lem (submoduleDef_162 γ)).map (algebraMap ℂ μ.M) = ρ := by
      rw [show π ∘ ρ = π ∘ c.row u a - ∑ i, η i • (π ∘ c.row (w i) (b i)) from funext fun k => by
        simp [ρ, fun i => (coeff_exists_lem_24 i).2 γ m π p], sub_vecMul, sum_vecMul]
      simp only [smul_vecMul, fx, ρ]
    rw [coreArithmeticDef_1512, ← this, ← dotProduct_mulVec] at q
    refine (map_eq_zero π).1 (Eq.trans ?_ q)
    simp [dotProduct, mulVec]
  obtain ⟨x', m, a1, a2⟩ := complex_analytic_exists_of_surj_lem (toLin' (e.map (μ.val y) - z₀ • 1)) (toLin' ((of fun b i => μ.val y (c.δ i (π (c.t b)))) - z₀ • 1))
    (toLin' (P.l.map (μ.val y))) (fun v => ⟨X *ᵥ v, by simp [hX]⟩) (fun v => by simp [mulVec_sub, mulVec_smul, v2])
    (w := -(R₀ *ᵥ x₀)) (by
      rw [map_neg, neg_eq_zero, toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_smul, ← q, mulVec_mulVec, mulVec_mulVec]
      exact sub_eq_zero.2 (congrArg (· *ᵥ x₀) v1.symm))
  have co := fun (A : CoreArithmeticNs1920 D.n ℂ) o h_step_hyp_42044 fl IsDerivExistsPred14 => matrix_linear_prop_of_matrix_lem (Γ := fun i => fromBlocks 0 0 0 (P.Γ i)) (A := fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e)
    (l := fun b => Sum.elim (c.row [] b) (P.l b)) r p f o (A₀ := fromBlocks A 0 0 (e.map (μ.val y))) h_step_hyp_42044 fl IsDerivExistsPred14 e0 e1 hz dt
    (u := Sum.elim x₀ x') (m := m + 1) v
  generalize coeff_deg_sum_mem_lem α = A at mvpolyPolyDef_950 q
  have c1 : ∀ i, (fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e).map (c.δ i) + fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e * fromBlocks 0 0 0 (P.Γ i) =
      (∑ j, c.δ i (π (c.t j)) • (fromBlocks 0 0 0 (P.Γ j)).map π) * fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e := fun i => by
    ext (j | j) (k | k)
    iterate 3 simp [mul_apply, Matrix.sum_apply]
    simpa [mul_apply, Matrix.sum_apply] using congrFun₂ (fl i) j k
  have c2 : ∀ b, (π ∘ Sum.elim (c.row [] b) (P.l b)) ᵥ* fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e =
      ∑ i, c.δ i (π (c.t b)) • Sum.elim (c.row [] i) (P.l i) := fun b => by
    ext (k | k)
    · simpa [vecMul, dotProduct] using congrFun (mvpolyPolyDef_950 b) k
    · simpa [vecMul, dotProduct, mul_apply] using congrFun₂ IsDerivExistsPred14 b k
  have matrix_linear_eq_lem_12938 : (fromBlocks A 0 0 (e.map (μ.val y)) - z₀ • 1) ^ (m + 1) *ᵥ Sum.elim x₀ x' = 0 := by
    rw [← toLin'_pow, toLin'_apply] at a2
    rw [show fromBlocks A 0 0 (e.map (μ.val y)) - z₀ • 1 = fromBlocks (A - z₀ • 1) 0 0 (e.map (μ.val y) - z₀ • 1) by
      ext (j | j) (k | k) <;> simp [one_apply], fromBlocks_diagonal_pow, fromBlocks_mulVec, pow_succ (A - _), ← mulVec_mulVec]
    simp [a2, sub_mulVec, smul_mulVec, q]
  obtain ⟨S, s1, s2⟩ := co A (fun i j => ⟨by cases j; exacts [coeff_le_lem_120 r _ _ _, (h2 _ _).1.1], fun k => by
      cases j <;> cases k; exacts [zero_mem _, zero_mem _, zero_mem _, ((h2 _ _).2 _).1]⟩)
    (fun j k => by cases j <;> cases k; exacts [PolynomialRingsNs1928.const hy _, PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy, PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy, polynomial_rings_exists_lem_684 _ _]) c1 c2 matrix_linear_eq_lem_12938 fun b => by
      rw [Sum.comp_elim, sumElim_dotProduct_sumElim]; exact add_eq_zero_iff_neg_eq.2 (congrFun a1 b).symm
  have polynomialRingsDef_988 : ∀ i (s : IsPolynomialRingsEqPred490 D.n μ.M) (t : IsPolynomialRingsEqPred490 N μ.M), absDef c (fun i => fromBlocks 0 0 0 (P.Γ i)) i (Sum.elim s t) =
      Sum.elim (c.δ i ∘ s) (c.δ i ∘ t + t ᵥ* P.Γ i) := fun i s t => by ext (k | k) <;> simp [card_le_lem_1030, vecMul_fromBlocks]
  have h_sum_hyp_170 : ∀ u a, Sum.elim (c.row u a) (P.mvpoly_poly_ideal_eq_zero_lem_10 u a) ∈ S := fun u a => by
    induction u with
    | nil => exact s1 a
    | cons i u ih => have := (s2 _ ih).1 i; rw [polynomialRingsDef_988] at this; nth_rewrite 2 [← h_step_hyp_24560] at this; exact this
  refine convex_measure_prop_lem_8 hy (S := {g | ∃ s, Sum.elim s (0 : IsPolynomialRingsEqPred490 N μ.M) ∈ S ∧ g = s ⬝ᵥ (algebraMap ℂ μ.M ∘ x₀)}) ?_ ⟨ρ, ?_, rfl⟩
  · rintro _ ⟨s, m, rfl⟩
    refine ⟨by simpa [Sum.comp_elim, sumElim_dotProduct_sumElim] using (s2 _ m).2, fun z => ⟨μ.ξ z ∘ s, ?_, by simp [dotProduct, mul_comm]⟩⟩
    convert S.sum_mem (t := univ) fun i _ => S.smul_mem ⟨_, matrix_linear_mem_lem_930 hy (r.2 i).1 z⟩ ((s2 _ m).1 i)
    ext (k | k) <;> simp [polynomialRingsDef_988, Subalgebra.smul_def, ← c.ch]
  · convert S.sub_mem (h_sum_hyp_170 u a) (S.sum_mem (t := univ) fun i _ => S.smul_mem ⟨_, (coeff_exists_lem_24 i).1⟩ (h_sum_hyp_170 (w i) (b i)))
    ext (k | k)
    · simp [ρ, Subalgebra.smul_def]
    · simpa [Subalgebra.smul_def, vecMul, dotProduct, eq_sub_iff_add_eq] using congrFun mvpoly_poly_mem_lem_158 k

end PureShimuraBounds.C.U
