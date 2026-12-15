import Proofs.CoreArithmetic.CoreArithmeticNs2228MatrixMatrix4
import Proofs.CoreArithmetic.CoreArithmeticNs2796SchemesCurvesEq
import Proofs.ArtinGalois.CoreArithmeticNs2796ArtinGaloisExists
import Proofs.ArtinGalois.ArtinGaloisNs2628ArtinGaloisIff
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearNs2716

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs2228
open Matrix PolynomialRingsNs410 CoreArithmeticNs1168.K CoreArithmeticNs3620 ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Module
open MatrixLinearNs2372 (artinGaloisDef_1040)
variable {K M : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ CoreArithmeticNs2664 A e} {t : (α → ℚ) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}

variable (P j v t) in
structure IsFinrankEqPred22 : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, ArtinGaloisNs1088.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ CoreArithmeticNs2664 A e), SchemesCurvesStruct78 (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem coeff_prod_eq_of_sum_lem (b : CoreArithmeticNs1276 A X π) (y : IsFinrankEqPred22 P j v t) : ∃ (T : PolynomialRingsStruct384 (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a) := by
  obtain ⟨j', tr, hπ⟩ := b.matrix_linear_eq_lem_6810
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a)) = ArtinGaloisNs1088.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a) := fun a => by
    obtain ⟨d, d0, hd⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [convex_measure_exists_lem_240, linear_recurrence_eq_of_computable_lem, CoreArithmeticNs1168.K.artinGaloisDef_132, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => inj_prop_lem_106 A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, abs_lt_lem_346] at this
  obtain ⟨m, hm⟩ := this
  exact det_eq_lem_278 n _ (congrFun hm i)

theorem matrix_linear_prop_of_matrix_lem [NumberField K] [NumberField M] (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) {W : MatrixLinearNs2372.ArtinGaloisNs1088 h} {φ : Fin 8 → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}
    (z : CoreArithmeticNs1252 X π W φ l) {k : MatrixLinearNs2372.MatrixLinearNs1854.AlgClosureLoc10} (L : WittSubspaceNs1120 (TorsionPoints.SchemesCurvesNs450 k) α) (y : IsFinrankEqPred22 P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : TorsionPoints.SchemesCurvesNs450 k → CoreArithmeticNs92 K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (mvpoly_poly_le_of_submodule_lem : ∀ σ, SchemesCurvesNs922 ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      matrix_linear_exists_lem_470 N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : MatrixLinearNs2044 k L := by
  obtain ⟨T, N₀, hT⟩ := coeff_prod_eq_of_sum_lem z.abs_lt_lem_418 y
  obtain ⟨c, θ, finrankDef_12, lw⟩ := z.schemes_curves_eq_lem_2
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, CoreArithmeticNs646, deriv_norm_eq_zero_of_supp_lem⟩ := PureShimura.MatrixLinearNs1270.matrix_linear_ne_zero_of_matrix_lem_12 (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := deriv_norm_eq_zero_of_supp_lem.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 CoreArithmeticNs646.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (artinGaloisDef_1040 h) ℤ, ∀ i x, IsAbsPropPred2 ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : IsAbsPropPred2 ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB deriv_norm_eq_zero_of_supp_lem
  obtain ⟨S, hS⟩ : ∃ S : Matrix (artinGaloisDef_1040 g) α ℚ, ∀ i x, co ((S * IsAbsPropPred2 ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact matrixMatrixDef_4 fun x x' => by simpa only [← core_arithmetic_eq_lem_16822, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact matrix_linear_prop_of_mvpoly_poly_lem_16 z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, core_arithmetic_eq_lem_3100, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (mvpoly_poly_le_of_submodule_lem σ)
  obtain ⟨u, mk, hu⟩ := core_arithmetic_eq_lem_14220 finrankDef_12 (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (PolynomialRingsNs2200.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift core_arithmetic_eq_lem_5790 mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => core_arithmetic_eq_of_matrix_zmod_lem hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (core_arithmetic_mem_lem_772 dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : artinGaloisDef_1040 h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← core_arithmetic_eq_of_matrix_lem_162]
  rw [← hu N N.2.ne', ← core_arithmetic_eq_of_matrix_lem_162, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : SchemesCurvesNs36.dim A = g) : ∃ k : MatrixLinearNs2372.MatrixLinearNs1854.AlgClosureLoc10, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : CoreArithmeticNs92 K, (∀ x, e x ∈ k → γ.1 x = x) → CoreArithmeticNs1650.CoreArithmeticNs2796.SchemesCurvesNs450 A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logDef_28, -⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (by norm_num) one
  have h_dvd_hyp_98 : 8 ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A h_dvd_hyp_98
  obtain ⟨K₂, _, le₂, logDef_44, h_step_hyp_42250⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin (d ▸ (PolynomialRingsNs410.sumDef_10 _ A _ h_dvd_hyp_98).2.le)
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact logDef_44.trans (Nat.mul_le_mul_left _ logDef_28)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(h_step_hyp_42250 ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end TorsionPoints.P.CoreArithmeticNs2228
