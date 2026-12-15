import Proofs.MatrixLinear.ArtinGaloisNs678MatrixLinearEq
import Proofs.LinearRecurrence.BAbsLe986
import Proofs.WittSubspace.APolynomialRingsEq
import Proofs.LinearRecurrence.E7ArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 matrix_le_lem_102 norm_le_lem_690)
variable {n l p : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : CoreArithmeticNs1920 n ℂ} {g g' W : CoreArithmeticNs1920 n ℚ_[l]} {U : MatrixLinearNs1520 n}
  {a b : IsPolynomialRingsEqPred490 n ℚ_[l]} {𝔰 h_step_hyp_22976 h_step_hyp_39968 : CoreArithmeticNs2466 n ℂ}

theorem matrix_linear_eq_lem_6312 (x : IsPolynomialRingsEqPred490 n ℚ) : κ ∘ matrix_linear_eq_lem_11738 x = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem matrix_linear_eq_lem_46 (A : CoreArithmeticNs1920 n ℚ_[l]) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (sum_eq_lem_322 κ A x).symm
theorem matrix_linear_eq_lem_2336 (c : ℚ_[l]) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem matrix_exists_lem_48 (x y : IsPolynomialRingsEqPred490 n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem matrix_linear_mem_lem_1728 (x y : IsPolynomialRingsEqPred490 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (matrix_linear_eq_lem_46 _ _).trans (congrArg (· *ᵥ _) (matrix_sum_eq_lem_132 κ x))
theorem linear_recurrence_eq_lem_476 : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem matrix_linear_eq_lem_4550 (A : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : (core_arithmetic_eq_lem_218 A : CoreArithmeticNs1920 n ℚ_[l]) *ᵥ matrix_linear_eq_lem_11738 x = matrix_linear_eq_lem_11738 (A *ᵥ x) := sum_eq_lem_322 (Rat.castHom ℚ_[l]) A x
theorem matrix_linear_eq_lem_8448 (x : IsPolynomialRingsEqPred490 n ℚ) : ad L ℚ_[l] (matrix_linear_eq_lem_11738 x) = core_arithmetic_eq_lem_218 (ad L ℚ x) := (matrix_sum_eq_lem_132 (Rat.castHom ℚ_[l]) x).symm
theorem submodule_mem_lem_226 {T : Set (IsPolynomialRingsEqPred490 n ℚ_[l])} (S : CoreArithmeticNs2466 n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((linear_recurrence_eq_lem_476 (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => matrix_exists_lem_48 (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => matrix_linear_eq_lem_2336 (κ := κ) c x ▸ S.smul_mem _ u) m
theorem submodule_iff_lem_24 (m : a ∈ sumDef_80 l U) : κ ∘ a ∈ core_arithmetic_le_lem U := submodule_mem_lem_226 _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (matrix_linear_eq_lem_6312 x).symm⟩) m
theorem matrix_linear_mem_lem_1264 : a ∈ sumDef_80 l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.linear_recurrence_mem_of_submodule_lem_2
theorem submodule_le_lem_78 {x : IsPolynomialRingsEqPred490 n ℚ} (m : x ∈ U) : matrix_linear_eq_lem_11738 x ∈ sumDef_80 l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem core_arithmetic_le_lem_6452 {S : CoreArithmeticNs2466 n ℚ_[l]} (h : ∀ x ∈ U, matrix_linear_eq_lem_11738 x ∈ S) : sumDef_80 l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem matrix_linear_mem_lem_340 {A : CoreArithmeticNs1920 n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : core_arithmetic_eq_lem_218 A ∈ artin_galois_exists_of_submodule_lem (sumDef_80 l U) :=
  core_arithmetic_le_lem_6452 (S := (sumDef_80 l U).comap (core_arithmetic_eq_lem_218 A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, matrix_linear_eq_lem_4550]; exact submodule_le_lem_78 (h x m)
theorem finrank_eq_lem_20 : finrank ℚ_[l] (sumDef_80 l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (core_arithmetic_le_lem_6452 fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ sumDef_80 l U from submodule_le_lem_78 (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem sum_eq_lem_1310 (A : CoreArithmeticNs1920 n ℤ) : ‖(core_arithmetic_eq_lem_218 (matrixMatrixDef_106 A) : CoreArithmeticNs1920 n ℚ_[l])‖ ≤ 1 := (norm_le_lem_1184 zero_le_one).2 fun i j => by
  simpa [core_arithmetic_eq_lem_218, matrixMatrixDef_106] using Padic.norm_int_le_one (A i j)
theorem norm_le_lem_1120 {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem norm_le_lem_902 {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using norm_le_lem_1120 (l := l) h
theorem norm_le_lem_736 (h : matrixDef_514 L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(norm_iff_lem_82 zero_le_one).1 h.2.1, (norm_iff_lem_82 zero_le_one).1 h.2.2⟩
theorem coprime_exists_lem_14 (h : matrixDef_514 L g) : matrixDef_514 L g⁻¹ := det_norm_iff_lem.2 ⟨MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.1.2 (tensor_liouville_eq_lem_620 h.1.1).1, (norm_le_lem_736 h).2, g, (tensor_liouville_eq_lem_620 h.1.1).2, (norm_le_lem_736 h).1⟩
theorem matrix_mem_lem_130 (h : matrixDef_514 L g) (h' : matrixDef_514 L g') : matrixDef_514 L (g * g') := det_norm_iff_lem.2 ⟨MatrixLinearNs2814.mul h.1.2 h'.1.2, (matrixLinearDef_216 (norm_le_lem_736 h).1 _).trans (norm_le_lem_736 h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (tensor_liouville_eq_lem_620 h'.1.1).1, one_mul, (tensor_liouville_eq_lem_620 h.1.1).1], (matrixLinearDef_216 (norm_le_lem_736 h').2 _).trans (norm_le_lem_736 h).2⟩
variable (κ e) in
def matrixLinearDef_426 : Subalgebra ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (CoreArithmeticNs1920 n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def ArtinGaloisNs636 (g : CoreArithmeticNs1920 n ℚ_[l]) : Prop := matrixDef_514 L g ∧ g ∈ matrixLinearDef_426 κ e
theorem ArtinGaloisNs636.absSumDef_22 (h : ArtinGaloisNs636 L κ e g) : IsArtinGaloisEqPred2136 L e (g.map κ) := matrix_linear_eq_lem_5456 (h.1.1.1.map κ.mapMatrix) h.2 (matrix_eq_lem_1494 κ h.1.1.2)
theorem ArtinGaloisNs636.mul (h : ArtinGaloisNs636 L κ e g) (h' : ArtinGaloisNs636 L κ e g') : ArtinGaloisNs636 L κ e (g * g') := ⟨matrix_mem_lem_130 h.1 h'.1, mul_mem h.2 h'.2⟩
theorem sum_iff_lem_76 (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (tensor_liouville_eq_lem_620 h).1).trans (map_one _)))).symm
theorem ArtinGaloisNs636.core_arithmetic_eq_lem_90 (h : ArtinGaloisNs636 L κ e g) : ArtinGaloisNs636 L κ e g⁻¹ := ⟨coprime_exists_lem_14 h.1, show Commute (g⁻¹.map κ) e from sum_iff_lem_76 (κ := κ) h.1.1.1 ▸ (matrix_linear_eq_lem_4908 h.absSumDef_22).2.1⟩
theorem ArtinGaloisNs636.sum_eq_lem_2258 (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (h : ArtinGaloisNs636 L κ e g) (h' : ArtinGaloisNs636 L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ MatrixLinearNs974 L e :=
  Submonoid.subset_closure ⟨(h.mul h'.core_arithmetic_eq_lem_90).absSumDef_22, (mvpoly_poly_eq_lem_1152 n).1 l κ _ ((norm_iff_lem_82 (by positivity)).2 (by
    rw [← (tensor_liouville_eq_lem_620 h'.1.1.1).1, ← sub_mul]; exact (norm_sum_eq_lem_28 (norm_le_lem_736 h'.1).2 _).trans d))⟩
theorem matrix_linear_eq_lem_8922 {V : CoreArithmeticNs2466 n ℚ_[l]} (h : IsPolynomialRingsExistsPred208 L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ matrixLinearDef_426 κ e) : ArtinGaloisNs636 L κ e g :=
  let ⟨v, p, q, r⟩ := A.norm_exists_lem_28 h
  ⟨det_norm_iff_lem.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ matrixLinearDef_426 κ e from NonUnitalAlgebra.adjoin_le
    (S := (matrixLinearDef_426 κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem norm_abs_le_lem_8 (pp : p.Prime) (core_arithmetic_ne_zero_lem_70 : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : ConvexMeasureSitesNs p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 core_arithmetic_ne_zero_lem_70.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem matrix_linear_mem_lem_1012 {w : ℕ → matrixLinearDef_768 n} (h : PolynomialRingsNs402 p w W) (pp : p.Prime) (core_arithmetic_ne_zero_lem_70 : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]))
    (k : ∀ M, ConvexMeasureSitesNs p M → core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (matrixLinearDef_60 (l := l) 1 e).exists
    have lv := norm_abs_le_lem_8 pp core_arithmetic_ne_zero_lem_70 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((norm_iff_lem_82 (norm_nonneg _)).1 (h _ lv)).trans (norm_le_lem_902 (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem matrix_linear_prop_lem_1398 {v : CoreArithmeticNs226 l} {τ : LinearRecurrenceNs94} (d : v.ArtinGaloisNs78 τ) (c : CombinatoricsGraphAlgNs L e 𝔰) (c₂ : CombinatoricsGraphAlgNs L e h_step_hyp_39968) (k : IsArtinGaloisEqPred2136 L e g₀) (m : IsArtinGaloisMemPred66 L e 𝔰 h_step_hyp_22976 τ ω g₀)
    (h : ArtinGaloisNs636 L v.κ e g) (le : h_step_hyp_39968 ≤ h_step_hyp_22976.map (g.map v.κ).mulVecLin) : IsArtinGaloisMemPred66 L e 𝔰 h_step_hyp_39968 τ ω (g.map v.κ * g₀) :=
  ⟨matrix_linear_eq_lem_9920 c c₂ (matrix_linear_eq_lem_4358 h.absSumDef_22 k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem submodule_eq_zero_lem_28 {S : CoreArithmeticNs2466 n ℂ} (h : ∀ x ∈ U, e *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ S) : measurableDef_2 e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem matrix_linear_eq_zero_lem_472 (h : MatrixLinearNs1324 L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.matrix_linear_prop_lem_1664 b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d E : ℕ} {z t : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_exists_lem_362 (h : MatrixLinearNs862 D 𝔱 N z f d) : tensorKronecker D.L (matrix_linear_eq_lem_11738 (submoduleDef_248 z)) = sumDef_80 l 𝔱 := le_antisymm (fun b m => matrix_linear_mem_lem_1264.2 fun φ => (h.ker _).1.2
  ((E7.matrix_linear_eq_zero_lem_1356 φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (matrix_linear_eq_lem_8448 _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (core_arithmetic_le_lem_6452 fun x m => A.abs_sum_iff_lem_2.2 (by rw [matrix_linear_eq_lem_8448, matrix_linear_eq_lem_4550, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : ArtinGaloisNs2550 p} {w : ℕ → matrixLinearDef_768 D.n} {δ₀ : CoreArithmeticNs1920 D.n ℚ} {e : CoreArithmeticNs1920 D.n ℂ}
theorem tor (ta : combinatoricsGraphDef_604) (D : PolynomialRingsNs280) : ∃ c, ∀ {C : D.LinearRecurrenceNs6} {y V t p} {v : ArtinGaloisNs2550 p} {E x w 𝔱 δ₀}, IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ coreArithmeticDef_62 D V ⊔ D.cen V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ MatrixLinearNs862 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => matrix_linear_iff_lem_1120.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem core_arithmetic_eq_lem_236 (abs_exists_lem_148 : IsPrimeExistsPred94) (st : IsAbsMemPred40) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (R : ArtinGaloisNs2828 C k y) {σ : IsPolynomialRingsEqPred380 k} (G : CoreArithmeticNs4008 D y V t N) (artin_galois_iff_lem_86 : IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D V)) (F : CoreArithmeticNs638 D V e)
    (s : v.σ = σ) (h : IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, PolynomialRingsNs402 p w W ∧ ArtinGaloisNs636 D.L κ e W ∧
      W ∈ artin_galois_exists_of_submodule_lem (sumDef_80 l (coreArithmeticDef_62 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ matrix_linear_eq_lem_11738 a = W *ᵥ matrix_linear_eq_lem_11738 a) ∧ ∀ M, ConvexMeasureSitesNs p M → ArtinGaloisNs636 D.L κ e (core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, -, -, complexAnalyticDef_128⟩ := abs_exists_lem_148 D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ core_arithmetic_ne_zero_lem_70 (s ▸ m) k l ne
  have hm := fun M q => ((card_abs_eq_lem_4 D 3).2 _ (((card_abs_eq_lem_4 D 3).1 _).1 (k.core_arithmetic_ne_zero_lem_468 M q).1).1).2.2.1
  have h1 : ∀ M, ConvexMeasureSitesNs p M → ∀ a ∈ coreArithmeticDef_62 D V, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ coreArithmeticDef_62 D V := fun M q => by
    rw [← ((mvpolyPolySuppDef_90 D).choose_spec y V t N G artin_galois_iff_lem_86).2.2.1]
    refine (Submodule.span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (matrixMatrixDef_106 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (hm M q) a b⟩
  have h2 : ∀ M, ConvexMeasureSitesNs p M → ArtinGaloisNs636 D.L κ e (core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1)) := fun M q => ⟨det_norm_iff_lem.2 ⟨matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) (hm M q), sum_eq_lem_1310 _, _,
    (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) _ _).symm.trans ((congrArg _ (matrix_linear_eq_lem_8980 (w M)).1).trans (map_one _)), sum_eq_lem_1310 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.matrix_le_of_prime_lem]; exact ((st D V y G.IsSumPrimeExistsPred2.1.1).2.2 e F).2.2.2.2.2 _ (k.core_arithmetic_ne_zero_lem_468 M q).1 (h1 M q)⟩
  exact ⟨W, abelianHeightsDef_260, ⟨complexAnalyticDef_38, matrix_linear_mem_lem_1012 abelianHeightsDef_260 v.hp.1 core_arithmetic_ne_zero_lem_70 ne _ fun M q => (h2 M q).2⟩, matrix_linear_mem_lem_1012 abelianHeightsDef_260 v.hp.1 core_arithmetic_ne_zero_lem_70 ne _ fun M q => matrix_linear_mem_lem_340 (h1 M q), complexAnalyticDef_128,
    fun M q => ⟨h2 M q, fun d => ((norm_iff_lem_82 (norm_nonneg _)).1 (abelianHeightsDef_260 M q)).trans (norm_le_lem_902 d)⟩⟩
theorem fin (diff_matrix_det_eq_lem : IsArtinGaloisExistsPred580) {𝔰 h_step_hyp_14738 : CoreArithmeticNs2466 D.n ℂ} {K : AlgClosureLoc10} {a a' : CoreArithmeticNs1920 D.n ℂ} {s : Finset (CoreArithmeticNs1920 D.n ℂ)} (matrix_linear_le_lem_2338 : CoreArithmeticNs3798 D.L e) (c : CombinatoricsGraphAlgNs D.L e 𝔰)
    (polynomial_rings_iff_lem_290 : ∀ ω ∈ CombinatoricsGraphNs300 D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, IsArtinGaloisEqPred2136 D.L e a ∧ IsArtinGaloisEqPred2136 D.L e a' ∧ ∃ τ ∈ IsPolynomialRingsEqPred380 K, ∃ g ∈ MatrixLinearNs974 D.L e,
      IsArtinGaloisMemPred66 D.L e 𝔰 h_step_hyp_14738 τ ω (a' * g * a)) : SchemesCurvesStruct258 D.L e h_step_hyp_14738 K :=
  let ⟨_, m, _⟩ := polynomial_rings_iff_lem_290 1 (one_mem (matrixLinearDef_228 D.L e 𝔰))
  (diff_matrix_det_eq_lem _).elim fun _ j => j _ e 𝔰 (det_ne_zero_lem_14 D.mem) matrix_linear_le_lem_2338 c h_step_hyp_14738 K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := polynomial_rings_iff_lem_290 ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
