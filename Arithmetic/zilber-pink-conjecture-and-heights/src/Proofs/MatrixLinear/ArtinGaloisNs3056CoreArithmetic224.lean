import Proofs.MatrixLinear.UMatrixLinearExistsPart2
import Proofs.MatrixLinear.LTMatrixLinearEq
import Proofs.ArtinGalois.AArtinGaloisIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
open Matrix LieAlgebra LieModule LieSubalgebra PureShimura.LT PureShimura.LT.A PureShimura.Lie PureShimura.L Complex
open Module (finrank finBasis)
open Top (CoreArithmeticNs2402)
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ} {U : MatrixLinearNs1520 n} {V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)}
  {s : Set (IsPolynomialRingsEqPred490 n ℂ)} {t x y : IsPolynomialRingsEqPred490 n ℂ} {v : Fin r → ℤ} {σ : LinearRecurrenceNs94}

def coreArithmeticDef_224 (V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) : MatrixLinearNs1520 n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def MatrixLinearNs1204 (V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem submodule_le_lem_38 : core_arithmetic_le_lem U ≤ V ↔ ∀ u ∈ U, LT.A.coeff_deg_sum_mem_lem u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem matrix_linear_iff_lem_1016 {u} : LT.A.coeff_deg_sum_mem_lem u ∈ core_arithmetic_le_lem U ↔ u ∈ U := (artin_galois_iff_lem_40 (y := matrix_linear_prop_of_prime_lem_26 u)).trans matrix_linear_iff_lem_854
theorem linear_recurrence_eq_zero_lem_28 {U' : MatrixLinearNs1520 n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.coeff_deg_sum_mem_lem u) (LT.A.coeff_deg_sum_mem_lem w) ∈ V) (a : x ∈ core_arithmetic_le_lem U) (b : y ∈ core_arithmetic_le_lem U') : B L x y ∈ V :=
  submodule_iff_lem_90.1 (submodule_le_lem_38.2 (fun u c => submodule_iff_lem_90.2 fun _ d => submodule_le_lem_38 (V := V.comap (B L (LT.A.coeff_deg_sum_mem_lem u))).2 (h u c) d) a) y b
theorem abs_eq_zero_lem_320 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : MatrixLinearNs1204 V) : core_arithmetic_le_lem (coreArithmeticDef_224 V) = V := by
  classical
  refine le_antisymm (submodule_le_lem_38.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ core_arithmetic_le_lem (coreArithmeticDef_224 V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ core_arithmetic_le_lem (coreArithmeticDef_224 V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ core_arithmetic_le_lem (coreArithmeticDef_224 V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have core_arithmetic_eq_lem_20322 : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have wittMvpolyPolyDef_84 : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
      have u4 : ∀ σ : LinearRecurrenceNs94, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [core_arithmetic_eq_lem_20322 i t]
      choose q hq using fun i => artin_galois_eq_lem_2448 a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [wittMvpolyPolyDef_84])))) i
      obtain rfl : LT.A.coeff_deg_sum_mem_lem q = u := funext hq
      exact c _ (fun d => by simp [d] at wittMvpolyPolyDef_84) u1 core_arithmetic_eq_lem_20322 (matrix_linear_iff_lem_1016.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 polynomial_rings_lt_lem_158
    simpa using add_mem (e k (by_contra fun t => a (complexAnalyticDef_38 k t)) _ (sub_mem m (V.smul_mem (v k / w k) abelianHeightsDef_260))
      (fun i t => by simp [z i t, complexAnalyticDef_38 i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) complexAnalyticDef_128)
theorem finrank_eq_lem_196 : finrank ℂ (core_arithmetic_le_lem U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : core_arithmetic_le_lem U = Submodule.span ℂ (Set.range fun k => LT.A.coeff_deg_sum_mem_lem (b k)) := le_antisymm (submodule_le_lem_38.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.coeff_deg_sum_mem_lem, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => matrix_linear_iff_lem_1016.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def IsNormAbsLtPred (s : Set (IsPolynomialRingsEqPred490 n ℂ)) : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem matrix_linear_subset_lem_54 (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : IsNormAbsLtPred s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem submodule_mem_lem_326 (σ : LinearRecurrenceNs94) (h : x ∈ s) : S σ x ∈ IsNormAbsLtPred s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem submodule_mem_lem_348 : MatrixLinearNs1204 (IsNormAbsLtPred s) := fun σ _ m => matrix_linear_subset_lem_54 (V := (IsNormAbsLtPred s).comap (S σ)) (fun ρ _ a => submodule_mem_lem_326 (ρ.trans σ) a) m
theorem submodule_mem_lem_426 (σ : LinearRecurrenceNs94) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ IsNormAbsLtPred s :=
  submodule_mem_lem_348 σ x (Submodule.span_le.2 (fun _ m => submodule_mem_lem_326 (.refl ℂ) m) h)
theorem matrix_linear_mem_of_submodule_lem_90 {M : Type} [AddCommGroup M] [Module ℂ M] (f : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → IsPolynomialRingsEqPred490 n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ IsNormAbsLtPred (Set.range g)) : f y ∈ N :=
  matrix_linear_subset_lem_54 (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem matrix_linear_mem_of_submodule_lem_60 {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : IsPolynomialRingsEqPred490 n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → IsPolynomialRingsEqPred490 n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem matrix_linear_iff_lem_604 (f : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (h : ∀ u ∈ U, f (LT.A.coeff_deg_sum_mem_lem u) ∈ V) (m : y ∈ core_arithmetic_le_lem U) : f y ∈ V := submodule_le_lem_38 (V := V.comap f).2 h m
theorem matrix_linear_iff_lem_830 {u} : u ∈ coreArithmeticDef_224 V ↔ LT.A.coeff_deg_sum_mem_lem u ∈ V := Iff.rfl
theorem mvpoly_poly_coeff_le_lem_62 (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem matrix_iff_lem_34 : LT.A.coeff_deg_sum_mem_lem (0 : IsPolynomialRingsEqPred490 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem matrix_linear_mem_of_submodule_lem_182 {U' : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ coreArithmeticDef_224 U', ∀ w ∈ coreArithmeticDef_224 V, PureShimura.ad L ℚ u *ᵥ w ∈ coreArithmeticDef_224 V :=
  fun u a w b => (congrArg (· ∈ V) (matrix_eq_lem_2240 u w)).mpr (h _ a _ b)
theorem matrix_linear_exists_lem_1152 (σ : LinearRecurrenceNs94) (t x : IsPolynomialRingsEqPred490 n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [matrix_eq_lem_1498, artin_galois_eq_lem_2548]
theorem witt_subspace_eq_lem_30 {𝓜 : Set (Fin r → ℤ)} (c : CombinatoricsGraphAlgNs A) (IsMatrixSumEqPred2 : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : ComplexAnalyticNs2 A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ IsMatrixSumEqPred2 i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have linear_recurrence_eq_lem_486 := k _ a
    have linear_recurrence_eq_lem_500 := k _ (h _ a j)
    have linear_recurrence_eq_lem_320 := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
    omega

variable (P : MatrixLinearNs946 L J E A U)
abbrev W := CoreArithmeticNs2152 L P.e P.f
abbrev polynomial_rings_prop_lem_12 (i : Fin r) := B L (P.e i) (P.f i)
def MatrixLinearNs2518 (v : Fin r → ℤ) (x : IsPolynomialRingsEqPred490 n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (polynomial_rings_prop_lem_12 P i) x = ((v ᵥ* A) i : ℂ) • x
theorem matrix_linear_exists_lem_1226 (i : Fin r) : MatrixLinearNs2518 P (Pi.single i 1) (P.e i) := ⟨submodule_mem_lem_332 i, fun j => by rw [single_one_vecMul]; exact (det_eq_lem_342 P).he i j⟩
include P in
theorem matrix_linear_exists_lem_1254 (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem MatrixLinearNs2518.tor (h : MatrixLinearNs2518 P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • polynomial_rings_prop_lem_12 P j) x = 0 := submodule_iff_lem_90.1 (matrix_linear_exists_lem_546 matrix_linear_iff_lem_1272 fun i => by
    obtain ⟨b, f⟩ := f i
    have := IsDerivExistsPred14 (L := L) t (polynomial_rings_prop_lem_12 P i) (P.e i)
    simp only [IsDerivExistsPred14 t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (det_eq_lem_342 P).artinGaloisDef_18, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((det_eq_lem_342 P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (det_eq_lem_342 P).he, (det_eq_lem_342 P).coreArithmeticDef_20, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem MatrixLinearNs2518.matrix_linear_eq_lem_5466 (h : MatrixLinearNs2518 P v x) (cm : CombinatoricsGraphNs366 E) (σ : LinearRecurrenceNs94) : B L (mvpoly_poly_eq_lem_10 J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [matrix_linear_exists_lem_1152, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← artin_galois_eq_lem_2466 σ (P.e i), ← matrix_eq_lem_1498, LT.A.matrix_linear_eq_lem_5466, artin_galois_eq_lem_8172])
    fun i => ⟨_, by rw [← artin_galois_eq_lem_2466 σ (P.f i), ← matrix_eq_lem_1498, artin_galois_eq_lem_6832 P cm, artin_galois_eq_lem_8172]⟩, artin_galois_eq_lem_8172]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem MatrixLinearNs2518.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs2518 P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (polynomial_rings_prop_lem_12 P i) = -polynomial_rings_prop_lem_12 P i) : MatrixLinearNs2518 P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [matrix_eq_lem_1498, e, artin_galois_eq_lem_8172, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem MatrixLinearNs2518.val_lt_lem_128 (h : MatrixLinearNs2518 P v x) : MatrixLinearNs2518 P (-v) (S val_lt_lem_128 x) := h.mvpoly_poly_eq_lem_14 ((det_eq_lem_342 P).submodule_mem_lem_180 h.1) (det_eq_lem_342 P).mvpolyPolyDef_12
theorem matrix_linear_eq_lem_6740 (cm : CombinatoricsGraphNs366 E) (p : LT.A.CoreArithmeticNs226 E σ (.refl ℂ)) : (∀ v x, MatrixLinearNs2518 P v x → MatrixLinearNs2518 P v (S σ x)) ∨ ∀ v x, MatrixLinearNs2518 P v x → MatrixLinearNs2518 P (-v) (S σ x) :=
  have i := fun i => ((det_eq_lem_342 P).polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (L := L) ((det_eq_lem_342 P).supp_coeff_eq_lem_2 i)
  (LT.A.CoreArithmeticNs226.IsCoreArithmeticEqPred2 cm p.symm).imp (fun k v x h => ⟨(det_eq_lem_342 P).artin_galois_mem_lem_938 cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [matrix_eq_lem_1498, (i j).congr k, artin_galois_eq_lem_8172, map_intCast] at this⟩) fun k v x h =>
      h.mvpoly_poly_eq_lem_14 ((det_eq_lem_342 P).artin_galois_mem_lem_938 cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((det_eq_lem_342 P).mvpolyPolyDef_12 j)
variable (P) in
structure MatrixLinearNs932 (p : CoreArithmeticNs1920 n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  polynomialRingsDef_124 : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → MatrixLinearNs2518 P v x → x ≠ 0 → MatrixLinearNs2518 P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (polynomial_rings_prop_lem_12 P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ ComplexAnalyticNs2 A v ∧ MatrixLinearNs2518 P v x})
variable (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
include matrix_eq_zero_lem_168
theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, MatrixLinearNs932 P p := by
  letI := primeDef_224 L ℂ
  letI := la L ℂ
  have := matrix_linear_eq_lem_12496 L ℂ matrix_eq_zero_lem_168
  let K : LieIdeal ℂ (IsPolynomialRingsEqPred490 n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.ideal_submodule_eq_lem_14 K
  have t := det_eq_lem_342 P
  obtain ⟨H, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := Top.U.matrix_linear_exists_of_matrix_det_lem (𝔤 := K) (Top.U.det_ne_zero_lem_140 P.matrix_linear_le_lem_378.1) P.matrix_linear_le_lem_378.1.two (e := fun i => ⟨P.e i, submodule_mem_lem_332 i⟩)
    (f := fun i => ⟨P.f i, submodule_le_lem_174 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.coreArithmeticDef_20 i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.coreArithmeticDef_570 i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := core_arithmetic_prop_lem_1694 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, submodule_mem_lem_332 i⟩) ∪
        Set.range fun i => ⟨P.f i, submodule_le_lem_174 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := Top.U.matrix_linear_eq_of_ideal_lem_10 K
  obtain ⟨ι, _, β, w, hw⟩ := MatrixLinearStruct62 b
  have discrDef_16 : ∀ i, (b.h i).1 = polynomial_rings_prop_lem_12 P i := fun i => by rw [← (b.sl2 i).lie_e_f, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (polynomial_rings_prop_lem_12 P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (polynomial_rings_prop_lem_12 P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (discrDef_16 i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : MatrixLinearNs2518 P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [polynomial_rings_eq_lem_4406] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.coreArithmeticDef_20 i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    coeff_mem_of_mvpoly_poly_lem β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact core_arithmetic_ne_zero_lem_70 x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : MatrixLinearNs2518 P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (coeff_mem_of_mvpoly_poly_lem β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, mvpoly_poly_eq_lem_1986 ▸ hw.IsMvpolyPolyCoeffNeZeroPred j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.norm_le_of_matrix_abs_lem_2 (b.h' i) j)
    simp only [b.baseSupp_apply_h', mvpoly_poly_eq_lem_1986] at this
    rw [← discrDef_16]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : CoreArithmeticNs1920 n ℂ} (R : MatrixLinearNs932 P p)
include R
theorem MatrixLinearNs932.matrix_linear_eq_zero_of_det_lem (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (ext_iff_mulVec.2 fun y => by
  rw [← artin_galois_eq_lem_5694, det_sum_eq_of_matrix_lem, ← R.polynomialRingsDef_124, det_sum_eq_of_matrix_lem, mulVec_neg, R.polynomialRingsDef_124, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.Full)
include F
theorem MatrixLinearNs932.IsTensorLiouvilleLtPred (q : ¬ LT.A.CoreArithmeticNs226 E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.matrix_linear_eq_zero_of_det_lem matrix_eq_zero_lem_168 fun _ b => (det_eq_lem_342 P).polynomialRingsDef_124 F q a b
theorem MatrixLinearNs932.dim (cm : CombinatoricsGraphNs366 E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → IsPolynomialRingsEqPred490 n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.CoreArithmeticNs226 E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (IsNormAbsLtPred (Set.range g)) = d * k := by
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, h_step_hyp_20378, T, t1, t2⟩ := norm_lt_of_prime_lem cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : IsNormAbsLtPred (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (matrix_linear_subset_lem_54 fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← artin_galois_eq_lem_2548 τ (S σ _), artin_galois_eq_lem_6302 τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (h_step_hyp_20378 _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => submodule_mem_lem_326 _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, artin_galois_eq_lem_8172, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [artin_galois_eq_lem_6302, R.IsTensorLiouvilleLtPred matrix_eq_zero_lem_168 F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ h_le_hyp_7984 h_step_hyp_47404))))) (m j), smul_zero]] at this
  simp only [artin_galois_eq_lem_2466, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
