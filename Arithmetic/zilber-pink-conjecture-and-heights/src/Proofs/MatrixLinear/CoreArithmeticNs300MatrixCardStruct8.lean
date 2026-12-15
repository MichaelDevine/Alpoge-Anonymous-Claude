import Proofs.MatrixLinear.CoreArithmeticNs300MatrixInjEq
import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.LinearRecurrence.CoreArithmeticNs300ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset
open PureShimuraBounds (AbelianHeightsNs252)
open PureShimuraBounds.B (CombinatoricsGraphNs332 MatrixLinearNs206 artin_galois_le_lem_3564)
open CoreArithmeticNs1418 (ContainsSpecialLinear E core_arithmetic_le_lem_5026)
open scoped Pointwise
def MatrixCardStruct8 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ContainsSpecialLinear R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, AbelianHeightsNs252 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, AbelianHeightsNs252 (E 1 R) (G i j)
def MatrixLinearNs1188 {α β : Type} (k Q : ℕ) (x : Matrix α β ℚ) : Prop := ∀ i j, AbelianHeightsNs252 (E k Q) (x i j)
variable {n k l Q : ℕ} {α β γ : Type} {ψ a : M n ℚ} {U : Submodule ℚ (M n ℚ)} {S : Set (M n ℚ)}
theorem MatrixLinearNs1188.mono {x : Matrix α β ℚ} (h : MatrixLinearNs1188 k Q x) (e : k ≤ l := by omega) : MatrixLinearNs1188 l Q x := fun i j => artin_galois_le_lem_3564 (h i j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 e Q)
theorem MatrixLinearNs1188.artinGaloisDef_8 {x : Matrix α β ℚ} (h : MatrixLinearNs1188 k Q x) : MatrixLinearNs206 0 (E k Q) x := fun i j => .coreArithmeticDef_56 (h i j) le_rfl
theorem LinearRecurrenceNs138.matrix_linear_eq_of_ideal_lem {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : LinearRecurrenceNs138 U b b') (h' : LinearRecurrenceNs138 U d d') {N : Type}
    [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) : ∑ i, β (b i) (b' i) = ∑ j, β (d j) (d' j) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h'.e _ (h.m i)).symm, sum_congr rfl fun j _ => congrArg (β (d j)) (h.e' _ (h'.m' j)).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _)]
  exact sum_comm
theorem LinearRecurrenceNs138.polynomial_rings_iff_lem_202 {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : LinearRecurrenceNs138 U b b') (h' : LinearRecurrenceNs138 U d d') (y : M n ℚ) :
    ∑ i, b i * y * b' i = ∑ j, d j * y * d' j := h.matrix_linear_eq_of_ideal_lem h' (LinearMap.mul ℚ _ ∘ₗ LinearMap.mulRight ℚ y)
theorem submodule_eq_lem_454 (S : Set (M n ℚ)) : Submodule.span ℚ (insert 1 S ^ (n * n)) = (Algebra.adjoin ℚ S).toSubmodule :=
  le_antisymm (Submodule.span_le.2 (coreArithmeticDef_330 (P := fun _ x => x ∈ Algebra.adjoin ℚ S) (one_mem _) (fun _ _ _ r p =>
    mul_mem p (r.elim (fun e => e ▸ one_mem _) fun e => Algebra.subset_adjoin e)) _)) (artin_galois_exists_of_submodule_lem S (by simp [Module.finrank_matrix]))
variable (g : ContainsSpecialLinear Q)
include g
theorem abs_sum_eq_lem_10 {x : Matrix α β ℚ} {j : ℕ} (h : MatrixLinearNs206 j (E k Q) x) (e : j ≤ 99 := by omega) : MatrixLinearNs1188 (k + 1) Q x := fun i j => (h i j).matrix_linear_eq_lem_192 g e
theorem schemes_curves_eq_lem_22 [Fintype β] (c : Fintype.card β ≤ Q) {x : Matrix α β ℚ} {y : Matrix β γ ℚ} (u : MatrixLinearNs1188 k Q x) (v : MatrixLinearNs1188 k Q y) :
    MatrixLinearNs1188 (k + 1) Q (x * y) := abs_sum_eq_lem_10 g (MatrixLinearNs206.mul (g.E k) (core_arithmetic_le_lem_5026 k c) u.artinGaloisDef_8 v.artinGaloisDef_8)
theorem abs_sum_ne_zero_lem {r : ℕ} (c : r ≤ Q) {f : Fin r → Matrix α β ℚ} (u : ∀ i, MatrixLinearNs1188 k Q (f i)) : MatrixLinearNs1188 (k + 1) Q (∑ i, f i) :=
  abs_sum_eq_lem_10 g (MatrixLinearNs206.core_arithmetic_prop_lem_8 (g.E k) (core_arithmetic_le_lem_5026 k ((Fintype.card_fin r).trans_le c)) fun i => (u i).artinGaloisDef_8)
theorem matrix_linear_le_lem_796 [DecidableEq α] : MatrixLinearNs1188 (k + 1) Q (1 : Matrix α α ℚ) := abs_sum_eq_lem_10 g (MatrixLinearNs206.mvpoly_poly_eq_lem (j := 0))
theorem matrix_eq_lem_292 (lin : MatrixCardStruct8) [Fintype α] [Fintype β] (c : Fintype.card α ≤ Q) (d : Fintype.card β ≤ Q) {A : Matrix α β ℚ} (h : MatrixLinearNs1188 k Q A) :
    ∃ G : Matrix β α ℚ, A * G * A = A ∧ MatrixLinearNs1188 (k + 1) Q G := lin _ _ _ A (g.E k) (core_arithmetic_le_lem_5026 k c) (core_arithmetic_le_lem_5026 k d) h
variable (h_eq_hyp_8096 : n * n ≤ Q)
include h_eq_hyp_8096
omit g in
theorem combinatoricsGraphDef_36 : Fintype.card (Fin n) ≤ Q := (Fintype.card_fin n).trans_le ((Nat.le_mul_self n).trans h_eq_hyp_8096)
theorem complexAnalyticDef_6 {x y : M n ℚ} (u : MatrixLinearNs1188 k Q x) (v : MatrixLinearNs1188 k Q y) : MatrixLinearNs1188 (k + 1) Q (x * y) := schemes_curves_eq_lem_22 g (combinatoricsGraphDef_36 h_eq_hyp_8096) u v
theorem matrix_linear_mem_lem_1702 {x : M n ℚ} (u : MatrixLinearNs1188 k Q x) : AbelianHeightsNs252 (E (k + 1) Q) x.trace :=
  (CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 (g.E k) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 k (combinatoricsGraphDef_36 h_eq_hyp_8096))) fun i => u.artinGaloisDef_8 i i).matrix_linear_eq_lem_192 g
theorem absDef_16 (h : ∀ s ∈ S, MatrixLinearNs1188 0 Q s) : ∀ x ∈ insert 1 S ^ (n * n), MatrixLinearNs1188 2 Q x := fun x p i j => artin_galois_le_lem_3564
  ((coreArithmeticDef_330 (P := fun j x => MatrixLinearNs206 (4 * j) Q x) MatrixLinearNs206.mvpoly_poly_eq_lem (fun _ _ _ r p => MatrixLinearNs206.mul g (combinatoricsGraphDef_36 h_eq_hyp_8096) p (r.elim (fun e => e ▸ MatrixLinearNs206.mvpoly_poly_eq_lem) fun e =>
    (h _ e).artinGaloisDef_8.mono (Nat.zero_le _))) _ x p i j).core_arithmetic_eq_zero_lem_8 g) ((CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) Q).trans (CoreArithmeticNs1418.abs_le_lem_10 g h_eq_hyp_8096))
variable (lin : MatrixCardStruct8)
include lin
theorem core_arithmetic_iff_lem_250 {T : Set (M n ℚ)} (e : Submodule.span ℚ T = U) (nd : CombinatoricsGraphNs1088 U) (h : ∀ x ∈ T, MatrixLinearNs1188 k Q x) :
    ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, LinearRecurrenceNs138 U b b' ∧ ∀ i, b i ∈ T ∧ MatrixLinearNs1188 (k + 5) Q (b' i) := by
  obtain ⟨r, l, v, m, rfl⟩ : ∃ r ≤ Q, ∃ v : Fin r → M n ℚ, (∀ i, v i ∈ T) ∧ Submodule.span ℚ (Set.range v) = U :=
    (Submodule.exists_fun_fin_finrank_span_eq ℚ T).elim fun v p => ⟨_, (Submodule.finrank_le _).trans
      (by simpa [Module.finrank_matrix] using h_eq_hyp_8096), v, p.1, p.2.1.trans e⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : M r ℚ, Γ = of fun i j => (v i * v j).trace := ⟨_, rfl⟩
  have c := (Fintype.card_fin r).trans_le l
  obtain ⟨G, g1, g2⟩ := matrix_eq_lem_292 g lin c c (A := Γ) (k := k + 2) (by subst hΓ; exact fun i j => matrix_linear_mem_lem_1702 g h_eq_hyp_8096 (complexAnalyticDef_6 g h_eq_hyp_8096 (h _ (m i)) (h _ (m j))))
  have s : ∀ c : Fin r → ℚ, ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range v) := fun c =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have t : ∀ (c : Fin r → ℚ) j, (v j * ∑ i, c i • v i).trace = (Γ *ᵥ c) j := fun c j => by
    simp only [hΓ, mul_sum, mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (c _)]
  have z : ∀ (G : M r ℚ) c, Γ * G * Γ = Γ → ∑ i, (G *ᵥ Γ *ᵥ c) i • v i = ∑ i, c i • v i := fun G c p => sub_eq_zero.1
    (nd _ (sub_mem (s _) (s _)) fun y r => by
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 r
      rw [trace_mul_comm, sum_mul, trace_sum]
      exact sum_eq_zero fun j _ => by
        rw [smul_mul_assoc, trace_smul, mul_sub, trace_sub, t, t, mulVec_mulVec, mulVec_mulVec, p, sub_self, smul_zero])
  refine ⟨r, l, v, fun i => ∑ j, G i j • v j, ⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => s _, fun x p => ?_, fun x p => ?_⟩,
    fun i => ⟨m i, abs_sum_ne_zero_lem g l fun j => abs_sum_eq_lem_10 g (MatrixLinearNs206.smul (g2.artinGaloisDef_8 i j) ((h _ (m j)).mono (l := k + 3)).artinGaloisDef_8)⟩⟩ <;>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 p
  · refine (sum_congr rfl fun i _ => congrArg (· • v i) ?_).trans (z G c g1)
    rw [sum_mul, trace_sum]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, t]; rfl
  have y : Γᵀ = Γ := hΓ ▸ Matrix.ext fun i j => trace_mul_comm (v j) (v i)
  refine Eq.trans ?_ (z Gᵀ c (by simpa only [transpose_mul, y, Matrix.mul_assoc] using congrArg transpose g1))
  simp only [t]
  generalize Γ *ᵥ c = u
  simp only [smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, sum_smul, mul_comm (u _)]
  exact sum_comm
theorem submodule_mem_lem_38 (nd : CombinatoricsGraphNs1088 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, MatrixLinearNs1188 0 Q s) : ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ,
    LinearRecurrenceNs138 (Algebra.adjoin ℚ S).toSubmodule b b' ∧ ∀ i, b i ∈ insert 1 S ^ (n * n) ∧ MatrixLinearNs1188 7 Q (b i) ∧ MatrixLinearNs1188 7 Q (b' i) := by
  obtain ⟨r, l, b, b', c, p⟩ := core_arithmetic_iff_lem_250 g h_eq_hyp_8096 lin (submodule_eq_lem_454 S) nd (absDef_16 g h_eq_hyp_8096 h)
  exact ⟨r, l, b, b', c, fun i => ⟨(p i).1, (absDef_16 g h_eq_hyp_8096 h _ (p i).1).mono, (p i).2⟩⟩
theorem norm_le_lem_358 (f : SchemesCurvesNs450 ψ a) {r : ℕ} (l : r ≤ Q) {b b' : Fin r → M n ℚ} (h : LinearRecurrenceNs138 (B a).toSubmodule b b') (p : ∀ i, MatrixLinearNs1188 7 Q (b i) ∧ MatrixLinearNs1188 7 Q (b' i)) :
    ∃ ν, (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ (∀ x ∈ B a, Commute x ν) ∧ MatrixLinearNs1188 13 Q ν := by
  obtain ⟨_, d, d', ν, c, n1, polynomial_rings_not_lem_24⟩ := f.nu_2
  have e : ∑ k, (∑ i, b i * d k * b' i) * d' k = ∑ k, (∑ i, b i * b k * b' i) * b' k := by
    simpa [sum_mul] using c.matrix_linear_eq_of_ideal_lem h (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i))
  simp only [c.polynomial_rings_iff_lem_202 h, e] at n1
  obtain ⟨G, g1, g2⟩ := matrix_eq_lem_292 g lin (combinatoricsGraphDef_36 h_eq_hyp_8096) (combinatoricsGraphDef_36 h_eq_hyp_8096) (abs_sum_ne_zero_lem g l fun k => complexAnalyticDef_6 g h_eq_hyp_8096 (abs_sum_ne_zero_lem g l fun i =>
    complexAnalyticDef_6 g h_eq_hyp_8096 (complexAnalyticDef_6 g h_eq_hyp_8096 (p i).1 (p k).1) (p i).2.mono) (p k).2.mono)
  refine ⟨ν, n1, polynomial_rings_not_lem_24, (?_ : G = ν) ▸ g2⟩
  have := congrArg (ν * · * ν) g1
  simp only [← mul_assoc, mul_eq_one_comm.1 n1, one_mul] at this
  rwa [mul_assoc, n1, mul_one] at this
theorem matrix_linear_mem_of_submodule_lem_8 (le : Algebra.adjoin ℚ S ≤ B a) (nd : CombinatoricsGraphNs1088 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, MatrixLinearNs1188 0 Q s) {x : M n ℚ}
    (p : x ∈ Algebra.adjoin ℚ S) (s : MatrixLinearNs1188 15 Q x) {c : ℕ} (l : E 17 Q < c) (R : Type) [Ring R] [Algebra ℚ R] (Λ : Subring R)
    (κ : M n ℚ →ₗ[ℚ] R) (q : ℕ) (o : κ 1 = 1) (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) (d : c.factorial ∣ q)
    (u : ∀ s ∈ S, q • κ s ∈ Λ) : q ^ c • κ x ∈ Λ := by
  obtain ⟨r, -, b, b', e, w⟩ := submodule_mem_lem_38 g h_eq_hyp_8096 lin nd h
  rw [← e.e x p, map_sum, smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := abs_exists_lem_184 ((matrix_linear_mem_lem_1702 g h_eq_hyp_8096 (complexAnalyticDef_6 g h_eq_hyp_8096 (w i).2.2.mono s)).2.trans l.le)
  obtain ⟨t, ht⟩ : c.factorial * q ^ (n * n) ∣ q ^ c := (Nat.mul_dvd_mul_right d _).trans
    ((pow_succ' q _).symm.dvd.trans (pow_dvd_pow q ((core_arithmetic_le_lem_5026 17 h_eq_hyp_8096).trans_lt l)))
  have := (coreArithmeticDef_330 (P := fun j x => x ∈ B a ∧ q ^ j • κ x ∈ Λ) ⟨one_mem _, by rw [pow_zero, one_smul, o]; exact one_mem _⟩ (fun j x s r p => by
    have v : s ∈ B a ∧ q • κ s ∈ Λ := r.elim (fun e => e ▸ ⟨one_mem _, o ▸ nsmul_mem (one_mem _) q⟩) fun e =>
      ⟨le (Algebra.subset_adjoin e), u s e⟩
    exact ⟨mul_mem p.1 v.1, by simpa only [k p.1 v.1, smul_mul_smul_comm, pow_succ] using mul_mem p.2 v.2⟩) _ _ (w i).1).2
  rw [ht, mul_comm, mul_smul, mul_smul, map_smul, smul_comm (q ^ (n * n)), ← smul_assoc c.factorial, hz, Int.cast_smul_eq_zsmul]
  exact nsmul_mem (zsmul_mem this z) t
theorem submodule_abs_mem_of_card_lem {ι : Type} [Fintype ι] (c : Fintype.card ι * (n * n) ≤ Q) {s : ι → M n ℚ} (h : ∀ i, MatrixLinearNs1188 0 Q (s i)) {x : M n ℚ}
    (p : x ∈ Subalgebra.centralizer ℚ (Set.range s)) :
    x ∈ Submodule.span ℚ {y | y ∈ Subalgebra.centralizer ℚ (Set.range s) ∧ MatrixLinearNs1188 6 Q y} := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ι × Fin n × Fin n) (Fin n × Fin n) ℚ,
    A = of fun i p => (s i.1 * single p.1 p.2 1 - single p.1 p.2 1 * s i.1 : M n ℚ) i.2.1 i.2.2 := ⟨_, rfl⟩
  have o : ∀ i j, MatrixLinearNs1188 1 Q (single i j 1 : M n ℚ) := fun i j => abs_sum_eq_lem_10 g (j := 0) fun _ _ => CombinatoricsGraphNs332.computable_eq_lem_50 _ CombinatoricsGraphNs332.mvpoly_poly_eq_lem
  have c' : Fintype.card (ι × Fin n × Fin n) ≤ Q := by simpa using c
  obtain ⟨G, g1, g2⟩ := matrix_eq_lem_292 g lin c' (by simpa using h_eq_hyp_8096) (A := A) (k := 3) (hA ▸ fun i p =>
    abs_sum_eq_lem_10 g (MatrixLinearNs206.core_arithmetic_prop_lem_12 (complexAnalyticDef_6 g h_eq_hyp_8096 (h _).mono (o _ _)).artinGaloisDef_8 (complexAnalyticDef_6 g h_eq_hyp_8096 (o _ _) (h _).mono).artinGaloisDef_8) (by omega) _ _)
  have a3 : MatrixLinearNs1188 4 Q A := hA ▸ fun i p => (abs_sum_eq_lem_10 g (MatrixLinearNs206.core_arithmetic_prop_lem_12 (complexAnalyticDef_6 g h_eq_hyp_8096 (h _).mono (o _ _)).artinGaloisDef_8 (complexAnalyticDef_6 g h_eq_hyp_8096 (o _ _) (h _).mono).artinGaloisDef_8)).mono
    (by omega) _ _
  have IsIntegralExistsPred : ∀ y : M n ℚ, y ∈ Subalgebra.centralizer ℚ (Set.range s) ↔ A *ᵥ (fun p => y p.1 p.2) = 0 := fun y => by
    have : ∀ i, (A *ᵥ fun p => y p.1 p.2) i = (s i.1 * y - y * s i.1 : M n ℚ) i.2.1 i.2.2 := fun i => by
      have e : y = ∑ p : Fin n × Fin n, y p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
        simpa [Fintype.sum_prod_type] using matrix_eq_sum_single y
      conv_rhs => rw [e]
      simp only [hA, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply,
        mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _ _)]
    exact ⟨fun r => funext fun i => (this i).trans (congrFun₂ (sub_eq_zero.2 (r _ ⟨i.1, rfl⟩)) _ _), fun r => Set.forall_mem_range.2
      fun i => sub_eq_zero.1 (Matrix.ext fun u v => (this (i, u, v)).symm.trans (congrFun r _))⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - G * A := ⟨_, rfl⟩
  have e1 : A * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, g1, sub_self]
  have e2 : P *ᵥ (fun p => x p.1 p.2) = fun p => x p.1 p.2 := by
    rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, (IsIntegralExistsPred x).1 p, mulVec_zero, sub_zero]
  have matrix_linear_eq_lem_9940 : MatrixLinearNs1188 6 Q P := hP ▸ abs_sum_eq_lem_10 g (MatrixLinearNs206.core_arithmetic_prop_lem_12 MatrixLinearNs206.mvpoly_poly_eq_lem (schemes_curves_eq_lem_22 g c' g2 a3).artinGaloisDef_8)
  rw [show x = ∑ q : Fin n × Fin n, x q.1 q.2 • of fun i j => P (i, j) q from Matrix.ext fun i j => (congrFun e2 (i, j)).symm.trans (by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm (x _ _)])]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(IsIntegralExistsPred _).2 (funext fun i => congrFun₂ e1 i q), fun _ _ => matrix_linear_eq_lem_9940 _ _⟩)

end PureShimura.CoreArithmeticNs300
