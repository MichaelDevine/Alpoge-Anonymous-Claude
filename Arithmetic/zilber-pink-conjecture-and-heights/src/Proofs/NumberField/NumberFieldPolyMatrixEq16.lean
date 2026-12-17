import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex NumberField aux_sym_6671.aux_sym_2639
open aux_sym_7836 (AuxNs5604 aux_sym_3395)
open E (AuxStruct297 aux_sym_3254 aux_sym_274)
open aux_sym_6671.Lie (AuxNs120 aux_sym_1028)
open Polynomial

section h_step_40218
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]

theorem aux_eq_lem_435 (x y : aux_sym_3583 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_6311 (c : K) (x : aux_sym_3583 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem aux_eq_zero_lem_887 : ad L K (0 : aux_sym_3583 n K) = 0 := by simp [ad]

theorem sum_eq_lem_640 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem sum_eq_lem_451 (x y : aux_sym_3583 n K) (k : Fin n) :
    aux_sym_1028 L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [aux_sym_1028, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_lem_13 (x y : aux_sym_3583 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem aux_eq_lem_13295 (c : K) (M : aux_sym_5046 n K) (v : aux_sym_3583 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aux_eq_lem_2861 (x y : aux_sym_3583 n K) :
    ad L K (aux_sym_1028 L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (aux_sym_1028 L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, sum_eq_lem_451, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := sum_lem_13 L x y
  have aux_sym_7858 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [sum_lem_13, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, aux_sym_7858, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, sum_eq_lem_640]

theorem aux_eq_lem_1931 (x y v : aux_sym_3583 n K) :
    ad L K x *ᵥ aux_sym_1028 L K y v = aux_sym_1028 L K (ad L K x *ᵥ y) v + aux_sym_1028 L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (aux_eq_lem_2861 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [aux_sym_1028] at h ⊢
  rw [h]; abel

theorem aux_eq_lem_1418 (x y v : aux_sym_3583 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (aux_sym_6589 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ aux_sym_1028 L K y v = (a + b) • aux_sym_1028 L K y v := by
  rw [aux_eq_lem_1931, hy, aux_sym_6589]
  simp only [aux_sym_1028, aux_eq_lem_6311, aux_eq_lem_13295, Matrix.mulVec_smul, add_smul]

theorem aux_eq_lem_11934 (y y' v : aux_sym_3583 n K) : aux_sym_1028 L K (y + y') v = aux_sym_1028 L K y v + aux_sym_1028 L K y' v := by
  simp [aux_sym_1028, aux_eq_lem_435, Matrix.add_mulVec]

theorem aux_eq_lem_3992 (y v v' : aux_sym_3583 n K) : aux_sym_1028 L K y (v + v') = aux_sym_1028 L K y v + aux_sym_1028 L K y v' := by
  simp [aux_sym_1028, Matrix.mulVec_add]

theorem aux_eq_lem_15504 (c : K) (y v : aux_sym_3583 n K) : aux_sym_1028 L K (c • y) v = c • aux_sym_1028 L K y v := by
  simp [aux_sym_1028, aux_eq_lem_6311, aux_eq_lem_13295]

theorem aux_eq_lem_14018 (c : K) (y v : aux_sym_3583 n K) : aux_sym_1028 L K y (c • v) = c • aux_sym_1028 L K y v := by
  simp [aux_sym_1028, Matrix.mulVec_smul]

theorem aux_eq_zero_lem_1658 (v : aux_sym_3583 n K) : aux_sym_1028 L K 0 v = 0 := by simp [aux_sym_1028, aux_eq_zero_lem_887]
theorem aux_eq_zero_lem_1086 (v : aux_sym_3583 n K) : aux_sym_1028 L K v 0 = 0 := by simp [aux_sym_1028]

theorem aux_eq_lem_1299 (y y' v : aux_sym_3583 n K) : aux_sym_1028 L K (y - y') v = aux_sym_1028 L K y v - aux_sym_1028 L K y' v := by
  have := aux_eq_lem_11934 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem aux_eq_lem_15950 (y v v' : aux_sym_3583 n K) : aux_sym_1028 L K y (v - v') = aux_sym_1028 L K y v - aux_sym_1028 L K y v' := by
  simp [aux_sym_1028, Matrix.mulVec_sub]

theorem aux_eq_lem_7684 (c c' b : aux_sym_3583 n K) :
    aux_sym_1028 L K (aux_sym_1028 L K c c') b = aux_sym_1028 L K c (aux_sym_1028 L K c' b) - aux_sym_1028 L K c' (aux_sym_1028 L K c b) := by
  have h := aux_eq_lem_2861 L c c'
  simp only [aux_sym_1028] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_step_40218


theorem aux_eq_zero_lem_1936 {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (x : aux_sym_3583 n K) : aux_sym_1028 L K x x = 0 := by
  ext k
  rw [sum_eq_lem_451, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def auxDef_14191 {n : ℕ} (_L : MatrixSumStruct n) (K : Type) : Type := Fin n → K

section auxDef_14191
variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]

instance auxDef_14191.h_step_10927 : LieRing (auxDef_14191 L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => aux_sym_1028 L K x y
    add_lie := fun x y z => aux_eq_lem_11934 L x y z
    lie_add := fun x y z => aux_eq_lem_3992 L x y z
    lie_self := fun x => aux_eq_zero_lem_1936 L x
    leibniz_lie := fun x y z => aux_eq_lem_1931 L x y z }

instance auxDef_14191.h_step_18393 : LieAlgebra K (auxDef_14191 L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => aux_eq_lem_14018 L c x y }

instance auxDef_14191.h_step_34261 : FiniteDimensional K (auxDef_14191 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem aux_eq_lem_6694 (x y : auxDef_14191 L K) : ⁅x, y⁆ = (aux_sym_1028 L K x y : auxDef_14191 L K) := rfl

theorem trace_linear_map_eq_lem_5 (M : aux_sym_5046 n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem trace_eq_lem_28 (x y : auxDef_14191 L K) :
    killingForm K (auxDef_14191 L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← trace_linear_map_eq_lem_5, Matrix.mulVecLin_mul]
  rfl

theorem trace_eq_lem_35 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem det_ne_zero_lem_15 (hp : (aux_sym_8060 L).Nonempty) : (aux_sym_9261 L K).det ≠ 0 := by
  obtain ⟨J, aux_sym_5952⟩ := hp
  let h_step_4370 : aux_sym_5046 n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], aux_sym_9261 L R = (Int.castRingHom R).mapMatrix h_step_4370 := by
    intro R _; ext i j; simp [aux_sym_9261, h_step_4370]
  have h1 := aux_sym_5952.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have aux_sym_5944 : h_step_4370.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast aux_sym_5944

theorem aux_lem_20061 (hp : (aux_sym_8060 L).Nonempty) : LieAlgebra.IsKilling K (auxDef_14191 L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have aux_sym_6589 : aux_sym_9261 L K *ᵥ x = 0 := by
    ext i
    have := hx (show auxDef_14191 L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [trace_eq_lem_28, sum_lem_13, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, trace_eq_lem_35, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, aux_sym_9261, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_15 L K hp) aux_sym_6589
end auxDef_14191

def auxDef_4883 {n : ℕ} {L : MatrixSumStruct n} {K : Type} (y : auxDef_14191 L K) : aux_sym_3583 n K := y

def linearMapDef_6 {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] : auxDef_14191 L K →ₗ[K] aux_sym_3583 n K where
  toFun := auxDef_4883
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aux_eq_zero_lem_1546 {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] : auxDef_4883 (0 : auxDef_14191 L K) = 0 := rfl
section h_step_26143
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_eval_eq_of_poly_lem_15 {f : Module.End K V} {μ : K} {v : V} (aux_sym_6589 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨aux_sym_6589, h0⟩)

theorem aux_mem_lem_1047 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (aux_sym_6589 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨aux_sym_6589, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem of_i_sup_lem_5 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (aux_sym_1264 : ∀ a b, P a → P b → P (a + b)) (h_step_1233 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) h_step_1233 h0 aux_sym_1264
end h_step_26143


section h_step_47350
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def finsetDef_427 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def polyDef_131 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (finsetDef_427 f) id μ

theorem eval_eq_lem_87 (f : Module.End K V) {μ : K} (hμ : μ ∈ finsetDef_427 f) : (polyDef_131 f μ).eval μ = 1 := by
  show (Lagrange.basis (finsetDef_427 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := finsetDef_427 f) (Set.injOn_id _) hμ

theorem eval_eq_zero_lem_15 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ finsetDef_427 f) :
    (polyDef_131 f μ).eval ν = 0 := by
  show (Lagrange.basis (finsetDef_427 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := finsetDef_427 f) h hν

theorem aeval_sum_eq_of_i_sup_lem {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ finsetDef_427 f, aeval f (polyDef_131 f μ) v := by
  refine of_i_sup_lem_5 hD (P := fun v => v = ∑ μ ∈ finsetDef_427 f, aeval f (polyDef_131 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_eval_eq_of_poly_lem_15 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ finsetDef_427 f := aux_mem_lem_1047 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [eval_eq_zero_lem_15 f hμ hν, zero_smul])
      (fun h => absurd hν h), eval_eq_lem_87 f hν, one_smul]

theorem aeval_mem_of_i_sup_lem {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (polyDef_131 f μ) v ∈ f.eigenspace μ := by
  refine of_i_sup_lem_5 hD (P := fun v => aeval f (polyDef_131 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_eval_eq_of_poly_lem_15 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [eval_eq_zero_lem_15 f hμν (aux_mem_lem_1047 hw h0), zero_smul]; exact zero_mem _

theorem aeval_mem_of_poly_submodule_lem_2 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem aeval_ne_zero_of_i_sup_lem_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ finsetDef_427 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (polyDef_131 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [aeval_sum_eq_of_i_sup_lem hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (aeval_mem_of_i_sup_lem hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_step_47350


section h_step_35809
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (auxDef_14191 L K)] (H : LieSubalgebra K (auxDef_14191 L K)) [H.IsCartanSubalgebra]

theorem aux_eq_lem_12171 (z : H) {χ : H → K} {y : auxDef_14191 L K} (hy : y ∈ rootSpace H χ) :
    ad L K (auxDef_4883 (z : auxDef_14191 L K)) *ᵥ auxDef_4883 y = χ z • auxDef_4883 y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg auxDef_4883 this

theorem i_sup_eq_lem_31 : ⨆ χ : Weight K H (auxDef_14191 L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem aux_lem_4767 {P : auxDef_14191 L K → Prop} (h0 : P 0) (aux_sym_1264 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (auxDef_14191 L K)), ∀ y ∈ rootSpace H χ, P y) (v : auxDef_14191 L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [i_sup_eq_lem_31 H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 aux_sym_1264

theorem aux_lem_26946 {P : aux_sym_3583 n K → Prop} (h0 : P 0) (aux_sym_1264 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (auxDef_14191 L K)), ∀ y ∈ rootSpace H χ, P (auxDef_4883 y)) (v : aux_sym_3583 n K) : P v :=
  aux_lem_4767 H (P := fun y => P (auxDef_4883 y)) h0 aux_sym_1264 hm v

theorem aux_eq_lem_12076 (z : H) (hz : ∀ χ : Weight K H (auxDef_14191 L K), ∃ k : ℤ, χ z = k) :
    aux_decl_371 L (auxDef_4883 (z : auxDef_14191 L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine aux_lem_26946 H (P := fun v => v ∈ aux_decl_371 L (auxDef_4883 (z : auxDef_14191 L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : auxDef_4883 y ∈ wt L (auxDef_4883 (z : auxDef_14191 L K)) k := by
    show auxDef_4883 y ∈ Module.End.eigenspace (ad L K (auxDef_4883 (z : auxDef_14191 L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, aux_eq_lem_12171 H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (auxDef_4883 (z : auxDef_14191 L K)) i) k) this

variable {H} in
theorem aux_mem_lem_2791 {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) {χ : Weight K H (auxDef_14191 L K)} {a : H}
    (ha : auxDef_4883 (a : auxDef_14191 L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, auxDef_4883 y ∈ I := by
  intro y hy
  have hy' : ad L K (auxDef_4883 (a : auxDef_14191 L K)) *ᵥ auxDef_4883 y ∈ I := by
    have h_step_16070 : auxDef_4883 y ∈ aux_sym_9307 L I := by rw [hI]; exact Submodule.mem_top
    simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_step_16070
    exact h_step_16070 _ ha
  rw [aux_eq_lem_12171 H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def finsetDef_271 (I : aux_sym_6650 n K) : Finset (Weight K H (auxDef_14191 L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, auxDef_4883 y ∈ I

variable {H} in
theorem aux_mem_lem_2375 {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) {α : Weight K H (auxDef_14191 L K)} (hα : α ∈ finsetDef_271 H I) :
    auxDef_4883 ((coroot α : H) : auxDef_14191 L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (linearMapDef_6 L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have h_step_45960 : auxDef_4883 z ∈ aux_sym_9307 L I := by rw [hI]; exact Submodule.mem_top
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_step_45960
  exact h_step_45960 _ hyI

def auxDef_6078 (α : Weight K H (auxDef_14191 L K)) : ℕ := (Fintype.equivFin (Weight K H (auxDef_14191 L K)) α : ℕ)

theorem aux_injective_lem_339 : Function.Injective (auxDef_6078 H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def auxDef_14244 (α χ : Weight K H (auxDef_14191 L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem aux_eq_lem_14367 (α χ : Weight K H (auxDef_14191 L K)) : χ (coroot α) = (auxDef_14244 H α χ : K) := by
  rw [apply_coroot_eq_cast, auxDef_14244]

def polySumDef_17 (I : aux_sym_6650 n K) (χ : Weight K H (auxDef_14191 L K)) : ℤ[X] :=
  ∑ α ∈ finsetDef_271 H I, Polynomial.C (auxDef_14244 H α χ) * Polynomial.X ^ auxDef_6078 H α

variable {H} in
theorem aux_ne_zero_lem_665 {I : aux_sym_6650 n K} {χ : Weight K H (auxDef_14191 L K)} (hχ : χ ∈ finsetDef_271 H I) : polySumDef_17 H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (auxDef_6078 H χ)) h0
  simp only [polySumDef_17, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (aux_injective_lem_339 H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [aux_eq_lem_14367, hc] at h2
  norm_num at h2

theorem eval_ne_zero_lem_19 (I : aux_sym_6650 n K) : ∃ t : ℕ, ∀ χ ∈ finsetDef_271 H I, (polySumDef_17 H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ finsetDef_271 H I, polySumDef_17 H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => aux_ne_zero_lem_665 hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def sumDef_193 (I : aux_sym_6650 n K) (t : ℕ) : H := ∑ α ∈ finsetDef_271 H I, ((t : K) ^ auxDef_6078 H α) • coroot α

theorem eval_eq_lem_60 (I : aux_sym_6650 n K) (t : ℕ) (χ : Weight K H (auxDef_14191 L K)) :
    χ (sumDef_193 H I t) = (((polySumDef_17 H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, sumDef_193, map_sum]
  simp only [map_smul, Weight.toLinear_apply, aux_eq_lem_14367, smul_eq_mul, polySumDef_17, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem aux_mem_lem_1236 {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) (t : ℕ) : auxDef_4883 ((sumDef_193 H I t : H) : auxDef_14191 L K) ∈ I := by
  have : ((sumDef_193 H I t : H) : auxDef_14191 L K) =
      ∑ α ∈ finsetDef_271 H I, ((t : K) ^ auxDef_6078 H α) • ((coroot α : H) : auxDef_14191 L K) := by
    simp [sumDef_193]
  show ((sumDef_193 H I t : H) : auxDef_14191 L K) ∈ I.comap (linearMapDef_6 L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (aux_mem_lem_2375 hI hα)
end h_step_35809

section h_step_31651
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (auxDef_14191 L K)] {H : LieSubalgebra K (auxDef_14191 L K)} [H.IsCartanSubalgebra]

def auxDef_4241 (H : LieSubalgebra K (auxDef_14191 L K)) [H.IsCartanSubalgebra] (I : aux_sym_6650 n K) (t : ℕ) : Module.End K (aux_sym_3583 n K) :=
  (ad L K (auxDef_4883 ((sumDef_193 H I t : H) : auxDef_14191 L K))).mulVecLin

theorem aux_eq_zero_lem_1031 {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) {χ β : Weight K H (auxDef_14191 L K)} (hχ : χ ∈ finsetDef_271 H I)
    (hβ : β.IsNonZero) (h_step_45110 : β ∉ finsetDef_271 H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact h_step_45110 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, aux_mem_lem_2791 hI (aux_mem_lem_2375 hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (auxDef_14191 L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have aux_sym_8036 := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left aux_sym_8036

theorem aux_eq_zero_lem_2052 {χ : Weight K H (auxDef_14191 L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem submodule_mem_lem_21 {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) (y : H) (hy : auxDef_4883 (y : auxDef_14191 L K) ∈ I) :
    auxDef_4883 (y : auxDef_14191 L K) ∈ Submodule.span K
      (((finsetDef_271 H I).image fun α => auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) : Set (aux_sym_3583 n K)) := by
  let ι : H →ₗ[K] aux_sym_3583 n K := (linearMapDef_6 L K).comp (H.incl : H →ₗ[K] auxDef_14191 L K)
  have hι : ∀ z : H, ι z = auxDef_4883 (z : auxDef_14191 L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (auxDef_14191 L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := auxDef_14191 L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let aux_sym_4540 : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((finsetDef_271 H I : Finset _) : Set (Weight K H (auxDef_14191 L K))))
  let aux_sym_9513 : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (auxDef_14191 L K) | β.IsNonZero ∧ β ∉ finsetDef_271 H I})
  have hle : (⊤ : Submodule K H) ≤ aux_sym_4540 ⊔ aux_sym_9513 := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases h_step_41949 : α ∈ finsetDef_271 H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, h_step_41949, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, h_step_41949⟩, rfl⟩)
  obtain ⟨aux_sym_2778, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have aux_sym_8118 : aux_sym_4540 ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact aux_mem_lem_2375 hI (Finset.mem_coe.mp hα)
  have h_step_34254 : ι y2 ∈ I := by
    have : y2 = y - aux_sym_2778 := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (aux_sym_8118 hy1)
  have hz : ∀ χ : Weight K H (auxDef_14191 L K), χ y2 = 0 := by
    intro χ
    by_cases h_step_30991 : χ.IsNonZero
    · by_cases h_step_15566 : χ ∈ finsetDef_271 H I
      · have aux_sym_3777 : aux_sym_9513 ≤ LinearMap.ker (Weight.toLinear K H (auxDef_14191 L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, h_step_45110⟩, rfl⟩
          show Weight.toLinear K H (auxDef_14191 L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact aux_eq_zero_lem_1031 hI h_step_15566 hβ h_step_45110
        have := aux_sym_3777 hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact h_step_15566 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_step_30991, aux_mem_lem_2791 hI h_step_34254 h⟩)
    · exact aux_eq_zero_lem_2052 h_step_30991 y2
  have h_step_18993 : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (auxDef_14191 L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have h_step_17688 : y = aux_sym_2778 := by rw [← hsum, h_step_18993, add_zero]
  have h_step_29657 : aux_sym_4540 ≤ (Submodule.span K
      (((finsetDef_271 H I).image fun α => auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) : Set (aux_sym_3583 n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, h_step_17688]
  exact h_step_29657 hy1

theorem aeval_eq_zero_lem_34 {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ finsetDef_271 H I, χ (sumDef_193 H I t) ≠ 0)
    {α : Weight K H (auxDef_14191 L K)} (hα : α ∈ finsetDef_271 H I) (v : aux_sym_3583 n K) :
    ad L K (auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) *ᵥ aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) v = 0 := by
  refine aux_lem_26946 H (P := fun v => ad L K (auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) *ᵥ
      aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have h_step_25185 : auxDef_4883 y ∈ (auxDef_4241 H I t).eigenspace (χ (sumDef_193 H I t)) := by
    rw [Module.End.mem_eigenspace_iff, auxDef_4241, Matrix.mulVecLin_apply, aux_eq_lem_12171 H _ hy]
  show ad L K (auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) *ᵥ aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) (auxDef_4883 y) = 0
  rw [aeval_eval_eq_of_poly_lem_15 h_step_25185]
  by_cases hy0 : auxDef_4883 y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := aux_mem_lem_1047 h_step_25185 hy0
  by_cases h_step_1673 : χ (sumDef_193 H I t) = 0
  · have h_step_48452 : χ (coroot α) = 0 := by
      by_cases h_step_30991 : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_step_30991, aux_mem_lem_2791 hI (aux_mem_lem_2375 hI hα) h⟩) h_step_1673
      · exact aux_eq_zero_lem_2052 h_step_30991 _
    rw [Matrix.mulVec_smul, aux_eq_lem_12171 H _ hy, h_step_48452, zero_smul, smul_zero]
  · rw [eval_eq_zero_lem_15 _ (Ne.symm h_step_1673) hS, zero_smul, Matrix.mulVec_zero]

theorem submodule_aeval_mem_lem {I : aux_sym_6650 n K} (hI : aux_sym_9307 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ finsetDef_271 H I, χ (sumDef_193 H I t) ≠ 0)
    (v : aux_sym_3583 n K) (aux_sym_6589 : v ∈ I) :
    aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) v ∈ Submodule.span K
      (((finsetDef_271 H I).image fun α => auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) : Set (aux_sym_3583 n K)) := by
  set S := Submodule.span K
      (((finsetDef_271 H I).image fun α => auxDef_4883 ((coroot α : H) : auxDef_14191 L K)) : Set (aux_sym_3583 n K)) with h_step_38171
  have hnorm : ∀ m x : auxDef_14191 L K, auxDef_4883 m ∈ I → auxDef_4883 ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : auxDef_4883 x ∈ aux_sym_9307 L I := by rw [hI]; exact Submodule.mem_top
    simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (auxDef_14191 L K) :=
    { toSubmodule := I.comap (linearMapDef_6 L K)
      lie_mem := fun {x m} hm => by
        show auxDef_4883 ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have h_step_2267 := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show auxDef_14191 L K from v) ∈ (I'.restr H).toSubmodule := aux_sym_6589
  rw [h_step_2267, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have h_step_1292 : v = auxDef_4883 (y + z) := hyz.symm
  change v = auxDef_4883 y + auxDef_4883 z at h_step_1292
  rw [h_step_1292, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : auxDef_4883 y ∈ I := (Submodule.mem_inf.mp hy).1
    have h_step_8828 : y ∈ H := (Submodule.mem_inf.mp hy).2
    have h_step_42392 : auxDef_4241 H I t (auxDef_4883 y) = 0 := by
      have h0 : ⁅(sumDef_193 H I t : H), (⟨y, h_step_8828⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => auxDef_4883 (w : auxDef_14191 L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have h_step_25185 : auxDef_4883 y ∈ (auxDef_4241 H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact h_step_42392
    rw [aeval_eval_eq_of_poly_lem_15 h_step_25185]
    by_cases hy0 : auxDef_4883 y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [eval_eq_lem_87 _ (aux_mem_lem_1047 h_step_25185 hy0), one_smul]
    exact submodule_mem_lem_21 hI ⟨y, h_step_8828⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) (auxDef_4883 z) ∈ S)
      hz (fun α z hz => ?_) (by rw [aux_eq_zero_lem_1546, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) (auxDef_4883 a + auxDef_4883 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) (auxDef_4883 z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [aux_eq_zero_lem_1546, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (auxDef_4241 H I t) (polyDef_131 (auxDef_4241 H I t) 0) (auxDef_4883 a + auxDef_4883 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have h_step_55608 : α.val ∈ finsetDef_271 H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have h_step_25185 : auxDef_4883 z ∈ (auxDef_4241 H I t).eigenspace (α.val (sumDef_193 H I t)) := by
      rw [Module.End.mem_eigenspace_iff, auxDef_4241, Matrix.mulVecLin_apply, aux_eq_lem_12171 H _ hz]
    rw [aeval_eval_eq_of_poly_lem_15 h_step_25185]
    by_cases h_step_18726 : auxDef_4883 z = 0
    · rw [h_step_18726, smul_zero]; exact zero_mem _
    rw [eval_eq_zero_lem_15 _ (Ne.symm (hreg _ h_step_55608)) (aux_mem_lem_1047 h_step_25185 h_step_18726), zero_smul]
    exact zero_mem _
theorem aux_lem_1593 : submoduleFinsetDef_3 := by
  intro n L K _ _ _ I h_step_31441 hI
  haveI := aux_lem_20061 L K h_step_31441
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := auxDef_14191 L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have h_step_28412 : aux_sym_9307 L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := eval_ne_zero_lem_19 (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ finsetDef_271 (LieSubalgebra.engel K x0) I, χ (sumDef_193 (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [eval_eq_lem_60]; exact_mod_cast ht χ hχ
  have h_step_19565 := aux_eq_lem_12076 (LieSubalgebra.engel K x0) _ fun χ => ⟨_, eval_eq_lem_60 (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, aux_sym_1028 L K (auxDef_4883 ((sumDef_193 (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : auxDef_14191 L K)) b = 0 →
      aeval (auxDef_4241 (LieSubalgebra.engel K x0) I t) (polyDef_131 (auxDef_4241 (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (auxDef_4241 (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [aeval_eval_eq_of_poly_lem_15 hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [eval_eq_lem_87 _ (aux_mem_lem_1047 hbe h0), one_smul]
  refine ⟨_, aux_mem_lem_1236 h_step_28412 t, h_step_19565, (finsetDef_271 (LieSubalgebra.engel K x0) I).image fun α =>
    auxDef_4883 ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : auxDef_14191 L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨aux_mem_lem_2375 h_step_28412 hα, aux_eq_lem_12076 _ _ fun χ => ⟨_, aux_eq_lem_14367 _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact aeval_eq_zero_lem_34 h_step_28412 t hreg hα b
  · intro b hb h_step_42392
    rw [← hP0 b h_step_42392]
    exact submodule_aeval_mem_lem h_step_28412 t hreg b hb
end h_step_31651

end aux_sym_6671.E7
