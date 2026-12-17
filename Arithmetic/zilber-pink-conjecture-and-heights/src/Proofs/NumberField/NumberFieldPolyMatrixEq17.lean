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

theorem aux_eq_lem_8316 (x y : aux_sym_3583 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_8562 (c : K) (x : aux_sym_3583 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem aux_eq_zero_lem_706 : ad L K (0 : aux_sym_3583 n K) = 0 := by simp [ad]

theorem sum_eq_lem_836 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem sum_eq_lem_871 (x y : aux_sym_3583 n K) (k : Fin n) :
    aux_sym_1028 L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [aux_sym_1028, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_lem_199 (x y : aux_sym_3583 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem aux_eq_lem_15269 (c : K) (M : aux_sym_5046 n K) (v : aux_sym_3583 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aux_eq_lem_5570 (x y : aux_sym_3583 n K) :
    ad L K (aux_sym_1028 L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (aux_sym_1028 L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, sum_eq_lem_871, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := sum_lem_199 L x y
  have aux_sym_7858 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [sum_lem_199, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, aux_sym_7858, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, sum_eq_lem_836]

theorem aux_eq_lem_13988 (x y v : aux_sym_3583 n K) :
    ad L K x *ᵥ aux_sym_1028 L K y v = aux_sym_1028 L K (ad L K x *ᵥ y) v + aux_sym_1028 L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (aux_eq_lem_5570 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [aux_sym_1028] at h ⊢
  rw [h]; abel

theorem aux_eq_lem_5054 (x y v : aux_sym_3583 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (aux_sym_6589 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ aux_sym_1028 L K y v = (a + b) • aux_sym_1028 L K y v := by
  rw [aux_eq_lem_13988, hy, aux_sym_6589]
  simp only [aux_sym_1028, aux_eq_lem_8562, aux_eq_lem_15269, Matrix.mulVec_smul, add_smul]

theorem aux_eq_lem_7385 (y y' v : aux_sym_3583 n K) : aux_sym_1028 L K (y + y') v = aux_sym_1028 L K y v + aux_sym_1028 L K y' v := by
  simp [aux_sym_1028, aux_eq_lem_8316, Matrix.add_mulVec]

theorem aux_eq_lem_2522 (y v v' : aux_sym_3583 n K) : aux_sym_1028 L K y (v + v') = aux_sym_1028 L K y v + aux_sym_1028 L K y v' := by
  simp [aux_sym_1028, Matrix.mulVec_add]

theorem aux_eq_lem_7607 (c : K) (y v : aux_sym_3583 n K) : aux_sym_1028 L K (c • y) v = c • aux_sym_1028 L K y v := by
  simp [aux_sym_1028, aux_eq_lem_8562, aux_eq_lem_15269]

theorem aux_eq_lem_2719 (c : K) (y v : aux_sym_3583 n K) : aux_sym_1028 L K y (c • v) = c • aux_sym_1028 L K y v := by
  simp [aux_sym_1028, Matrix.mulVec_smul]

theorem aux_eq_zero_lem_1887 (v : aux_sym_3583 n K) : aux_sym_1028 L K 0 v = 0 := by simp [aux_sym_1028, aux_eq_zero_lem_706]
theorem aux_eq_zero_lem_2050 (v : aux_sym_3583 n K) : aux_sym_1028 L K v 0 = 0 := by simp [aux_sym_1028]

theorem aux_eq_lem_820 (y y' v : aux_sym_3583 n K) : aux_sym_1028 L K (y - y') v = aux_sym_1028 L K y v - aux_sym_1028 L K y' v := by
  have := aux_eq_lem_7385 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem aux_eq_lem_7786 (y v v' : aux_sym_3583 n K) : aux_sym_1028 L K y (v - v') = aux_sym_1028 L K y v - aux_sym_1028 L K y v' := by
  simp [aux_sym_1028, Matrix.mulVec_sub]

theorem aux_eq_lem_6533 (c c' b : aux_sym_3583 n K) :
    aux_sym_1028 L K (aux_sym_1028 L K c c') b = aux_sym_1028 L K c (aux_sym_1028 L K c' b) - aux_sym_1028 L K c' (aux_sym_1028 L K c b) := by
  have h := aux_eq_lem_5570 L c c'
  simp only [aux_sym_1028] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_step_40218

section h_step_36740
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_eval_eq_of_poly_lem_6 {f : Module.End K V} {μ : K} {v : V} (aux_sym_6589 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨aux_sym_6589, h0⟩)

theorem aux_mem_lem_944 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (aux_sym_6589 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨aux_sym_6589, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem of_i_sup_lem_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (aux_sym_1264 : ∀ a b, P a → P b → P (a + b)) (h_step_1233 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) h_step_1233 h0 aux_sym_1264
end h_step_36740

theorem aeval_eq_of_poly_lem_52 {n : ℕ} {K : Type} [Field K] (M : aux_sym_5046 n K) (p : K[X]) (v : aux_sym_3583 n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (aux_sym_3583 n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section h_step_24610
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def finsetDef_371 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def polyDef_95 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (finsetDef_371 f) id μ

theorem eval_eq_lem_101 (f : Module.End K V) {μ : K} (hμ : μ ∈ finsetDef_371 f) : (polyDef_95 f μ).eval μ = 1 := by
  show (Lagrange.basis (finsetDef_371 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := finsetDef_371 f) (Set.injOn_id _) hμ

theorem eval_eq_zero_lem_3 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ finsetDef_371 f) :
    (polyDef_95 f μ).eval ν = 0 := by
  show (Lagrange.basis (finsetDef_371 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := finsetDef_371 f) h hν

theorem aeval_sum_eq_of_i_sup_lem_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ finsetDef_371 f, aeval f (polyDef_95 f μ) v := by
  refine of_i_sup_lem_2 hD (P := fun v => v = ∑ μ ∈ finsetDef_371 f, aeval f (polyDef_95 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_eval_eq_of_poly_lem_6 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ finsetDef_371 f := aux_mem_lem_944 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [eval_eq_zero_lem_3 f hμ hν, zero_smul])
      (fun h => absurd hν h), eval_eq_lem_101 f hν, one_smul]

theorem aeval_mem_of_i_sup_lem_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (polyDef_95 f μ) v ∈ f.eigenspace μ := by
  refine of_i_sup_lem_2 hD (P := fun v => aeval f (polyDef_95 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_eval_eq_of_poly_lem_6 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [eval_eq_zero_lem_3 f hμν (aux_mem_lem_944 hw h0), zero_smul]; exact zero_mem _

theorem aeval_mem_of_poly_submodule_lem {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem aeval_ne_zero_of_i_sup_lem {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ finsetDef_371 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (polyDef_95 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [aeval_sum_eq_of_i_sup_lem_2 hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (aeval_mem_of_i_sup_lem_2 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_step_24610

theorem aux_ne_lem_225 (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem linear_map_ne_lem {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨aux_sym_5027, aux_sym_3145⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨aux_sym_5027, aux_sym_3145, fun i hi => ?_⟩
    have h_step_7002 : aux_sym_5027 (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, aux_sym_3145, smul_eq_mul, mul_one]
    rw [h_step_7002] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have aux_sym_2720 : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, h_step_20812, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem aux_sym_2720 inferInstance
    have h_step_20810 : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨aux_sym_5027 + ((1 / 2 - aux_sym_5027 μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [aux_sym_3145, h_step_20810]
    · have : (aux_sym_5027 + ((1 / 2 - aux_sym_5027 μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact aux_ne_lem_225 i

theorem aux_exists_lem_95 {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem prod_lt_of_linear_map_finset_lem {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section h_step_12644
attribute [local instance] Classical.propDecidable

theorem aux_iff_lem_1396 {n : ℕ} {K : Type} [Field K] (M : aux_sym_5046 n K) (μ : K) (v : aux_sym_3583 n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem aux_eq_lem_6140 {n : ℕ} {K : Type} [Field K] {A B : aux_sym_5046 n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem aux_lem_31907 : auxDef_2099 := by
  intro n L K _ _ _ I h_step_11183 hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (aux_sym_3583 n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (aux_sym_3583 n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← aeval_eq_of_poly_lem_52, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, aux_sym_2439⟩ := hadj
  have hq : aeval A q = M := aux_sym_2439
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← aeval_eq_of_poly_lem_52, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ aux_sym_9307 L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, h_step_31282⟩ := SetLike.not_le_iff_exists.mp hnot
  have h_step_54723 : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := h_step_31282
  obtain ⟨aux_sym_7933, h_step_24072, h_step_45230, hw0⟩ := aeval_ne_zero_of_i_sup_lem hD h_step_54723
  set aux_sym_6643 := aeval f (polyDef_95 f aux_sym_7933) w with h_step_42164
  have h_step_39766 : aux_sym_6643 ∈ I := aeval_mem_of_poly_submodule_lem I hIf _ w hwI
  have h_step_56106 : aux_sym_6643 ∈ f.eigenspace aux_sym_7933 := aeval_mem_of_i_sup_lem_2 hD aux_sym_7933 w
  obtain ⟨φ, hφ1, h_step_47217⟩ := linear_map_ne_lem aux_sym_7933 h_step_45230
  obtain ⟨h_step_7190, hNe⟩ := prod_lt_of_linear_map_finset_lem φ (finsetDef_371 f)
  set N := ∏ μ ∈ finsetDef_371 f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := aux_exists_lem_95 (K := K) h_step_7190
  have aux_sym_4691 : ζ ≠ 0 := hζ.ne_zero h_step_7190.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ finsetDef_371 f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have aux_sym_4427 : ∀ μ ν, μ ∈ finsetDef_371 f → ν ∈ finsetDef_371 f → μ + ν ∈ finsetDef_371 f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ aux_sym_4691]
  have h_step_49155 : ∀ μ ∈ finsetDef_371 f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_step_32241 : ∀ i : ℤ, ((i : K)) ∈ finsetDef_371 f → c i = 1 := by
    intro i hi
    have h_step_5317 : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [h_step_5317] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_step_42069 : c aux_sym_7933 ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply h_step_47217 k
    have h2 := he _ h_step_24072
    rw [hk] at h2
    push_cast at h2
    have aux_sym_6804 : (N : ℚ) ≠ 0 := by exact_mod_cast h_step_7190.ne'
    exact (mul_left_cancel₀ aux_sym_6804 h2).symm
  let p : K[X] := ∑ μ ∈ finsetDef_371 f, Polynomial.C (c μ) * polyDef_95 f μ
  have hp : ∀ μ ∈ finsetDef_371 f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [eval_eq_zero_lem_3 f hν hμ, mul_zero])
      (fun h => absurd hμ h), eval_eq_lem_101 f hμ, mul_one]
  set T : aux_sym_5046 n K := aeval M p with hT
  have h_step_52567 : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v aux_sym_6589
    rw [hT, aeval_eq_of_poly_lem_52]; exact aeval_eval_eq_of_poly_lem_6 aux_sym_6589 p
  have h_step_37502 : T ^ N = 1 := by
    refine aux_eq_lem_6140 fun v => ?_
    rw [Matrix.one_mulVec]
    refine of_i_sup_lem_2 hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v aux_sym_6589 => ?_) v
    rw [hT, ← map_pow, aeval_eq_of_poly_lem_52, aeval_eval_eq_of_poly_lem_6 aux_sym_6589, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (aux_mem_lem_944 aux_sym_6589 h0), h_step_49155 μ (aux_mem_lem_944 aux_sym_6589 h0), one_smul]
  have h_step_23958 : ∀ y v, T *ᵥ aux_sym_1028 L K y v = aux_sym_1028 L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine of_i_sup_lem_2 hD (P := fun y => ∀ v, T *ᵥ aux_sym_1028 L K y v = aux_sym_1028 L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [aux_eq_zero_lem_1887]) (fun a b ha hb v => by
        rw [aux_eq_lem_7385, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, aux_eq_lem_7385]) ?_ y
    intro μ y hy v
    refine of_i_sup_lem_2 hD (P := fun v => T *ᵥ aux_sym_1028 L K y v = aux_sym_1028 L K (T *ᵥ y) (T *ᵥ v))
      (by simp [aux_eq_zero_lem_2050]) (fun a b ha hb => by
        rw [aux_eq_lem_2522, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, aux_eq_lem_2522]) ?_ v
    intro ν v aux_sym_6589
    have h_step_42392 : aux_sym_1028 L K y v ∈ f.eigenspace (μ + ν) := by
      rw [aux_iff_lem_1396] at hy aux_sym_6589 ⊢
      exact aux_eq_lem_5054 L x y v μ ν hy aux_sym_6589
    rw [h_step_52567 _ _ h_step_42392, h_step_52567 _ _ hy, h_step_52567 _ _ aux_sym_6589, aux_eq_lem_7607, aux_eq_lem_2719, smul_smul]
    by_cases aux_sym_989 : aux_sym_1028 L K y v = 0
    · simp [aux_sym_989]
    have hy0 : y ≠ 0 := fun h => aux_sym_989 (by rw [h, aux_eq_zero_lem_1887])
    have aux_sym_10642 : v ≠ 0 := fun h => aux_sym_989 (by rw [h, aux_eq_zero_lem_2050])
    have hμ := aux_mem_lem_944 hy hy0
    have hν := aux_mem_lem_944 aux_sym_6589 aux_sym_10642
    have hμν := aux_mem_lem_944 h_step_42392 aux_sym_989
    rw [hp _ hμ, hp _ hν, hp _ hμν, aux_sym_4427 μ ν hμ hν hμν, mul_comm]
  have h_step_52691 : IsUnit T := IsUnit.of_pow_eq_one h_step_37502 h_step_7190.ne'
  have h_step_45301 : AuxNs120 L T := by
    refine ⟨h_step_52691, fun y => aux_eq_lem_6140 fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h_step_23958 y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v aux_sym_6589
    by_cases h1 : p.eval μ = 1
    · left; rw [h_step_52567 _ _ aux_sym_6589, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, h_step_52567 _ _ aux_sym_6589, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, h_step_45301, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, h_step_7190, h_step_37502⟩, ?_, ?_⟩
  · intro v aux_sym_6589
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) aux_sym_6589 (fun i v aux_sym_6589 => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := aux_sym_6589
    rw [h_step_52567 _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := aux_mem_lem_944 hv' h0
    rw [hp _ hi, h_step_32241 i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : aux_sym_6650 n K := sInf {V : aux_sym_6650 n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have h_step_6023 : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have h_step_45809 : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have h_step_1327 : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, aux_sym_1028 L K c' b ∈ J := by
      intro b hb
      let h_step_51544 : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K :=
        { toFun := fun c' => aux_sym_1028 L K c' b
          map_add' := fun _ _ => aux_eq_lem_7385 L _ _ _
          map_smul' := fun _ _ => aux_eq_lem_7607 L _ _ _ }
      let aux_sym_2733 : aux_sym_6650 n K := J ⊓ J.comap h_step_51544
      have h_step_16038 : J ≤ aux_sym_2733 := by
        refine sInf_le ⟨?_, fun v => ⟨h_step_45809 v, ?_⟩⟩
        · rintro a ⟨haJ, h_step_13424⟩ a' ⟨h_step_8731, h_step_29800⟩
          refine ⟨h_step_1327 a haJ a' h_step_8731, ?_⟩
          show aux_sym_1028 L K (aux_sym_1028 L K a a') b ∈ J
          rw [aux_eq_lem_6533]
          exact sub_mem (h_step_1327 a haJ _ h_step_29800) (h_step_1327 a' h_step_8731 _ h_step_13424)
        · show aux_sym_1028 L K (T *ᵥ v - v) b ∈ J
          rw [aux_eq_lem_820, ← hb, ← h_step_23958, hb]
          exact h_step_45809 _
      exact fun c' hc' => (h_step_16038 hc').2
    have aux_sym_3246 : ∀ z c', c' ∈ J → aux_sym_1028 L K c' z ∈ J := by
      intro z
      refine of_i_sup_lem_2 hD (P := fun z => ∀ c', c' ∈ J → aux_sym_1028 L K c' z ∈ J)
        (fun c' _ => by rw [aux_eq_zero_lem_2050]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [aux_eq_lem_2522]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact h_step_1327 c' hc' _ (h_step_45809 u)
    have h_step_25724 : aux_sym_9307 L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨aux_sym_3246 z c' hc'.1, ?_⟩
      have hz : z ∈ aux_sym_9307 L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have aux_sym_8036 : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨aux_sym_6643, ⟨?_, h_step_39766⟩, hw0⟩
      rcases hsplit aux_sym_7933 aux_sym_6643 h_step_56106 with h | ⟨u, hu⟩
      · exfalso
        rw [h_step_52567 _ _ h_step_56106, hp _ h_step_24072] at h
        have : (c aux_sym_7933 - 1) • aux_sym_6643 = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h_step_42069))
      · rw [hu]; exact h_step_45809 u
    exact le_trans (hI.2 ⟨aux_sym_8036, h_step_25724⟩ inf_le_right) (le_trans inf_le_left h_step_6023)
end h_step_12644

end aux_sym_6671.E7
