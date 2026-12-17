module

public import Proofs.Polynomial.PolySubmoduleLinearMapMem
public import Proofs.Measure.MeasurePolyMatrixEq7
public import Proofs.Polynomial.PolyMatrixDetLt

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def aux_sym_240 (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (aux_sym_5331 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem aux_eq_lem_552 (e : ℕ) (x : Fin e → W) : aux_sym_240 K e x = ∑ i : Fin e, aux_sym_5331 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [aux_sym_240, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem sum_eq_of_poly_matrix_lem_2 {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    aux_sym_240 K e (aux_sym_47 W t x) = ∑ j, aux_sym_5331 (f j) ⊗ₜ x j := by
  simp only [aux_eq_lem_552, aux_sym_9294, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem eq_of_poly_lem_151 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    aux_sym_240 K e' (aux_sym_47 W (polyMatrixCoeffDef_3 q e e') x) = aux_sym_5331 q • aux_sym_240 K e x := by
  rw [sum_eq_of_poly_matrix_lem_2 (fun i : Fin e => q * X ^ (i : ℕ)) (polyMatrixCoeffDef_3 q e e') (fun _ _ => rfl) x
    fun j => .inl (AuxNs231.lt_of_poly_lem le_rfl (AuxNs231.poly_lt_lem_14 j.2) h), aux_eq_lem_552, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem sum_eq_lem_313 (c : K) (e : ℕ) (u : Fin e → W) :
    aux_sym_240 K e (aux_sym_47 W (matrixDef_277 (aux_sym_439 (c : OnePoint K)) e) u) = ∑ j : Fin e, aux_sym_5331 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine sum_eq_of_poly_matrix_lem_2 _ _ (fun r j => ?_) u fun j => .inl (AuxNs231.lt_of_poly_lem_9 (by simp [natDegree_pow]))
  simp [matrixDef_277, polyMatrixDef_9, aux_sym_439, sub_eq_add_neg]

theorem aux_lem_24255 (c : K) (e : ℕ) (x : Fin e → W) : AuxNs4091 c (aux_sym_240 K e x) (aux_sym_47 W (aux_sym_8762 (c, 1) e) x ()) := by
  rw [aux_eq_lem_552, aux_sym_9294]
  exact sum_mem_of_finset_lem_20 _ fun i _ => by simpa [aux_sym_8762] using eval_of_poly_lem_11 c (X ^ (i : ℕ)) (x i)

theorem eq_of_poly_submodule_lem {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (aux_sym_5331 q)⁻¹) • aux_sym_240 K e' y ∈ aux_decl_951 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, aux_sym_240 K e x = aux_sym_240 K e' y := by
  refine ⟨aux_sym_47 W (polyMatrixCoeffDef_3 (1 : K[X]) e' e) y, ?_⟩
  rw [sum_eq_of_poly_matrix_lem_2 (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (polyMatrixCoeffDef_3 1 e' e) (fun _ _ => by simp [polyMatrixCoeffDef_3]) y, aux_eq_lem_552]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp AuxNs231.poly_lt_lem_14 fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := aux_lem_6079 φ h
  rw [map_smul, aux_eq_lem_552, sum_eq_lem_158, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (poly_iff_lem_6 c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : aux_sym_3844.{0} K} {a : AuxStruct302 M}

def AuxNs5073 (a : AuxStruct302 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = aux_sym_240 K e y

theorem AuxNs5073.of_poly_lem_5 (h : a.AuxNs387) {w w'} (hw : AuxNs5073 a w) (hw' : AuxNs5073 a w') (q q' : K[X]) :
    AuxNs5073 a (aux_sym_5331 q • w + aux_sym_5331 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have aux_sym_7719 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (AuxNs231.le_of_poly_lem_45 h he ⟨y, hy, rfl⟩) (AuxNs231.le_of_poly_lem_45 h aux_sym_7719 ⟨y', hy', rfl⟩),
    by rw [map_add, eq_of_poly_lem_151 he, eq_of_poly_lem_151 aux_sym_7719]⟩

theorem AuxNs5073.of_submodule_lem_12 (h : a.aux_sym_305) {c : K} {w} (hw : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : AuxNs5073 a (aux_sym_3790 c • w)) : AuxNs5073 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, aux_sym_3790 c • u = aux_sym_3790 c • u' → u = u' := fun h =>
    smul_right_injective _ (aux_ne_zero_lem_234 c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, aux_eq_lem_552])⟩
  | succ e =>
    have h₀ : aux_sym_47 M.W (aux_sym_8762 (c, 1) (e + 1)) y () = 0 := (he ▸ aux_lem_24255 c _ y).aux_lem_392 (of_submodule_lem_35 hw)
    have hk : y ∈ (AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_8762 (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [aux_eq_lem_10214 (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, aux_sym_1805, eq_of_poly_lem_151 (Nat.add_le_add_left natDegree_linear_le e), ← aux_eq_lem_2693]
    simp [sub_eq_add_neg]

theorem AuxNs5073.aux_lem_287 [IsAlgClosed K] (h : a.aux_sym_305) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : AuxNs5073 a (aux_sym_5331 q • w)) :
    AuxNs5073 a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.of_poly_lem_5 h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, aux_eq_lem_2693, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.of_submodule_lem_12 h (mem_of_submodule_lem_105 (mem_of_poly_lem_28 c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.AuxNs387) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ AuxNs5073 a (aux_sym_5331 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.of_poly_lem_5 h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.of_poly_lem_5 h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← aux_eq_lem_8523 r]
    congr 1; ring

theorem aux_lem_17536 [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = aux_sym_240 K e y := by
  have hs : AuxStruct302.aux_sym_305 (M := M) fun _ => ⊤ := fun _ _ _ _ => AuxStruct26.Sub.eq_of_matrix_lem_10 _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [aux_eq_lem_552]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.aux_lem_287 hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def aux_sym_241 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem aux_iff_lem_2040 {A : M.Sub Unit} {x : M.W} : x ∈ aux_sym_241 A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem aux_lem_11169 {A B : M.Sub Unit} (h : A ≤ B) : aux_sym_241 A ≤ aux_sym_241 B := Submodule.comap_mono h
theorem aux_le_lem_9455 {A B : M.Sub Unit} (h : ∀ x ∈ aux_sym_241 A, x ∈ aux_sym_241 B) : A ≤ B := fun x hx => h (x ()) hx

theorem aux_lem_6036 [IsAlgClosed K] (𝔟 : AuxNs4727 M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : AuxNs4091 s w x) :
    x ∈ aux_sym_241 (𝔟.aux_sym_347 (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have aux_sym_6589 := eval_of_poly_lem_3 q' hx
  obtain ⟨e, y, hy, he⟩ := h.aux_lem_287 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact submodule_mem_lem_34 aux_sym_6589
  have hy' : aux_sym_47 M.W (aux_sym_8762 (s, 1) e) y () ∈ aux_sym_241 (𝔟.aux_sym_347 (s, 1)) :=
    aux_lem_11169 (le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at aux_sym_6589
  rw [← aux_sym_6589.aux_lem_392 (aux_lem_24255 s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end aux_sym_4249.aux_sym_1256.AuxNs5370
