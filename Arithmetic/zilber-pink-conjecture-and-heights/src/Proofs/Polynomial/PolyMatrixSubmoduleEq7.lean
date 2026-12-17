module
public import Proofs.Polynomial.PolySubmoduleLinearMapMem3
public import Proofs.Measure.MeasurePolySubmoduleLe
public import Proofs.Polynomial.PolyMatrixDetLt5

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem eq_of_poly_lem_279 (c : K) (p : K[X]) : c • aux_sym_5331 p = aux_sym_5331 (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem sum_lem_34 {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • aux_sym_5331 (X ^ (r : ℕ)) = aux_sym_5331 f := by
  rw [sum_fin (fun i a => a • aux_sym_5331 (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [eq_of_poly_lem_279, smul_X_eq_monomial, ← map_sum]
  exact congrArg aux_sym_5331 (sum_monomial_eq f)
variable (K) in
def aux_sym_240 (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (aux_sym_5331 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem aux_eq_lem_552 (e : ℕ) (x : Fin e → W) : aux_sym_240 K e x = ∑ i : Fin e, aux_sym_5331 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [aux_sym_240]

theorem sum_eq_of_poly_matrix_lem_2 {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    aux_sym_240 K e (aux_sym_47 W t x) = ∑ j, aux_sym_5331 (f j) ⊗ₜ x j := by
  simp only [aux_eq_lem_552, aux_sym_9294, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, sum_lem_34 hd]
  · simp [h0]

theorem eq_of_poly_lem_151 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    aux_sym_240 K e' (aux_sym_47 W (polyMatrixCoeffDef_3 q e e') x) = aux_sym_5331 q • aux_sym_240 K e x := by
  rw [sum_eq_of_poly_matrix_lem_2 (fun j : Fin e => q * X ^ (j : ℕ)) (polyMatrixCoeffDef_3 q e e') (fun _ _ => rfl) x
    fun j => Or.inl (AuxNs231.lt_of_poly_lem le_rfl (AuxNs231.poly_lt_lem_14 j.2) h), aux_eq_lem_552, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem sum_eq_lem_313 (c : K) (e : ℕ) (u : Fin e → W) :
    aux_sym_240 K e (aux_sym_47 W (matrixDef_277 (aux_sym_439 (c : OnePoint K)) e) u) = ∑ j : Fin e, aux_sym_5331 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  sum_eq_of_poly_matrix_lem_2 _ _ (fun r j => by simp [matrixDef_277, aux_sym_439, polyMatrixDef_9, sub_eq_add_neg]) u
    fun j => Or.inl (AuxNs231.lt_of_poly_lem_9 (by simp))

theorem aux_lem_24255 (c : K) (e : ℕ) (x : Fin e → W) : AuxNs4091 c (aux_sym_240 K e x) (aux_sym_47 W (aux_sym_8762 (c, 1) e) x ()) := by
  rw [aux_eq_lem_552, aux_sym_9294]
  exact sum_mem_of_finset_lem_20 _ fun i _ => by simpa [aux_sym_8762] using eval_of_poly_lem_11 c (X ^ (i : ℕ)) (x i)

theorem eq_of_poly_submodule_lem {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (aux_sym_5331 q)⁻¹) • aux_sym_240 K e' y ∈ aux_decl_951 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, aux_sym_240 K e x = aux_sym_240 K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := aux_lem_6079 φ h
    rw [LinearMap.map_smul, aux_eq_lem_552, sum_eq_lem_158, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      poly_iff_lem_6 c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨aux_sym_47 W (aux_sym_10033.trunc K e e') y, ?_⟩
  rw [sum_eq_of_poly_matrix_lem_2 (fun j : Fin e' => X ^ (j : ℕ)) (aux_sym_10033.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp AuxNs231.poly_lt_lem_14 (hy j), aux_eq_lem_552]
end Module

variable {M : aux_sym_3844.{0} K} {a : AuxStruct302 M}

def AuxNs5073 (a : AuxStruct302 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = aux_sym_240 K e y

theorem AuxNs5073.of_poly_lem_5 (h : a.AuxNs387) {w w'} (hw : AuxNs5073 a w) (hw' : AuxNs5073 a w') (q q' : K[X]) :
    AuxNs5073 a (aux_sym_5331 q • w + aux_sym_5331 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (AuxNs231.le_of_poly_lem_45 h h1 (Submodule.mem_map_of_mem hy))
    (AuxNs231.le_of_poly_lem_45 h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, eq_of_poly_lem_151 h1, eq_of_poly_lem_151 h2]

theorem AuxNs5073.of_submodule_lem_12 (h : a.aux_sym_305) {c : K} {w} (hw : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : AuxNs5073 a (aux_sym_3790 c • w)) : AuxNs5073 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : aux_sym_47 M.W (aux_sym_8762 (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ of_submodule_lem_35 hw).aux_lem_392 (aux_lem_24255 c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (aux_ne_zero_lem_234 c) ?_⟩
    simp [he, aux_eq_lem_552]
  | succ e =>
    have hk : y ∈ (AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_8762 (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [aux_eq_lem_10214 (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (aux_ne_zero_lem_234 c) ?_
      show aux_sym_3790 c • w = aux_sym_3790 c • aux_sym_240 K e z
      rw [he, ← hz, aux_sym_1805, eq_of_poly_lem_151 (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        aux_eq_lem_2693]

theorem AuxNs5073.aux_lem_287 [IsAlgClosed K] (h : a.aux_sym_305) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : AuxNs5073 a (aux_sym_5331 q • w)) :
    AuxNs5073 a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← eq_of_poly_lem_279, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (AuxNs5073.of_submodule_lem_12 h (mem_of_submodule_lem_105 (mem_of_poly_lem_28 c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← aux_eq_lem_2693, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem AuxNs5073.of_poly_submodule_lem_4 (h : a.aux_sym_305) {c : K} {w} (hw : w ∈ aux_decl_951 (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : AuxNs5073 a (aux_sym_5331 ((X - C c) ^ k * q) • w)) : AuxNs5073 a (aux_sym_5331 q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (AuxNs5073.of_submodule_lem_12 h (mem_of_submodule_lem_105 (mem_of_poly_lem_28 c _) hw) ?_)
    rwa [smul_smul, ← aux_eq_lem_2693, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.AuxNs387) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ AuxNs5073 a (aux_sym_5331 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [aux_eq_lem_552]⟩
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
  have hc : ∀ u, u ∈ clear (AuxNs4727.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (AuxNs4727.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [AuxNs4727.aux_eq_lem_15885]; exact Submodule.mem_top, by simp [aux_eq_lem_552]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu aux_sym_6589 => exact add_mem hu aux_sym_6589
  obtain ⟨q, hq, hI⟩ := hc w
  exact (AuxNs5073.aux_lem_287 (AuxNs4727.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def aux_sym_241 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem aux_iff_lem_2040 {A : M.Sub Unit} {x : M.W} : x ∈ aux_sym_241 A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem aux_lem_11169 {A B : M.Sub Unit} (h : A ≤ B) : aux_sym_241 A ≤ aux_sym_241 B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem aux_le_lem_9455 {A B : M.Sub Unit} (h : ∀ x ∈ aux_sym_241 A, x ∈ aux_sym_241 B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => aux_iff_lem_2040.1 (h (y ()) (aux_iff_lem_2040.2 hy))

theorem aux_lem_6036 [IsAlgClosed K] (𝔟 : AuxNs4727 M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : AuxNs4091 s w x) :
    x ∈ aux_sym_241 (𝔟.aux_sym_347 (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := AuxNs5073.of_poly_submodule_lem_4 𝔟.sat (submodule_mem_lem_34 hx) q₀ _ (hq₀ ▸ hI)
  have aux_sym_6589 := (he ▸ eval_of_poly_lem_3 q₀ hx).aux_lem_392 (aux_lem_24255 s e y)
  refine aux_lem_11169 (le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 (s, 1) e)) e)
    (aux_iff_lem_2040.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← aux_sym_6589, smul_smul, inv_mul_cancel₀ hs, one_smul]

end aux_sym_4249.aux_sym_1256.AuxNs5370
