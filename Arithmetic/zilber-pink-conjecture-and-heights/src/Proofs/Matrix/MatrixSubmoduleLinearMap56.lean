import Proofs.Matrix.MatrixSubmoduleLinearMapIff7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1203
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_6270 Function
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323)
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_9938)
variable {D : AuxStruct54} {m : ℕ} {E : Fin m → AuxStruct54} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, aux_sym_3583 (E j).n ℝ} {y : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n} {g : ∀ j, aux_sym_5527 (E j).n} {N d : ℕ}
variable (ι) in
def aux_sym_3475 (x : ∀ j, aux_sym_3583 (E j).n ℝ) : aux_sym_3583 D.n ℝ := ∑ j, aux_sym_4062 (ι j) *ᵥ x j
variable (D E π ι) in
structure AuxNs399 : Prop where
  s : ∀ j, auxDef_194 (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = aux_sym_4062 (π j) *ᵥ D.y₀
namespace AuxNs399
variable (c : AuxNs399 D E π ι)
include c
theorem o' (j) : aux_sym_4062 (π j) * aux_sym_4062 (ι j) = 1 := by rw [← aux_eq_lem_15563, c.o, aux_eq_lem_4667]
theorem z' (i j) (e : i ≠ j) : aux_sym_4062 (π i) * aux_sym_4062 (ι j) = 0 := by rw [← aux_eq_lem_15563, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem aux_sym_5409 (i) : aux_sym_4062 (π i) *ᵥ aux_sym_3475 ι x = x i := sum_eq_lem_537 (π := fun j => aux_sym_4062 (π j)) (ι := fun j => aux_sym_4062 (ι j)) c.o' c.z' x i
theorem aux_sym_9366 (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← eq_of_matrix_linear_map_lem_13]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem aux_sym_5555 (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, aux_sym_8244⟩ : ∃ G : aux_sym_5898 D.n, D.y₀ ∈ aux_sym_4713 G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : aux_sym_2962.AuxNs4467.aux_decl_187 D ≤ aux_sym_4713 (sInf {U | ∀ y ∈ D.X, y ∈ aux_sym_4713 U}) := Submodule.span_le.2 fun y m => aux_iff_lem_1676.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ aux_sym_4713 V) → sInf {U | ∀ y ∈ D.X, y ∈ aux_sym_4713 U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span aux_sym_4150), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      comap_iff_of_matrix_lem.2 (by rw [← aux_eq_lem_11692]; exact a (aux_sym_2962.AuxNs4467.aux_decl_323 _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => aux_lem_33201.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.aux_sym_9366 t φ)) m)⟩
  have aux_sym_5336 : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← aux_sym_8244 _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← aux_sym_6373 ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      aux_sym_6373 ((c.h j).1 x).symm]
  have aux_sym_4208 : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have aux_sym_2279 : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (aux_sym_6373 ((c.h j).1 _).symm v).symm.trans (by rw [aux_sym_4208]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ aux_sym_4713 (G.map (π j).mulVecLin) := by rw [aux_lem_7492, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (aux_lem_31391 (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have aux_sym_1028 : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [aux_sym_5336 _ v m fun i e => by rw [aux_sym_2279 i e, aux_eq_zero_lem_1359, zero_mulVec], aux_sym_4208] at this
  have aux_sym_5862 : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => aux_sym_1028 u w).elim (fun e => by
    rw [aux_eq_zero_lem_300 (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (aux_sym_1028 v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_5336 x _ (aux_sym_5862 v) fun i e => by rw [aux_sym_2279 i e, mulVec_zero], aux_sym_4208])
theorem aux_sym_1630 (j x) : ad D.L ℝ x * aux_sym_4062 (ι j) = aux_sym_4062 (ι j) * ad (E j).L ℝ (aux_sym_4062 (π j) *ᵥ x) :=
  (aux_lem_31391 (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (aux_sym_4062 (ι j)) ∘ₗ aux_sym_5248 D.L ℝ)
    (mulLinearMap ℝ (aux_sym_4062 (ι j)) ∘ₗ aux_sym_5248 (E j).L ℝ ∘ₗ (aux_sym_4062 (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * aux_sym_4062 (ι j) = aux_sym_4062 (ι j) * ad (E j).L ℝ (aux_sym_4062 (π j) *ᵥ _) by rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, c.aux_sym_5555]) aux_lem_29828
theorem aux_sym (hy : y ∈ D.X) (j) : aux_sym_9407 (E j) D (aux_sym_4062 (ι j)) (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y) 1 := by
  have aux_sym_4208 : ∀ v, aux_sym_4062 (π j) *ᵥ aux_sym_4062 (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (aux_sym_4062 (ι j) *ᵥ x) * aux_sym_4062 (ι j) = aux_sym_4062 (ι j) * ad (E j).L ℝ x := fun x => by rw [c.aux_sym_1630, aux_sym_4208]
  have b : ad D.L ℝ (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y) * aux_sym_4062 (ι j) = 0 := by rw [c.aux_sym_1630, mulVec_sub, aux_sym_4208, sub_self, aux_eq_zero_lem_1359, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (aux_sym_4062 (π j)).mulVec) aux_sym_4208, aux_lem_10768 fun u v => by
    rw [one_smul, trace_eq_lem_82, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, aux_sym_3657 (c.aux_sym_1630 j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_4062 (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((aux_decl_187 (E j)).2.2.2.2 _ (aux_sym_41 (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (aux_sym_4062 (ι j) *ᵥ v)) * aux_sym_4062 (ι j) = aux_sym_4062 (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    exp_mem_of_subalgebra_lem (AuxNs1221 (aux_sym_4062 (ι j))) (A := ad D.L ℝ (aux_sym_4062 (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (aux_sym_4062 (ι j) *ᵥ v) *ᵥ (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y) = 0 := by
    rw [aux_eq_lem_10312, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := exp_mem_of_subalgebra_lem (AuxNs1221 (replicateCol (Fin 1) (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y))) (A := ad D.L ℝ (aux_sym_4062 (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (aux_sym_4062 (ι j) *ᵥ v)) *ᵥ (y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y) = y - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← aux_sym_6373 e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (aux_sym_2952 (exp_mem_lem_11 _)).2 y hy
theorem aux_lem_8821 (j t) : aux_sym_3475 ι (update x j t) = aux_sym_4062 (ι j) *ᵥ t + (aux_sym_3475 ι x - aux_sym_4062 (ι j) *ᵥ aux_sym_4062 (π j) *ᵥ aux_sym_3475 ι x) := by
  rw [c.aux_sym_5409, aux_sym_3475, aux_sym_3475, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem aux_sym_8069 (h : ∀ j, x j ∈ (E j).X) : aux_sym_3475 ι x ∈ D.X := aux_sym_294 (P := fun u => aux_sym_3475 ι u ∈ D.X) (x₀ := fun j => aux_sym_4062 (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ aux_sym_4150)).mpr aux_sym_4150) fun y j m => (congrArg (· ∈ D.X) (c.aux_lem_8821 j _)).mpr ((c.aux_sym m j).mem _ (h j))
theorem aux_eq_lem_6100 (a : auxDef_4889 D.L D.y₀ γ) (r : ∀ j, aux_sym_3395 (g j) * π j = π j * aux_sym_3395 γ) (hy : y ∈ D.X) :
    aux_sym_47 γ y = aux_sym_3475 ι fun j => aux_sym_47 (g j) (aux_sym_4062 (π j) *ᵥ y) :=
  (c.p _ (aux_sym_9938 a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (aux_eq_lem_11243 (r j) y).symm)
theorem prod_eq_lem_130 (r : ∀ j, aux_sym_3395 (g j) * π j = π j * aux_sym_3395 γ) (hy : y ∈ D.X) :
    D.aux_sym_9256 (aux_sym_364 D γ) y = ∏ j, (E j).aux_sym_9256 (aux_sym_364 (E j) (g j)) (aux_sym_4062 (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).aux_sym_68 (E j).y₀ * (aux_sym_4062 (π j)).map ofReal = (aux_sym_4062 (π j)).map ofReal * D.aux_sym_68 D.y₀ := fun j => by
    rw [c.b j]; exact aux_sym_7039 (c.h j) _
  have t : D.aux_sym_68 D.y₀ = D.aux_sym_905 D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.aux_sym_905 D.y₀)) := by
    rw [AuxStruct54.aux_sym_68, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.aux_sym_905 D.y₀)) = T at t
  refine det_prod_eq_of_matrix_lem (π := fun j => (aux_sym_4062 (π j)).map ofReal) (ι := fun j => (aux_sym_4062 (ι j)).map ofReal) (Y := D.aux_sym_905 D.y₀)
    (T := T * (aux_sym_364 D γ * D.e2 (D.co D.y₀ y) * D.aux_sym_68 D.y₀) - T)
    (fun j => (aux_eq_lem_11993 _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (aux_eq_lem_11993 _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => aux_eq_lem_3490 (aux_lem_7356 (aux_lem_7356 (aux_lem_7356 (pl j) (aux_eq_lem_9971 (r j))) (by rw [c.b j, aux_sym_8282 (c.h j) aux_sym_4150 hy]; exact aux_sym_5187 (c.h j) _)) (pl j))
      (aux_eq_lem_11273 aux_eq_lem_14783 (pl j))) (by rw [mul_sub, ← mul_assoc (D.aux_sym_905 _), ← t]; noncomm_ring) ?_
  simp only [AuxStruct54.aux_sym_905, complex_eq_lem_106, ← aux_eq_lem_11993]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [aux_sym_3657 (c.aux_sym_1630 j), aux_eq_lem_124 (c.h j)]).trans ((sum_eq_of_finset_lem_161 _ _).symm.trans (congrArg _ (c.p _ aux_sym_4150)))
theorem aux_lem_4350 : ∑ j, aux_decl_190 (E j) ≤ aux_decl_190 D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (sum_le_of_matrix_lem_29 (π := fun j => aux_sym_4062 (π j)) (ι := fun j => aux_sym_4062 (ι j))
    c.o' c.z' fun j => (c.aux_sym_1630 j _).trans (by rw [← c.b j])))
theorem aux_sym_2600 : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (aux_sym_6529.AuxNs5161.aux_eq_lem_9672 (c.s j)).elim fun _ e => by omega).trans
    (c.aux_lem_4350.trans aux_sym_6529.AuxNs5161.aux_le_lem_2449)
theorem aux_lem_4294 (h : ∀ j, (E j).aux_sym_3590 (x j)) : D.aux_sym_3590 (aux_sym_3475 ι x) := (aux_iff_lem_443 (c.aux_sym_8069 fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.aux_sym_9366 (c.aux_sym_8069 fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [aux_sym_6373 (c.aux_sym_5555 j _), ← eq_of_matrix_linear_map_lem_13, ← eq_of_matrix_linear_map_lem_13, c.aux_sym_5409, (aux_iff_lem_443 (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem aux_sym_9054 (t : 3 ∣ N) (h : γ ∈ D.aux_sym_5807 (N * (d * d))) (j) : ∃ g ∈ (E j).aux_sym_5807 N, aux_sym_3395 g * π j = π j * aux_sym_3395 γ :=
  (aux_decl_821 (c.o j) (fun x => by rw [c.aux_sym_5555, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := aux_sym_41 (c.h j) (aux_sym_9938 a (c.aux_sym_8069 (aux_sym_2698 (X := fun i => (E i).X) (fun i => aux_sym_4150) hx)))
    rwa [show aux_sym_4062 (π j) *ᵥ aux_sym_47 γ _ = _ from (aux_sym_6373 (show aux_sym_4062 A * aux_sym_4062 (π j) = aux_sym_4062 (π j) * aux_sym_7426 ℝ γ by
      rw [← aux_sym_6386, ← aux_eq_lem_15563, ← aux_eq_lem_15563, e]) _).symm, c.aux_sym_5409, update_self] at this) h
    (aux_sym_6529.AuxNs2140.aux_eq_lem_8355 (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.aux_sym_5555, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).aux_sym_5807 (N * (d * d))) : ∃ γ ∈ D.aux_sym_5807 N, ∀ j, aux_sym_3395 (g j) * π j = π j * aux_sym_3395 γ := by
  have k : ∀ g : ∀ j, aux_sym_5527 (E j).n, (∀ j, g j ∈ (E j).aux_sym_5807 (N * (d * d))) → ∃ A, (∀ j, aux_sym_3395 (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, aux_sym_3395 (g i) * π i = π i * (1 + ∑ j, ι j * ((aux_sym_3395 (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, sum_eq_lem_358 c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (aux_sym_1492 c.o c.z _ _).trans (mul_one _), ⟨fun x => eq_of_matrix_lem_833 (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← aux_lem_7356 (l i) ((c.h i).1 x).symm, ← aux_lem_7356 ((c.h i).1 _).symm (l i), ← aux_sym_6373 (l i)]
      exact congrArg (· * π i) (aux_eq_lem_13218 (la (h i)) _)
    · rw [← mul_assoc, aux_sym_1492 c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.aux_sym_5555, Matrix.mul_assoc (ι _)]
      rw [aux_sym_1492 c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, aux_sym_5935, sum_eq_of_finset_lem_161]
      simp only [← mulVec_mulVec, fun j => aux_sym_3657 (c.aux_sym_5555 j)]
      rw [aux_sym_1492 c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((aux_sym_3395 (g j) - 1) * π j)) = aux_sym_4062 (ι j) * ((aux_sym_7426 ℝ (g j) - 1) * aux_sym_4062 (π j)) := fun j =>
        (aux_eq_lem_15563 _ _).trans (by
          rw [aux_eq_lem_15563, show aux_sym_4062 (aux_sym_3395 (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (aux_sym_6386 _) aux_eq_lem_4667)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.aux_sym_8069 fun j => aux_sym_9938 (la (h j)) (aux_sym_41 (c.h j) hy)
    choose t e using fun j => eq_of_matrix_subring_lem (hd' j) (hd j) (aux_sym_8451 (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, aux_sym_838, aux_sym_2364⟩ := k g h
  obtain ⟨A', r1, r2, aux_sym_1252, aux_sym_8663⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := aux_eq_lem_7178 (eq_of_matrix_lem_833 (π := π) (ι := ι) (fun i => by rw [← aux_lem_7356 (p1 i) (r1 i), (aux_sym_529 _).1, aux_eq_lem_14783])
    (by rw [← mul_assoc, p2, r2, mul_one])) aux_sym_838 aux_sym_1252 aux_sym_2364 aux_sym_8663
  exact ⟨γ, u, p1⟩
theorem aux_decl_559 (d0 : 0 < d) {Γ B} (l : AuxNs5727 D Γ B) (j) : ∃ Γ', AuxNs5727 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, aux_sym_3395 (update (fun i => (1 : aux_sym_5527 (E i).n)) j a i) * π i = π i * aux_sym_3395 γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, aux_sym_5527 (E j).n × aux_sym_5527 D.n →* aux_sym_5527 D.n × aux_sym_5527 (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : aux_sym_5527 (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => aux_sym_5527 (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (aux_sym_5527 (E j).n × aux_sym_5527 D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, aux_sym_3395 (update (fun i => (1 : aux_sym_5527 (E i).n)) j a i) * π i = π i * aux_sym_3395 γ :=
    ⟨⨅ i, (aux_sym_6157 (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).aux_sym_5807 (3 * (d * d)), ∃ γ ∈ D.aux_sym_5807 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : aux_sym_5527 (E i).n)) fun i (a : aux_sym_5527 (E i).n) => a ∈ (E i).aux_sym_5807 (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := aux_sym_204 t l.2.1.ne'
  exact ⟨_, aux_lem_27154 (fun _ m => (aux_sym_1259.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (aux_sym_1259.1 m).2⟩
omit hd hd' in
theorem aux_sym_686 (cn : auxDef_10560) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : auxDef_4889 D.L D.y₀ γ)
    (r : ∀ i, aux_sym_3395 (update (fun i => (1 : aux_sym_5527 (E i).n)) j a i) * π i = π i * aux_sym_3395 γ) :
    aux_sym_3475 ι (update x j (aux_sym_47 a t)) = aux_sym_47 γ (aux_sym_3475 ι (update x j t)) ∧
      (E j).aux_sym_9256 (aux_sym_364 (E j) a) t = D.aux_sym_9256 (aux_sym_364 D γ) (aux_sym_3475 ι (update x j t)) := by
  have v := c.aux_sym_8069 (aux_sym_2698 (X := fun i => (E i).X) hx ht)
  rw [c.aux_eq_lem_6100 u r v, c.prod_eq_lem_130 r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show aux_sym_364 (E i) 1 = 1 from aux_eq_lem_9070]; exact aux_sym_10665.P.aux_eq_lem_13875 cn (aux_sym_41 (c.h i) v)) (by simp)]
  simp only [c.aux_sym_5409, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, aux_sym_10665.P.aux_sym_324]
theorem aux_sym_120 (cn : auxDef_10560) (aux_sym_6806 : aux_sym_8323) (d0 : 0 < d) {Γ B} (l : AuxNs5727 D Γ B) (j) : ∃ Γ', AuxNs5727 (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ AuxNs1597 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (aux_sym_3475 ι (update x j t))) ∈ AuxNs1597 (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.aux_decl_559 hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (aux_sym_10665.P.aux_sym_9876 ((c.aux_sym (c.aux_sym_8069 hx) j).aux_sym_4913 aux_sym_6806 F.1) fun t _ => congrArg f (c.aux_lem_8821 j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.aux_sym_686 cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.aux_sym_8069 (aux_sym_2698 (X := fun i => (E i).X) hx ht))
end AuxNs399
end aux_sym_4729.aux_sym_6445.AuxNs1203
