import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom25
import Proofs.Finset.SubgroupFinsetCardLe3
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe30
import Proofs.Polynomial.PolyMatrixDet67
import Proofs.Matrix.MatrixSubgroupSubmonoidLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs2754
open aux_sym_6671 aux_sym_6671.AuxStruct23 Matrix MvPolynomial Set aux_sym_4729.B.aux_sym_7106 aux_sym_2281.B aux_sym_2281.AuxNs2912
variable {D : AuxStruct54} {Γ Γ' : Subgroup (aux_sym_5527 D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {γ t : aux_sym_5527 D.n} {y y' : aux_sym_3583 D.n ℝ}
  {V W : Set (aux_sym_3583 D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem aux_sym_1246 {f} (l : Γ' ≤ Γ) (z : AuxNs2025 D.L D.y₀ Γ k f) : AuxNs2025 D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem eval_of_mvpoly_complex_lem_6 (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    AuxNs2025 D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => aux_sym_7784) aux_sym_6420 fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := aux_sym_2407 (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (prod_lem_54 Finset.univ fun i => aux_lem_16094 (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem aux_lem_2824 (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (Θ i)) (c : mvpolyComplexCoeffDef_13 D.L D.y₀ Θ K δ V) : AuxNs200 D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), eval_of_mvpoly_complex_lem_6 h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (aux_sym_6412.aux_sym_215 P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (aux_sym_6412.aux_sym_215 P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem card_i_union_mem_of_finset_lem (fr : auxDef_9268) {ι : Type} (S : Finset ι) {f : ι → Set (aux_sym_3583 D.n ℝ)} (h : ∀ i ∈ S, AuxNs200 D.L D.y₀ Γ δ (f i)) :
    AuxNs200 D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, aux_sym_6124⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', aux_sym_2407 z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem mem_of_ring_hom_complex_lem_24 (c : mvpolyComplexCoeffDef_13 D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' aux_decl_194 D.L D.y₀ Θ {y} = aux_decl_194 D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : aux_sym_6671.F.aux_sym_3085)
include lv
theorem aux_eq_lem_4531 (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.aux_sym_5807 M) (g : γ ∈ Γ) (y : aux_sym_3583 D.n ℝ) :
    aux_decl_194 D.L D.y₀ Θ {aux_sym_47 γ y} = aux_decl_194 D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, aux_decl_194 D.L D.y₀ Θ {y} ⊆ aux_decl_194 D.L D.y₀ Θ {aux_sym_47 γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, aux_sym_192 γ B, complex_lem_254 (aux_decl_416 lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [aux_sym_3653])).antisymm (c γ g y)
theorem aux_sym_2804 : ∀ γ ∈ D.aux_sym_5807 1, ∀ β ∈ D.aux_sym_5807 M, γ * β * γ⁻¹ ∈ D.aux_sym_5807 M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨aux_decl_416 lv (mul_mem (mul_mem g (aux_mem_lem_1826 lv (aux_decl_416 lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem aux_le_lem_2805 (hg : subgroupDef_26 D 1 b) (aux_sym_9982 : AuxNs73 D.L D.y₀ Γ s) (g : γ ∈ D.aux_sym_5807 1) :
    ∃ t ∈ D.aux_sym_5807 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := aux_sym_9982.2
  obtain ⟨Q, _, o, aux_sym_9003, aux_sym_543, -, aux_sym_2337, -⟩ := B.aux_sym_6119.card_le_lem_244 (Λ := D.aux_sym_5807 1) fun γ g => t2 γ (aux_decl_416 lv g)
  have : Nonempty Q := ⟨(aux_sym_2337 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, aux_sym_1247, aux_sym_2187⟩ := AuxNs4685.list_prod_lt_of_subgroup_lem (Γ.subgroupOf (D.aux_sym_5807 1)) (aux_sym_543.trans_ne Fintype.card_ne_zero) {g | aux_sym_4990 b (g : aux_sym_5527 D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.aux_sym_5807 1 ∧ aux_sym_4990 b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.aux_sym_5807 1 => (⟨x, hy⟩ : D.aux_sym_5807 1) ∈ Submonoid.closure {g : D.aux_sym_5807 1 | aux_sym_4990 b (g : aux_sym_5527 D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.aux_sym_5807 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (AuxNs4685.prod_le_of_subgroup_list_lem l l1 i j).2.trans ?_, aux_sym_2187⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (aux_sym_1247.le.trans (aux_sym_543.trans_le (aux_sym_9003.trans t1)))
theorem submodule_lem_27 (g : t ∈ D.aux_sym_5807 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (aux_sym_3583 D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (aux_sym_7755 '' A))) (o : D.n * (a * ω) ≤ ω') :
    submoduleDef_86 D.L D.y₀ Γ ω' (aux_sym_1032 Γ (aux_sym_47 t '' aux_sym_108 D.L D.y₀ (Submodule.span ℚ (aux_sym_7755 '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (aux_sym_7755 '' _)) ∧ _ = aux_sym_1032 Γ (aux_sym_108 D.L D.y₀ (Submodule.span ℚ (aux_sym_7755 '' _)))
  rw [show aux_sym_7755 '' ((t.1 *ᵥ ·) '' A) = (aux_sym_7426 ℚ t).mulVecLin '' (aux_sym_7755 '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (aux_sym_7755 '' A) = U at h
  have e : aux_sym_4062 (aux_sym_7426 ℚ t) = aux_sym_7426 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ aux_sym_4713 (U.map (aux_sym_7426 ℚ t).mulVecLin) ↔ ∃ y ∈ aux_sym_4713 U, aux_sym_47 t y = x := fun x => by
    rw [L.aux_lem_7492, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨aux_sym_9938 lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_13218 (aux_decl_416 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (aux_sym_3653 t y)).mp (aux_sym_9938 lv (inv_mem g) u.1), v⟩, rfl⟩
end aux_sym_4729.AuxNs6148.AuxNs2754
