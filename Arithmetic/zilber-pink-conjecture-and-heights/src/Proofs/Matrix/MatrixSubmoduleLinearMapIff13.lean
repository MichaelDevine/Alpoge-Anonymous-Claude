import Proofs.Matrix.MatrixFinrankSubmodule17
import Proofs.Matrix.MatrixSubmoduleLinearMapEq67

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.U
open Matrix Module aux_sym_6671.L
variable {m : ℕ} {D G H : AuxStruct54} {y z : aux_sym_3583 D.n ℝ} {E : aux_sym_6424}

theorem linear_map_iff_lem_11 : D.aux_sym_1508 (D.aux_decl_364 z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := aux_lem_33201.1 (aux_iff_lem_1676.2 fun _ => And.right : z ∈ aux_sym_4713 (D.aux_decl_364 z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [aux_eq_lem_10312, a _ (h ψ) x c, neg_zero]
    have c : D.aux_decl_364 z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, aux_lem_33201.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem aux_sym_1870 {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : aux_sym_3583 n ℝ) = 0 := funext fun _ => φ.map_zero
theorem aux_decl_178 {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ aux_sym_8218 x = 0) {v} (a : ∀ i, aux_sym_4062 (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := aux_sym_10238 (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (aux_lem_33201.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (eq_of_matrix_linear_map_lem_13 φ _ _).symm.trans (by rw [a, aux_sym_1870]))
  have b := aux_eq_lem_12914 hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem aux_lem_22351 {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {α} (h : aux_sym_10518 L L' α) : aux_sym_10518 L L' (aux_sym_4062 α) := h.aux_decl_221 ℝ
theorem aux_lem_29586 {α z β z'} (a : aux_sym_10258 D G α z) (b : aux_sym_10258 G H β z') : aux_sym_10258 D H (β * α) (aux_sym_4062 β *ᵥ z + z') := by
  refine ⟨aux_sym_10518.mul a.lie b.lie, ⟨?_, linear_map_iff_lem_11.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    aux_decl_178 (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [aux_eq_lem_15563, ← Matrix.mul_assoc, aux_sym_5935, Matrix.add_mul, b.aux_sym_5619.1, add_zero, ← aux_lem_22351 b.lie, Matrix.mul_assoc, a.aux_sym_5619.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← aux_eq_lem_3564, ← eq_of_matrix_lem_481, mulVec_mulVec, b.aux_sym_5619.1, zero_mulVec, aux_sym_1870]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (aux_sym_4062 β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← eq_of_matrix_linear_map_lem_13]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, c, ← aux_sym_10518.aux_sym_1028 b.lie, linear_map_iff_lem_11.1 a.aux_sym_5619.2, linear_map_iff_lem_11.1 b.aux_sym_5619.2, aux_eq_lem_10312, c]
    simp
  · rw [aux_eq_lem_15563, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← eq_of_matrix_lem_481, aux_sym_5935, add_mulVec, mulVec_mulVec (aux_sym_8218 x) (ad G.L ℝ z), a.aux_sym_5619.1, zero_mulVec, add_zero, ← (aux_lem_22351 a.lie).aux_sym_1028] at this
theorem of_matrix_lem_348 (hc : Lie.aux_sym_8163) {α J} (h : aux_sym_10518 D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : aux_sym_4062 α *ᵥ J ∈ aux_sym_8060 G.L)
    (c : G.y₀ ∈ aux_sym_94 G.L (aux_sym_4062 α *ᵥ J)) : aux_sym_10258 D G α 0 := by
  refine ⟨h, ⟨by rw [aux_eq_zero_lem_1359, Matrix.zero_mul], linear_map_iff_lem_11.2 fun φ ψ => by rw [aux_sym_1870 ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((aux_lem_22351 h).aux_sym_3558 hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem linear_map_lem_5 {α} (h : aux_sym_10518 G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.aux_sym_1028 x y⟩

namespace aux_sym_9779
variable {F : Fin m → AuxStruct54} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : aux_sym_9779 D F ι π)
include d
theorem aux_decl_139 : ∑ j, aux_sym_4062 (ι j) * aux_sym_4062 (π j) = 1 := by
  simp only [← aux_eq_lem_15563]
  exact (sum_eq_of_matrix_lem_35 _).symm.trans (by rw [d.sum, aux_eq_lem_9661])
theorem aux_sym_297 (u : ∀ j, aux_sym_3583 (F j).n ℝ) (i) : aux_sym_4062 (π i) *ᵥ ∑ j, aux_sym_4062 (ι j) *ᵥ u j = u i :=
  sum_eq_lem_358 (fun j => ((d.aux_sym_10448 j).aux_decl_221 ℝ).one) (fun i j e => by rw [← eq_of_matrix_lem_643, d.aux_sym_4253 i j e, matrix_eq_zero_lem_18]) u i
theorem aux_sym_208 : y ∈ D.X ↔ ∀ j, aux_sym_4062 (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.aux_sym_10448 j).hom (d.aux_sym_3129 j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, aux_sym_4062 (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.aux_sym_3129 j).symm ▸ mem_connectedComponentIn (F j).mem, aux_lem_14623 d.aux_decl_139 D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact mem_of_matrix_sum_lem (fun j => (d.aux_sym_10448 j).aux_decl_221 ℝ) d.aux_decl_139 fun j =>
        (congrArg (· ∈ aux_sym_8060 (F j).L) (d.aux_sym_297 u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, aux_lem_14623 d.aux_decl_139 y⟩⟩
theorem aux_sym_229 {B : Fin m → AuxStruct54} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, aux_sym_3583 (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ aux_sym_8218 x = 0)
    (a : ∀ j, aux_sym_10258 (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ aux_sym_10258 G D γ (∑ j, aux_sym_4062 (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact sum_eq_lem_358 (fun j => (d.aux_sym_10448 j).one) d.aux_sym_4253 _ i
  refine ⟨_, g, ?_⟩
  have e := d.aux_sym_297 z
  generalize ∑ j, aux_sym_4062 (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => eq_of_matrix_sum_lem d.sum fun j => ?_, ⟨eq_of_matrix_sum_lem d.aux_decl_139 fun j => ?_, linear_map_iff_lem_11.2 fun φ ψ => eq_of_sum_lem_25 d.sum fun j => ?_⟩,
    fun y u => d.aux_sym_208.2 fun j => ?_, fun x u y v => aux_decl_178 v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.aux_sym_10448 j).aux_sym_3763, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact aux_sym_10518.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, aux_lem_22351 (d.aux_sym_10448 j).aux_sym_3763, e, Matrix.mul_assoc, ← aux_eq_lem_15563, g, aux_eq_lem_15563, ← Matrix.mul_assoc, (a j).aux_sym_5619.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.aux_sym_10448 j).aux_sym_3763.aux_sym_1028, ← eq_of_matrix_linear_map_lem_13, ← eq_of_matrix_linear_map_lem_13, e, linear_map_iff_lem_11.1 (a j).aux_sym_5619.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← aux_eq_lem_15563, g, aux_eq_lem_15563, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(aux_lem_22351 (h j).1).aux_sym_1028, eq_of_matrix_lem_481]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem aux_sym_198 {U₀} {V : ∀ j, aux_sym_5898 (F j).n} (s : D.Sub U₀) (f : ∀ j, AuxNs781 (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    AuxNs781 D U₀ := ⟨s, fun x _ => by
  rw [← aux_lem_14623 d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.aux_sym_10448 j).aux_sym_3763, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.aux_sym_10448 j).aux_sym_5436,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.aux_sym_3590 E) (h : ∀ j, ∃ p : AuxStruct28 (F j) E, p.AuxNs366) : ∃ p : AuxStruct28 D E, p.AuxNs366 := by
  choose p hp using h
  choose Q aux_sym_1323 aux_sym_1492 using fun a : Σ j, Fin (p j).m => aux_lem_410 (J' := D.y₀) ((p a.1).P a.2) (d.aux_sym_10448 a.1).aux_sym_2211
    (by rw [← d.aux_sym_3129]; exact (((d.aux_sym_10448 a.1).aux_decl_221 ℝ).aux_sym_5436 _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.aux_sym_10448 a.1).aux_decl_221 ℂ).aux_decl_151 (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.aux_sym_5619 (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine aux_iff_lem_1823.2 ?_
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.aux_sym_10448 j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.aux_sym_10448 i).aux_decl_151, aux_iff_lem_1823.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v aux_sym_6589, mulVec_zero]
    · rw [mulVec_mulVec u, d.aux_sym_4253 j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← aux_lem_14623 d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [aux_sym_1323]
    exact ((p _).aux_sym_7902 _).imp_left (aux_sym_1492 _)
  · simp only [aux_sym_1323]
    exact hp _ _
end aux_sym_9779

theorem aux_sym_10405 : auxDef_13684 := fun m F => by
  obtain ⟨D, ι, π, d⟩ := aux_exists_lem_358 F
  have p := sum_eq_lem_358 (fun j => (d.aux_sym_10448 j).one) d.aux_sym_4253
  refine ⟨D, ι, fun j x => ⟨(d.aux_sym_10448 j).aux_sym_2211 x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, aux_lem_14623 d.sum x⟩⟩,
    fun y => d.aux_sym_208.trans (by simp only [d.aux_sym_297]), fun E => d.pre⟩
  · rw [(d.aux_sym_10448 j).inc, Matrix.mul_assoc, d.aux_sym_4253 j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem aux_sym_8093 {B : Fin m → AuxStruct54} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.aux_sym_3590 E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ aux_sym_8218 x = 0)
    (a : ∀ j, ∃ F α, aux_sym_10258 (B j) F α 0 ∧ AuxNs781 F (LinearMap.range α.mulVecLin) ∧ ∃ p : AuxStruct28 F E, p.AuxNs366) :
    ∃ D α, aux_sym_10258 G D α 0 ∧ AuxNs781 D (LinearMap.range α.mulVecLin) ∧ ∃ p : AuxStruct28 D E, p.AuxNs366 := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := aux_exists_lem_358 F
  obtain ⟨γ, g, l⟩ := d.aux_sym_229 h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.aux_sym_198 (linear_map_lem_5 l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end aux_sym_6671.Top.U
