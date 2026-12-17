import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs5875.AuxNs3580
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.Lie aux_sym_6671.LT aux_sym_6671.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : AuxStruct54} {L' : MatrixSumStruct m} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} {J' : aux_sym_3583 m ℝ}

theorem aux_sym_8522 {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (aux_sym_3583 D.n ℝ)} (aux_sym_5652 : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ aux_sym_8060 L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' aux_sym_94 L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ aux_sym_8060 D.L → u ∈ aux_sym_8060 L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [aux_sym_5935, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have aux_sym_4936 : D.X = aux_sym_4184 D.L y '' aux_sym_3452 D.L y := (connectedComponentIn_eq h).trans (aux_lem_2630 h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (aux_lem_2630 h').1.le a
    obtain ⟨Y, -, d, -⟩ := exp_eq_zero_lem_11 h' c
    refine ⟨?_, l ((aux_sym_5652 _).2 ⟨aux_sym_4184 L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := exp_eq_lem_94 (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [aux_eq_lem_10312, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← exp_eq_of_matrix_lem_4 (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_mem_lem_9 (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ aux_sym_3452 D.L y ∩ V, Φ *ᵥ (ψ (aux_sym_4184 D.L y c - y) + J') + (y - Φ *ᵥ J') = aux_sym_4184 D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (aux_sym_5652 _).1 ((iff_of_submodule_lem_19 h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := aux_sym_4936.le a
  have i := b y m _ (l (b y m _ ((iff_of_submodule_lem_19 h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : aux_sym_2332 D.L y *ᵥ c' = -c' := d.1
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((convex_lem_10.inter V.convex).isPreconnected.image (fun c => ψ (aux_sym_4184 D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((continuous_lem_189 i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(aux_lem_11511 h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (aux_sym_4936.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (aux_lem_11511 h₀).2]
theorem aux_mem_lem_985 : ∀ x ∈ aux_sym_4713 U, ∀ x' ∈ aux_sym_4713 U, ad D.L ℝ x *ᵥ x' ∈ aux_sym_4713 (D.aux_sym_1508 U) :=
  mem_of_submodule_lem_51 fun x a x' b => aux_sym_7515 (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem aux_sym_2353 (h : D.Sub U) : Lie.Sub D.L (aux_sym_13 U) := fun x a w b => (Submodule.span_le (p := (aux_sym_13 U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (aux_sym_13 U).comap (B D.L (aux_sym_135 (aux_sym_8218 u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (aux_sym_135 (aux_sym_8218 u)) (aux_sym_135 (aux_sym_8218 v)) ∈ aux_sym_13 U by rw [← aux_eq_lem_7569, aux_eq_lem_7051]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.aux_sym_7570 U y)
include h
theorem aux_sym_10098 : D.aux_sym_1508 U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem aux_lem_29533 : D.aux_sym_5787 (D.aux_sym_1508 U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, aux_sym_10098 h a, x', aux_sym_10098 h b, rfl⟩,
  fun _ a => aux_mem_lem_985 y h.2.2 _ (aux_sym_7515 (aux_sym_10098 h a))⟩
theorem aux_mem_lem_2443 {u} (m : u ∈ aux_sym_4713 U) : ∃ b ∈ aux_sym_4713 (D.aux_sym_1508 U), u - b ∈ aux_sym_4713 (U ⊓ D.aux_sym_5619 U) := by
  obtain ⟨b, i, j⟩ := eq_zero_of_submodule_lem_9 _ (aux_eq_zero_lem_1310 (aux_lem_29533 h)) u
  have k := sub_mem m (aux_sym_2070.2 (aux_sym_10098 h) i)
  exact ⟨b, i, aux_eq_lem_7561.ge ⟨k, aux_iff_lem_1689.2 fun x a => aux_eq_zero_lem_1310 (aux_lem_4423 h) _ (aux_lem_13239 h.2.1 x a _ k) fun x' a' => by
    rw [aux_eq_lem_8861, j _ (aux_mem_lem_985 x a x' a'), neg_zero]⟩⟩
theorem aux_eq_zero_lem_425 {w} (m : w ∈ aux_sym_4713 (D.aux_sym_1508 U)) (c : ∀ x ∈ aux_sym_4713 (D.aux_sym_1508 U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ aux_sym_4713 U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := aux_mem_lem_2443 h a
    rw [aux_eq_lem_10312, ← sub_add_cancel u b, mulVec_add, c b i, aux_iff_lem_1689.1 (aux_eq_lem_7561.le j).2 w (aux_sym_2070.2 (aux_sym_10098 h) m), add_zero, neg_zero]
  refine aux_eq_zero_lem_1310 (aux_lem_29533 h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((aux_lem_31391 (W := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← aux_eq_lem_7051, ← neg_eq_zero, ← aux_eq_lem_8861, k _ (aux_sym_7515 a), zero_dotProduct]
  | zero => exact (show aux_sym_8218 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact aux_eq_lem_16176 _ _ ▸ add_mem a b
  | smul t v _ a => exact (show aux_sym_8218 (t • v) = (t : ℝ) • aux_sym_8218 v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end AuxNs5875.AuxNs3580
