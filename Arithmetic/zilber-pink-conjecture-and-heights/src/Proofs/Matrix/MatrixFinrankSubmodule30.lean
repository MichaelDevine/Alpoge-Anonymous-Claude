import Proofs.Matrix.MatrixDetSubmodule40

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U.AuxStruct134
open aux_sym_9078 Matrix aux_sym_3620.U.AuxNs4059 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

theorem up (aux_sym_3490 : aux_sym_1764) (aux_sym_2344 : aux_sym_5162) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) : AuxStruct134 := by
  intro g j 𝔩 τ₀ p hn hp
  have hs : ∀ i, p i ∈ aux_sym_5808 g := fun i => (hp i).1
  have n₁ : ∀ i, aux_sym_5787 𝔩 (p i) := fun i => ((aux_sym_5791 g 𝔩 τ₀ hn).2.1 _ (hp i)).1
  have ad : ∀ i, aux_sym_7570 (aux_decl_364 (p i)) (p i) := fun i => ((aux_sym_3490 g).2.2.2.2 _ (hs i)).1
  have nm : ∀ i, ∀ A ∈ aux_decl_364 (p i), ∀ B ∈ 𝔩, A * B - B * A ∈ 𝔩 := fun i A hA => (𝔩.mem_normalizer_iff A).1
    (((aux_sym_3490 g).2.2.2.2 _ (hs i)).2 _ (((aux_sym_3490 g).2.2.1 𝔩 _).2 (n₁ i).2.2) hA)
  let 𝔥 : Lie (j * g) :=
    { carrier := φ ℚ '' {A | (∀ i, A i ∈ aux_decl_364 (p i)) ∧ ∀ i k, A i - A k ∈ 𝔩}
      add_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        exact ⟨A + B, ⟨fun i => add_mem (a.1 i) (b.1 i), fun i k => by
          rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem (a.2 i k) (b.2 i k)⟩, map_add _ _ _⟩
      zero_mem' := ⟨0, ⟨fun _ => zero_mem _, fun _ _ => by simp⟩, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨A, a, rfl⟩
        exact ⟨c • A, ⟨fun i => (aux_decl_364 (p i)).smul_mem c (a.1 i), fun i k => by
          rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact 𝔩.smul_mem c (a.2 i k)⟩, map_smul _ _ _⟩
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨A * B - B * A, ⟨fun i => (aux_decl_364 (p i)).lie_mem (a.1 i) (b.1 i), fun i k => ?_⟩, by
          rw [map_sub, map_mul, map_mul]; rfl⟩
        convert sub_mem (nm k _ (a.1 k) _ (b.2 i k)) (nm i _ (b.1 i) _ (a.2 i k)) using 1
        simp only [Pi.sub_apply, Pi.mul_apply]
        noncomm_ring }
  have key : ∀ Y : Fin j → AuxNs196 g ℝ, φ ℝ Y ∈ aux_sym_4713 𝔥 ↔ (∀ i, Y i ∈ aux_sym_4713 (aux_decl_364 (p i))) ∧ ∀ i k, Y i - Y k ∈ aux_sym_4713 𝔩 := fun Y => by
    have : ∀ l : ℝ →ₗ[ℚ] ℚ, (φ ℝ Y).map l ∈ 𝔥 ↔ (∀ i, (Y i).map l ∈ aux_decl_364 (p i)) ∧ ∀ i k, (Y i - Y k).map l ∈ 𝔩 := fun l => by
      rw [aux_lem_20922 _ _ (map_zero l)]
      simp only [Matrix.map_sub _ (map_sub l)]
      exact (aux_injective_lem_321 _).mem_set_image
    simp only [aux_lem_33201, this]
    exact ⟨fun h => ⟨fun i l => (h l).1 i, fun i k l => (h l).2 i k⟩, fun h l => ⟨fun i => h.1 i l, fun i k => h.2 i k l⟩⟩
  have le : aux_decl_364 (aux_sym_3452 p) ≤ 𝔥 := sInf_le (show aux_sym_822 (aux_sym_3452 p) ∈ aux_sym_4713 𝔥 by
    rw [aux_eq_lem_10365 hs, key]
    exact ⟨fun i => (ad i).2.2, fun i k => by simpa using sub_mem (hp i).2 (hp k).2⟩)
  let T := (aux_sym_4713 𝔥 ⊓ aux_sym_19 (aux_sym_3452 p)).comap (φ ℝ).toLinearMap
  have h₁ : finrank ℝ ↥(aux_sym_4713 (aux_decl_364 (aux_sym_3452 p)) ⊓ aux_sym_19 (aux_sym_3452 p)) ≤ finrank ℝ T := by
    refine (Submodule.finrank_mono fun X hX => ?_).trans (T.finrank_map_le (φ ℝ).toLinearMap)
    obtain ⟨Y, rfl⟩ : X ∈ LinearMap.range (φ ℝ).toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨A, -, rfl⟩, rfl⟩; exact ⟨_, (aux_sym_10113 A).symm⟩) (aux_sym_7129 le hX.1)
    exact ⟨Y, ⟨aux_sym_7129 le hX.1, hX.2⟩, rfl⟩
  have inf : ∀ i Y, Y ∈ aux_sym_4713 𝔩 → Y ∈ aux_sym_4713 (aux_decl_364 (p i)) → Y ∈ aux_sym_4713 (𝔩 ⊓ aux_decl_364 (p i)) := fun i Y a b =>
    (aux_lem_33201 _ _).2 fun l => ⟨(aux_lem_33201 _ _).1 a l, (aux_lem_33201 _ _).1 b l⟩
  have h₂ : ∀ i, finrank ℝ ↥(aux_sym_4713 (𝔩 ⊓ aux_decl_364 (p i)) ⊓ aux_sym_19 (p i)) ≤
      2 * finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (aux_decl_364 (p i)) (p i)) := fun i => by
    obtain ⟨-, -, a, b⟩ := (aux_sym_2344 g _ (hs i)).2.2.2 (𝔩 ⊓ aux_decl_364 (p i)) ⟨hs i, fun A hA => hn.2.1 A hA.1, fun A hA =>
      inf i _ ((n₁ i).2.2 A hA.1) (((aux_sym_9088 g _).2.1 _ (ad i)).1.2.2 A hA.2)⟩
    have m : ∀ 𝔪, 𝔩 ⊓ aux_decl_364 (p i) ≤ 𝔪 → slice (𝔩 ⊓ aux_decl_364 (p i)) (p i) ≤ slice 𝔪 (p i) := fun 𝔪 h =>
      Submodule.span_mono fun s hs => ⟨hs.1, Submodule.span_mono (Set.image_mono h) hs.2⟩
    rw [b, ← a]
    exact Nat.mul_le_mul_left 2 (Submodule.finrank_mono (le_inf (m _ inf_le_left) (m _ inf_le_right)))
  have h₃ : finrank ℝ T ≤ 4 * g ^ 2 + ∑ i, finrank ℝ ↥(aux_sym_4713 (𝔩 ⊓ aux_decl_364 (p i)) ⊓ aux_sym_19 (p i)) := by
    rcases j with _ | j
    · exact finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
    let π : T →ₗ[ℝ] AuxNs196 g ℝ := (LinearMap.proj 0).comp T.subtype
    rw [← π.finrank_range_add_finrank_ker, ← finrank_pi_fintype]
    refine Nat.add_le_add ((Submodule.finrank_le _).trans_eq (by simp [finrank_matrix]; ring))
      (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => LinearMap.codRestrict _
        ((LinearMap.proj i).comp (T.subtype.comp (LinearMap.ker π).subtype)) fun Y => ?_) fun Y Z h =>
          Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))))
    obtain ⟨a, b⟩ := (key _).1 Y.1.2.1
    have := b i 0
    rw [show Y.1.1 0 = 0 from Y.2, sub_zero] at this
    exact ⟨inf i _ this (a i), (aux_iff_lem_1886 hs _).1 Y.1.2.2 i⟩
  have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₂ i
  rw [← Finset.mul_sum] at h₄
  unfold sd aux_sym_5355
  omega
theorem aux_lem_30840 (aux_sym_3490 : aux_sym_1764) (aux_sym_2344 : aux_sym_5162) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) : auxDef_7695 := fun _ => up aux_sym_3490 aux_sym_2344 aux_sym_5791 aux_sym_9088

end aux_sym_3620.U.AuxStruct134
