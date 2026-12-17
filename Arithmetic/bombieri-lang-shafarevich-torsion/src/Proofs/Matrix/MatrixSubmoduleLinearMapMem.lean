import Proofs.Matrix.MatrixDetTraceEq7
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem mem_of_submodule_linear_map_lem_3 {𝔩 : Lie g} (f : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ) (U : Submodule ℝ (AuxNs196 g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ aux_sym_4713 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem aux_mem_lem_1350 {𝔩 : Lie g} {x : AuxNs196 g ℝ} {U : Submodule ℝ (AuxNs196 g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ aux_sym_4713 𝔩, x * Y - Y * x ∈ U := mem_of_submodule_linear_map_lem_3 (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem aux_mem_lem_2099 {α : aux_sym_5458 g} {𝔩 h_step_24355 : Lie g} (h : ∀ A ∈ 𝔩, auxDef_13176 ℚ α A ∈ h_step_24355) : ∀ Y ∈ aux_sym_4713 𝔩, auxDef_13176 ℝ α Y ∈ aux_sym_4713 h_step_24355 :=
  mem_of_submodule_linear_map_lem_3 (LinearMap.mulRight ℝ (aux_sym_2041 ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (aux_sym_2041 ℝ α)) _ fun A hA => by
    have := aux_sym_7332 (h A hA)
    have e : ∀ β : aux_sym_5458 g, toR (aux_sym_2041 ℚ β) = aux_sym_2041 ℝ β := fun β => aux_eq_lem_6066 β.1
    rwa [auxDef_13176, aux_eq_lem_4133, aux_eq_lem_4133, e, e] at this
theorem aux_lem_4959 {R : Type} [CommRing R] {x y : AuxNs196 g R} (h : aux_sym_2941 x) (k : aux_sym_2941 y) : aux_sym_2941 (x * y - y * x) := by
  simp only [aux_sym_2941, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem aux_sym_211 {𝔫 K : Lie g} {x : AuxNs196 g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem aux_sym_216 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_6849 : aux_sym_11004) {G : Type} [Group G] {ρ : Bool → G →* aux_sym_5458 g} {𝒯}
    (F : AuxStruct302 ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : aux_sym_822 (s false) ∈ aux_sym_4713 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ aux_sym_4713 𝔫 ↔ aux_sym_2941 Y ∧ ∀ γ, auxDef_13176 ℝ (ρ false γ) Y ∈ aux_sym_4713 𝔪) ∧ ∀ t ∈ 𝒯, aux_sym_5787 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ aux_sym_4713 𝔩 ↔ auxDef_13176 ℝ (ρ false γ) Y ∈ aux_sym_4713 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (aux_sym_6849 g _ ((aux_sym_1247 g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨aux_mem_lem_2099 (fun A hA => (aux_iff_lem_2104 h _).2 (by rwa [aux_eq_lem_3584])) Y, fun hY => ?_⟩⟩
    have := aux_mem_lem_2099 (fun A hA => (aux_iff_lem_2104 h A).1 hA) _ hY
    rwa [aux_eq_lem_3584] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (aux_sym_3490 g).2.1
  have mem : ∀ Y, Y ∈ aux_sym_4713 (sInf (insert 𝔰 (Set.range f))) ↔ aux_sym_2941 Y ∧ ∀ γ, auxDef_13176 ℝ (ρ false γ) Y ∈ aux_sym_4713 𝔪 := fun Y => by
    rw [(aux_sym_3490 g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ aux_sym_4713 𝔫, auxDef_13176 ℝ (ρ false γ) x ∈ aux_sym_4713 𝔫 := fun γ x hx =>
    (mem _).2 ⟨aux_lem_31153 _ _ ((mem x).1 hx).1, fun δ => by rw [← aux_sym_2938, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ aux_sym_4713 𝔫, x ∈ aux_sym_4713 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, aux_sym_10022] at this
  have e : ∀ x, Z * x - x * Z = (aux_sym_822 (s false) * x - x * aux_sym_822 (s false)) -
      ((aux_sym_822 (s false) - Z) * x - x * (aux_sym_822 (s false) - Z)) := fun x => by noncomm_ring
  have hx := aux_sym_7332 hA
  have aux_sym_5944 : Z * toR A - toR A * Z ∈ aux_sym_4713 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact aux_lem_8923 (aux_lem_4959 ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (aux_sym_619 _ st s hs _ hx)).1,
    fun γ => by
    rw [aux_eq_lem_9542, aux_eq_lem_8543, aux_eq_lem_8543, aux_sym_7014, e]
    exact sub_mem (((aux_sym_2187 g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (aux_sym_619 _ st s hs _ (st γ _ hx)))⟩
  convert add_mem aux_sym_5944 (aux_sym_619 _ st t ht _ hx) using 1
  noncomm_ring

theorem aux_lem_7836 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (aux_sym_407 : auxDef_9569) :
    auxDef_11421 := fun g => by
  obtain ⟨c, aux_sym_407⟩ := aux_sym_407 g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 h_step_36266 N F s hs τ hτ ha ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, aux_sym_9307⟩ := aux_sym_216 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_6849 F 𝔥.normalizer hs (aux_sym_7129 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := (aux_sym_5655 g 𝔫 _).1 (aux_sym_9307 s hs)
  have pf := ((aux_sym_5655 g 𝔨 _).2 aux_sym_5555).2.1
  have aux_sym_5952 := ((l1 g).1 _ hn.1).1
  have aux_sym_5420 : ∀ Y, Y ∈ aux_sym_19 (s false) ↔ aux_sym_822 (s false) * Y + Y * aux_sym_822 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ aux_decl_364 (s false) := aux_sym_5555.2 _ fun Y ⟨aux_sym_2778, y2⟩ => by
    have h_step_28263 := ((mem Y).1 (aux_sym_7129 aux_sym_5336 aux_sym_2778)).2 1
    rw [map_one, aux_sym_10022] at h_step_28263
    have aux_sym_9215 := aux_mem_lem_1350 (((aux_sym_3490 g).2.2.1 𝔥 Y).1 h_step_28263) _ ha.1.2.2
    have h_step_20990 := aux_mem_lem_1350 (x := aux_sym_822 (s false)) (U := aux_sym_4713 (aux_decl_364 (s false))) (fun A hA => by
      have := aux_mem_lem_1350 (x := toR A) (U := aux_sym_4713 (aux_decl_364 (s false))) (fun B hB => by
        have := aux_sym_7332 (ha.2 A hA B hB)
        rwa [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ aux_sym_9215
    have h_step_31393 := (aux_sym_5420 Y).1 y2
    refine ((aux_sym_4713 (aux_decl_364 (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_step_20990 using 1
    linear_combination (norm := noncomm_ring) aux_sym_5952 * Y + 3 * Y * aux_sym_5952 - 2 * h_step_31393 * aux_sym_822 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (aux_sym_9088 g _).2.1 h_step_36266 ha'.1
  have aux_sym_1112 : 𝔨 ≤ h_step_36266 := m1.trans (((aux_sym_3490 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have aux_sym_9946 : aux_decl_364 (τ false) ≤ 𝔫.normalizer :=
    ((aux_sym_3490 g).2.2.2.2 _ ha'.1.1).2 _ (((aux_sym_3490 g).2.2.1 𝔫 _).2 (aux_sym_9307 τ hτ).2.2)
  obtain ⟨N', n1, aux_sym_6544⟩ := aux_sym_407 h_step_36266 𝔨 _ N hn aux_sym_5555.1 aux_sym_1112 (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (aux_sym_211 pf (fun a h => aux_sym_9236 (aux_sym_211 pf (fun a h => aux_sym_9946 (ha'.2 y hy a (aux_sym_1112 h))) aux_sym_5336 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => aux_sym_9616 ?_, aux_sym_5555, m1, aux_sym_6544, by exact_mod_cast n1⟩
  have := (((aux_sym_5791 g 𝔫 _ (aux_sym_9307 s hs)).2.2.2.1 𝔨 aux_sym_5555.1).1.1 aux_sym_3657.symm.subset)
    ⟨aux_mem_lem_1350 (aux_sym_9307 s hs).2.2 x ((mem x).2 ⟨x1, aux_sym_9368⟩), (aux_sym_5420 _).2 (by linear_combination (norm := noncomm_ring) aux_sym_5952 * x - x * aux_sym_5952)⟩
  have z := mem_of_submodule_linear_map_lem_3 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem aux_lem_5131 : auxDef_1234 := fun l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 _ aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849 aux_sym_407 => aux_lem_7836 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849 aux_sym_407

end aux_sym_9078.aux_sym_6091.G
