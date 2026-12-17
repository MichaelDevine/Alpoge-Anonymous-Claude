import Proofs.Matrix.MatrixTraceSubmodule32
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_eq_lem_6241 {R : Type} [CommRing R] {G : ℕ} (γ δ : aux_sym_5458 G) : auxDef_13176 R γ (aux_sym_2041 R δ - 1) = aux_sym_2041 R (γ * δ * γ⁻¹) - 1 := by
  rw [auxDef_13176, mul_sub, sub_mul, mul_one, aux_eq_lem_14832, aux_eq_lem_3513, aux_eq_lem_3513]
theorem aux_sym_8482 {R : Type} [CommRing R] {G : ℕ} {δ : aux_sym_5458 G} (h : (aux_sym_2041 R δ - 1) * (aux_sym_2041 R δ - 1) = 0) (y : AuxNs196 G R) :
    2 • ((aux_sym_2041 R δ - 1) * y - y * (aux_sym_2041 R δ - 1)) = auxDef_13176 R δ y - auxDef_13176 R δ⁻¹ y ∧ 2 • (auxDef_13176 R δ y - y) =
      2 • ((aux_sym_2041 R δ - 1) * y - y * (aux_sym_2041 R δ - 1)) + ((aux_sym_2041 R δ - 1) * ((aux_sym_2041 R δ - 1) * y - y * (aux_sym_2041 R δ - 1)) -
        ((aux_sym_2041 R δ - 1) * y - y * (aux_sym_2041 R δ - 1)) * (aux_sym_2041 R δ - 1)) := by
  have e : aux_sym_2041 R δ⁻¹ = 1 - (aux_sym_2041 R δ - 1) := by
    linear_combination (norm := noncomm_ring) aux_sym_2041 R δ⁻¹ * h - aux_eq_lem_7315 (R := R) δ * (aux_sym_2041 R δ - 1 - 1)
  rw [auxDef_13176, auxDef_13176, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem aux_sym_5236 {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem aux_eq_lem_9669 {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : aux_sym_5458 G) : aux_sym_3549 K (aux_sym_2041 ℚ δ - 1) = aux_sym_2041 K δ - 1 := by
  rw [eq_of_matrix_lem_234, matrix_eq_lem_314, aux_eq_lem_8148]

theorem submodule_mem_lem_22 {G : Type} [Group G] {π : Bool → G →* aux_sym_5458 g} {𝒯} (D : AuxStruct302 π 𝒯) (R : G)
    (h1 : ∀ γ, (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) * (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, aux_sym_2941 (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, aux_sym_9078.aux_sym_5787 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, auxDef_13176 ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨auxDef_13176 ℚ (π true γ), aux_eq_lem_16632 _⟩, aux_eq_lem_1680 _⟩ : AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((aux_eq_lem_6241 _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := aux_decl_596 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (aux_sym_8482 (h1 δ) b).1] at this
      exact aux_sym_5236 (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact aux_lem_26010
    | add x y _ _ a b => exact aux_lem_28626 a b
    | smul c x _ a => exact aux_lem_27820 c a
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := D.split true
    have aux_sym_5336 := aux_sym_619 (aux_sym_4713 𝒰) (fun γ => aux_mem_lem_2099 (st γ)) τ hτ _ (aux_sym_7332 hA)
    have aux_sym_5555 : Z * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * Z = 0 := submodule_mem_of_matrix_linear_map_lem (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := aux_sym_7014 (γ * R * γ⁻¹)
      have e' := aux_eq_lem_7315 (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * aux_sym_3549 ℝ _ - aux_sym_3549 ℝ _ * Z = 0
      rw [aux_eq_lem_9669]
      unfold auxDef_13176 at e
      generalize aux_sym_2041 ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize aux_sym_2041 ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert aux_sym_5336 using 1
    change _ * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * _ = _ * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * _
    linear_combination (norm := noncomm_ring) aux_sym_5555

theorem aux_sym_1766 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) {a s : aux_sym_3628 g} {𝒰 𝔥 : Lie g} {S : Set (AuxNs196 g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (aux_sym_2268 : aux_sym_9078.aux_sym_5787 𝒰 a) (aux_sym_1793 : aux_sym_9078.aux_sym_5787 𝒰 s)
    (aux_sym_6198 : ∀ x ∈ S, x ∈ (aux_sym_9078.aux_decl_364 a).normalizer) (aux_sym_9323 : ∀ x ∈ S, x ∈ (aux_sym_9078.aux_decl_364 s).normalizer) (aux_sym_6248 : aux_sym_822 s ∈ aux_sym_4713 (aux_sym_9078.aux_decl_364 a))
    (ha : aux_sym_9078.aux_sym_7570 𝔥 a) (hn : 𝔥 ≤ (aux_sym_9078.aux_decl_364 a).normalizer) : ∃ (ε : AuxNs196 g ℚ) (𝔨 : Lie g), AuxNs6840 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : AuxNs196 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (aux_sym_3102 ε) ∧ auxDef_7669 𝔨 ∧ aux_sym_3549 ℝ ε * aux_sym_822 s ∈ aux_sym_4713 𝔨 ∧ aux_sym_9078.aux_sym_179 𝔨 s ⊆ aux_sym_9078.aux_sym_179 (aux_sym_9078.aux_decl_364 s) s := by
  obtain ⟨ε, E⟩ := aux_decl_401 l1 aux_sym_2268
  have aux_sym_6263 : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have aux_sym_7881 : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (aux_sym_3490 g).2.2.2.2 a aux_sym_2268.1
  have as := ((aux_sym_3490 g).2.2.2.2 s aux_sym_1793.1).1
  have u1 : 𝒰 ≤ aux_sym_9078.aux_decl_364 a := aux_sym_7881 _ fun x hx => aux_lem_21033 l1 aux_sym_3490 aux_sym_10256 am (aux_sym_2268.2.1 x (aux_sym_6263 x hx)) (sq x hx) (aux_sym_6198 x hx)
  have aux_sym_8753 := aux_mem_lem_37 (U := aux_sym_9078.aux_decl_364 a) fun A hA => aux_iff_lem_2036.1 (lm _ (((aux_sym_3490 g).2.2.1 𝒰 _).2 aux_sym_2268.2.2) hA)
  have aux_sym_10939 := aux_mem_lem_37 (U := 𝔥) fun A hA => aux_iff_lem_2036.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : aux_sym_9078.aux_sym_7570 𝔥 s := ⟨aux_sym_1793.1, ha.2.1, aux_sym_7129 u4 aux_sym_6248⟩
  have aux_sym_7858 : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, aux_sym_7014, aux_sym_619, -⟩ := aux_sym_9828 l1 aux_sym_10256 (aux_lem_13982 am) (aux_sym_10939 (aux_sym_3549 ℝ A) (aux_sym_7332 hA))
    convert aux_sym_8753 _ aux_sym_7014 y hy using 1
    linear_combination (norm := noncomm_ring) (aux_sym_619 y (aux_sym_7129 u1 hy)).1
  have aux_sym_9789 : ∀ X ∈ aux_sym_4713 𝔥, aux_sym_3549 ℝ ε * X - X * aux_sym_3549 ℝ ε = 0 := aux_mem_lem_1350 (U := ⊥) fun A hA => by
    change aux_sym_3549 ℝ ε * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * aux_sym_3549 ℝ ε = 0
    rw [← aux_sym_9370, ← aux_sym_9370, aux_sym_7858 A hA, sub_self]
  let 𝔨 : Lie g := aux_decl_596 (· ∈ 𝔥.toSubmodule.map (aux_sym_3102 ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, aux_sym_10238 hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * aux_sym_7858 B hB * A - ε * aux_sym_7858 A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ aux_sym_4713 𝔥, aux_sym_3549 ℝ ε * X ∈ aux_sym_4713 𝔨 := mem_of_submodule_linear_map_lem_3 (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change aux_sym_3549 ℝ ε * aux_sym_3549 ℝ A ∈ _
    rw [← aux_sym_9370]; exact aux_sym_7332 (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : auxDef_7669 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold aux_sym_2941 at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * aux_sym_7858 A hA
  have aux_sym_2291 := aux_sym_9789 _ hs.2.2
  have sq' := ((l1 g).1 s aux_sym_1793.1).1
  have aux_sym_2375 : aux_sym_9078.aux_sym_5787 𝔨 s := ⟨aux_sym_1793.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((aux_lem_13982 hs).2.2 A hA) using 1
    change _ * aux_sym_3549 ℝ (ε * A) - aux_sym_3549 ℝ (ε * A) * _ = _ * (_ * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * _)
    rw [aux_sym_9370]
    linear_combination (norm := noncomm_ring) -(aux_sym_2291 * aux_sym_3549 ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), aux_lem_11776 (K := ℝ) ((aux_sym_9370 ε x).trans (E.unit _ (aux_sym_7332 hx)))⟩,
    aux_sym_7858, fun φ h => E.comm φ (aux_mem_lem_1350 fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((aux_sym_5791 g 𝔨 s aux_sym_2375).2.2.2.1 _ (aux_lem_13982 as)).1.2 fun Y ⟨aux_sym_2778, y2⟩ => ?_⟩
  · change aux_sym_3549 ℝ φ * aux_sym_3549 ℝ A - aux_sym_3549 ℝ A * aux_sym_3549 ℝ φ ∈ _
    rw [← aux_sym_9370, ← aux_sym_9370, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change aux_sym_822 s * Y + Y * aux_sym_822 s = 0 at y2
    refine aux_mem_lem_1053 sq' as.2.2 y2 (aux_mem_lem_37 (fun A hA => aux_iff_lem_2036.1 (aux_sym_7881 _ aux_sym_9323 hA)) Y (aux_sym_5236 ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (aux_sym_4713 𝔥).map (LinearMap.mulLeft ℝ (aux_sym_3549 ℝ ε)) := mem_of_submodule_linear_map_lem_3 LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, aux_sym_7332 hA, (aux_sym_9370 ε A).symm⟩) Y aux_sym_2778
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have aux_sym_9368 := add_mem x1 ((aux_sym_10256 g 𝔥 s (aux_lem_13982 hs)).1 X x1)
    have aux_sym_9616 : aux_sym_822 s * (X + aux_sym_822 s * X * aux_sym_822 s) + (X + aux_sym_822 s * X * aux_sym_822 s) * aux_sym_822 s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * aux_sym_822 s + aux_sym_822 s * X * sq'
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_9828 l1 aux_sym_10256 aux_sym_1793 (aux_sym_8753 _ (aux_mem_lem_1053 sq' aux_sym_6248 aux_sym_9616 (aux_sym_10939 _ aux_sym_9368 _ aux_sym_6248)))
    have aux_sym_6603 := E.kill _ z fun x hx => submodule_mem_of_matrix_linear_map_lem (LinearMap.mulRight ℝ z) ⊥ (fun x hx => aux_sym_2534 l1 aux_sym_3490 aux_sym_10256 aux_sym_1793 (aux_sym_2634 aux_sym_9616)
      (fun y hy => (aux_sym_619 y hy).1) (aux_sym_7332 (aux_sym_6263 x hx)) (by rw [← aux_sym_9370, sq x hx, matrix_eq_zero_lem_22])) x (hS.le hx)
    convert aux_sym_7014 using 1
    linear_combination (norm := noncomm_ring) E.unit _ aux_sym_7014 + aux_sym_6603 - aux_sym_2291 * X * aux_sym_822 s - y2 * aux_sym_822 s + aux_sym_3549 ℝ ε * X * sq'

end aux_sym_2832.aux_sym_7288.G
