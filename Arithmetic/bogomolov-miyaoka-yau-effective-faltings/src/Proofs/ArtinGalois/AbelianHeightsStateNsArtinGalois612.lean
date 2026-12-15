import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open IntermediateField MvPolynomial Module

theorem artin_galois_prop_lem_612 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M M' : IntermediateField K Ω} (h : M ≤ M') {f : Ω} (hf : IsAlgebraic M f) :
    IsAlgebraic M' f := by
  rw [isAlgebraic_iff_isIntegral] at hf ⊢
  exact IsIntegral.map_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id Ω)
    (RingHom.ext fun _ => rfl) hf

theorem artin_galois_prop_lem_218 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X Y f : Ω}
    (hY : IsAlgebraic K⟮X⟯ Y) (hf : IsAlgebraic K⟮Y⟯ f) : IsAlgebraic K⟮X⟯ f := by
  let F' : IntermediateField K⟮X⟯ Ω := K⟮X⟯⟮Y⟯
  have : Algebra.IsAlgebraic K⟮X⟯ F' := isAlgebraic_adjoin_simple hY.isIntegral
  have h1 : IsAlgebraic (F'.restrictScalars K) f :=
    artin_galois_prop_lem_612 (M' := F'.restrictScalars K)
      (adjoin_simple_le_iff.mpr (by rw [mem_restrictScalars]; exact mem_adjoin_simple_self _ Y)) hf
  have h2 : IsAlgebraic F' f := by
    rw [isAlgebraic_iff_isIntegral] at h1 ⊢
    exact IsIntegral.map_of_comp_eq
      { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl } (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) h1
  exact h2.restrictScalars K⟮X⟯

theorem artin_galois_eq_lem_9280 {A B E L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field E]
    [Field L] [Algebra E L] {t : A →+* E} {ρ : B →+* L} (h : CoreArithmeticNs18 t ρ) {r : ℕ}
    {b : Fin r → B} (hb : Algebra.adjoin A (Set.range b) = ⊤) :
    adjoin E (Set.range fun i => ρ (b i)) = ⊤ := by
  rw [eq_top_iff, ← h.2, adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Algebra.adjoin A (Set.range b) := hb ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact subset_adjoin E _ ⟨i, rfl⟩
  | algebraMap a =>
    have := RingHom.congr_fun h.1 a
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem artin_galois_prop_lem_2346 {E L : Type} [Field E] [Field L] [Algebra E L]
    (hL : Algebra.Transcendental E L) {a : L} (h : FiniteDimensional E⟮a⟯ L) :
    Transcendental E a := by
  intro ha
  have := isAlgebraic_adjoin_simple ha.isIntegral
  have : Algebra.IsAlgebraic E⟮a⟯ L := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.trans E E⟮a⟯ L
  exact (Algebra.transcendental_iff_not_isAlgebraic.mp hL) this

theorem artin_galois_exists_lem_158 : IsCoreArithmeticEqPred2160 := by
  intro _ h_step_hyp_8452 h_step_hyp_56674 h_step_hyp_106 h_step_hyp_56208 core_arithmetic_eq_lem_21646 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc A B _ _ _ u w N n t ρ z G
    h_le_hyp_9538 hD hk
  classical
  have hj : ∀ k, ∃ j, Transcendental (E k) (z j k) := fun k =>
    (h_step_hyp_56208 (E k) (L k) n (fun i => z i k) (G k)).1 (hk k).2.2.2 (hk k).1
  choose j h_step_hyp_17044 using hj
  obtain ⟨x, h_step_hyp_6264⟩ : ∃ x : ∀ k, L k, ∀ k, x k = z (j k) k := ⟨_, fun _ => rfl⟩
  have hxt : ∀ k, Transcendental (E k) (x k) := fun k => by rw [h_step_hyp_6264]; exact h_step_hyp_17044 k
  have hxd : ∀ k, FiniteDimensional (E k)⟮x k⟯ (L k) ∧ finrank (E k)⟮x k⟯ (L k) ≤ n := by
    intro k
    rw [h_step_hyp_6264]
    exact ((h_step_hyp_56208 (E k) (L k) n (fun i => z i k) (G k)).2 (j k) (h_step_hyp_17044 k)).2 (hk k).2.2.2
  have hud : ∀ k, FiniteDimensional (E k)⟮ρ k u⟯ (L k) ∧ finrank (E k)⟮ρ k u⟯ (L k) ≤ N :=
    fun k => hD (E k) (L k) (t k) (ρ k) (hk k).2.1 (hk k).2.2.1
  have hut : ∀ k, Transcendental (E k) (ρ k u) := fun k => artin_galois_prop_lem_2346 (hk k).1 (hud k).1
  obtain ⟨j₀, prop_fld_236⟩ : ∃ j₀ : Fin 2, ∀ᶠ k in (𝒰 : Filter ℕ), j k = j₀ := by
    by_cases h0 : ∀ᶠ k in (𝒰 : Filter ℕ), j k = 0
    · exact ⟨0, h0⟩
    · refine ⟨1, (Ultrafilter.eventually_not.mpr h0).mono fun k core_arithmetic_exists_lem_758 => ?_⟩
      revert core_arithmetic_exists_lem_758
      generalize j k = a
      fin_cases a <;> simp
  have hxz : ℓ x = ℓ (z j₀) := by
    rw [← sub_eq_zero, ← map_sub, hℓ.2]
    exact prop_fld_236.mono fun k core_arithmetic_exists_lem_758 => by simp [h_step_hyp_6264, core_arithmetic_exists_lem_758]
  have h_step_hyp_11428 : Transcendental K (ℓ fun k => ρ k u) :=
    (h_step_hyp_56674 𝒰 E L K Ω e ℓ he hℓ hc (fun k => ρ k u) hut).1
  have h_tendsto_hyp_104 : Transcendental K (ℓ x) := (h_step_hyp_56674 𝒰 E L K Ω e ℓ he hℓ hc x hxt).1
  have h_step_hyp_16802 : Transcendental K (ℓ (z j₀)) := hxz ▸ h_tendsto_hyp_104
  have hrel : ∀ k, ∃ G' : MvPolynomial (Fin 2) (E k), G' ≠ 0 ∧
      G'.totalDegree ≤ 2 * max n N ∧ aeval ![ρ k u, x k] G' = 0 := fun k =>
    core_arithmetic_eq_lem_21646 (E k) (L k) (max n N) ![ρ k u, x k] (by
      intro i
      fin_cases i
      · exact ⟨hut k, (hud k).1, (hud k).2.trans (le_max_right _ _)⟩
      · exact ⟨hxt k, (hxd k).1, (hxd k).2.trans (le_max_left _ _)⟩)
  choose G' hG' using hrel
  obtain ⟨H, h_ne_zero_hyp_280, -, -, h_step_hyp_24646⟩ := h_step_hyp_8452 𝒰 E L K Ω e ℓ he hℓ hc (2 * max n N) G'
    (fun k => ⟨(hG' k).1, (hG' k).2.1⟩)
  let submoduleDef_176 : Fin 2 → ∀ k, L k := ![fun k => ρ k u, x]
  have h_step_hyp_1122 : aeval (fun i => ℓ (submoduleDef_176 i)) H = 0 := by
    rw [h_step_hyp_24646 submoduleDef_176, ← map_zero ℓ]
    congr 1
    funext k
    have : (fun i => submoduleDef_176 i k) = ![ρ k u, x k] := by funext i; fin_cases i <;> rfl
    rw [this]
    exact (hG' k).2.2
  have hXY : IsAlgebraic K⟮ℓ x⟯ (ℓ fun k => ρ k u) :=
    ((h_step_hyp_56208 K Ω (2 * max n N) (fun i => ℓ (submoduleDef_176 i)) H).2 1 h_tendsto_hyp_104).1 h_ne_zero_hyp_280 h_step_hyp_1122 0
  have hYX : IsAlgebraic K⟮ℓ fun k => ρ k u⟯ (ℓ x) :=
    ((h_step_hyp_56208 K Ω (2 * max n N) (fun i => ℓ (submoduleDef_176 i)) H).2 0 h_step_hyp_11428).1 h_ne_zero_hyp_280 h_step_hyp_1122 1
  obtain ⟨H2, h_step_hyp_38476, -, -, h_step_hyp_53044⟩ := h_step_hyp_8452 𝒰 E L K Ω e ℓ he hℓ hc n G
    (fun k => ⟨(hk k).2.2.2.2.1, (hk k).2.2.2.2.2.2⟩)
  have h_step_hyp_6894 : aeval (fun i => ℓ (z i)) H2 = 0 := by
    rw [h_step_hyp_53044 z, ← map_zero ℓ]
    congr 1
    funext k
    exact (hk k).2.2.2.2.2.1
  have h_mem_hyp_4100 : ∀ i, IsAlgebraic K⟮ℓ x⟯ (ℓ (z i)) := by
    intro i
    have := ((h_step_hyp_56208 K Ω n (fun i => ℓ (z i)) H2).2 j₀ h_step_hyp_16802).1 h_step_hyp_38476 h_step_hyp_6894 i
    rw [hxz]
    exact this
  let h_step_hyp_60490 : A →+* K := e.comp (RingHom.pi t)
  let val_fld_2806 : B →+* Ω := ℓ.comp (RingHom.pi ρ)
  let Ω₁ : IntermediateField K Ω := adjoin K (Set.range val_fld_2806)
  let ρ' : B →+* Ω₁ := val_fld_2806.codRestrict Ω₁ (fun b => subset_adjoin K _ ⟨b, rfl⟩)
  have h_step_hyp_46490 : CoreArithmeticNs18 h_step_hyp_60490 ρ' := by
    refine ⟨RingHom.ext fun a => Subtype.ext ?_, ?_⟩
    · show ℓ (fun k => ρ k (algebraMap A B a)) = algebraMap K Ω (e fun k => t k a)
      rw [hc]
      congr 1
      funext k
      exact RingHom.congr_fun (hk k).2.1.1 a
    · apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
  have hw' : ρ' w ≠ 0 := by
    intro h0
    have h1 : ℓ (fun k => ρ k w) = 0 := congrArg Subtype.val h0
    rw [hℓ.2] at h1
    obtain ⟨k, core_arithmetic_exists_lem_758⟩ := h1.exists
    exact (hk k).2.2.1 core_arithmetic_exists_lem_758
  have hfin := (hD K Ω₁ h_step_hyp_60490 ρ' h_step_hyp_46490 hw').1
  have val_fld_1424 : ∀ b : B, IsAlgebraic K⟮ℓ fun k => ρ k u⟯ (ℓ fun k => ρ k b) := by
    intro b
    have : Algebra.IsAlgebraic K⟮ρ' u⟯ Ω₁ := Algebra.IsAlgebraic.of_finite _ _
    have h1 : IsAlgebraic K⟮ρ' u⟯ (ρ' b) := Algebra.IsAlgebraic.isAlgebraic _
    rw [isAlgebraic_iff_isIntegral] at h1 ⊢
    have hsub : ∀ y : K⟮ρ' u⟯, ((y : Ω₁) : Ω) ∈ K⟮ℓ fun k => ρ k u⟯ := by
      intro y
      have := (mem_lift (y : Ω₁)).mpr y.2
      rw [lift_adjoin_simple] at this
      exact this
    exact IsIntegral.map_of_comp_eq
      { toFun := fun y => ⟨((y : Ω₁) : Ω), hsub y⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      Ω₁.val.toRingHom (RingHom.ext fun _ => rfl) h1
  obtain ⟨s, hs⟩ := h_le_hyp_9538.out
  let abs_lt_lem_418 : Fin s.card → B := fun i => (s.equivFin.symm i : B)
  have hbg : Algebra.adjoin A (Set.range abs_lt_lem_418) = ⊤ := by
    have : Set.range abs_lt_lem_418 = ↑s := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hy
        exact ⟨s.equivFin ⟨y, hy⟩, by simp [abs_lt_lem_418]⟩
    rw [this]
    exact hs
  have val_fld_5610 := h_step_hyp_106 𝒰 E L K Ω e ℓ he hℓ hc (fun k => ρ k u) N s.card (fun i k => ρ k (abs_lt_lem_418 i))
    (fun k => ⟨hut k, (hud k).1, (hud k).2, artin_galois_eq_lem_9280 (hk k).2.1 hbg⟩)
    (fun i => val_fld_1424 (abs_lt_lem_418 i))
  have val_fld_1540 := h_step_hyp_106 𝒰 E L K Ω e ℓ he hℓ hc x n 2 z
    (fun k => ⟨hxt k, (hxd k).1, (hxd k).2, (hk k).2.2.2.1⟩) h_mem_hyp_4100
  refine ⟨⟨j₀, h_step_hyp_16802⟩, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    have hle : K⟮ℓ x⟯ ⊔ adjoin K (Set.range fun i => ℓ (z i)) ≤
        adjoin K (Set.range fun i => ℓ (z i)) := by
      refine sup_le ?_ le_rfl
      rw [adjoin_simple_le_iff, hxz]
      exact subset_adjoin K _ ⟨j₀, rfl⟩
    exact hle (val_fld_1540 _ (artin_galois_prop_lem_218 hXY (val_fld_1424 b)))
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hle : K⟮ℓ fun k => ρ k u⟯ ⊔ adjoin K (Set.range fun i => ℓ fun k => ρ k (abs_lt_lem_418 i)) ≤
        adjoin K (Set.range fun b => ℓ fun k => ρ k b) := by
      refine sup_le ?_ ?_
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin K _ ⟨u, rfl⟩
      · rw [adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin K _ ⟨abs_lt_lem_418 i, rfl⟩
    exact hle (val_fld_5610 _ (artin_galois_prop_lem_218 hYX (h_mem_hyp_4100 i)))

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
