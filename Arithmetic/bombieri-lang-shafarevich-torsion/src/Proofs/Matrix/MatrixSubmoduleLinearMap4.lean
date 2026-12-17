import Proofs.Matrix.MatrixTraceSubmoduleMem2
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_decl_638 {G : Type} [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G) (y : aux_decl_822 g ℤ) : Set (aux_decl_822 g ℤ) :=
  (fun γ => auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem mem_of_submonoid_lem_4 {G : Type} [Group G] {σ σ' : G →* aux_sym_5458 g} {A : Set G} {y : aux_decl_822 g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ aux_decl_638 σ σ' A y, auxDef_6169 (σ γ) * z * auxDef_6169 (σ' γ)⁻¹ ∈ aux_decl_638 σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, aux_eq_lem_740, mul_assoc]
theorem aux_mem_lem_1661 {G : Type} [Group G] {σ σ' : G →* aux_sym_5458 g} {A : Set G} {y : aux_decl_822 g ℤ} : y ∈ aux_decl_638 σ σ' A y :=
  ⟨1, one_mem _, by simp [aux_eq_lem_8759]⟩
theorem aux_le_lem_10351 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem aux_sym_74 (aux_sym_4680 : auxDef_12405) (cg : linIndepDef_5) (g : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G)
    (y : aux_decl_822 g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → aux_sym_5701 B y → AuxStruct242 σ A B → AuxStruct242 σ' A B → aux_sym_5787 𝔥 τ → AuxNs244 𝔥 N v →
    (N : ℝ) ≤ B → Stab (aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ)) (aux_decl_638 σ σ' A y) → (∀ z ∈ submoduleDef_133 (aux_decl_638 σ σ' A y), z * aux_sym_7674 v = aux_sym_7674 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ aux_decl_638 σ σ' A y, aux_sym_4569 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, aux_sym_4680⟩ := aux_sym_4680 g
  obtain ⟨c₂, cg⟩ := cg g
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aux_sym_4680 G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹) ⊆ aux_decl_638 σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : submoduleDef_133 (Set.range fun i => auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹) = submoduleDef_133 (aux_decl_638 σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (mem_of_submodule_linear_map_lem_4 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (aux_le_lem_10351 hB _)) (hN.trans (aux_le_lem_10351 hB _))
    (fun i => aux_lem_804 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

theorem aux_eq_lem_11975 (γ : aux_sym_5458 g) (x : AuxNs196 g ℝ) : aux_decl_677 (auxDef_13176 ℝ γ x) = aux_sym_7674 (auxDef_6169 γ) * aux_decl_677 x * aux_sym_7674 (auxDef_6169 γ⁻¹) := by
  rw [aux_eq_lem_11014, mul_assoc, aux_eq_lem_10481, mul_one]
theorem aux_lem_7000 {x : AuxNs196 g ℤ} (h : aux_sym_2941 x) : aux_sym_2941 (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have aux_sym_5952 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, aux_sym_5952, map_zero] at h
  exact h
theorem aux_eq_lem_11791 {G : Type} [Group G] (σ : G →* aux_sym_5458 g) (γ T : G) :
    auxDef_6169 (σ γ) * aux_decl_677 ((σ T).1 - 1) * auxDef_6169 (σ γ)⁻¹ = aux_decl_677 ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [aux_eq_lem_4824, mul_sub, sub_mul, mul_one, aux_eq_lem_12303, map_mul, map_mul, map_inv]; rfl
theorem aux_eq_lem_103 (γ : aux_sym_5458 g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = aux_sym_2041 ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

theorem aux_lem_50 : auxDef_11971 := fun l1 _ aux_sym_4680 aux_sym_9222 cg g => by
  obtain ⟨c, rr⟩ := aux_sym_74 aux_sym_4680 cg g
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  refine ⟨c, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := aux_decl_638 (ρ false) (ρ false) A (aux_decl_677 ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (submoduleDef_133 Λ).comap (aux_sym_5248 ℝ), auxDef_13176 ℝ (ρ false γ) x ∈ (submoduleDef_133 Λ).comap (aux_sym_5248 ℝ) := fun γ x hx => by
    change aux_decl_677 (_ : AuxNs196 g ℝ) ∈ submoduleDef_133 Λ
    rw [aux_eq_lem_11975]; exact aux_mem_lem_2444 (mem_of_submonoid_lem_4 (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (mem_of_submodule_linear_map_lem_4 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, aux_lem_7000 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l hl => aux_sym_9946 l ?_⟩
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := F.split false
    have m := aux_mem_lem_1948 hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [aux_eq_lem_11791, aux_eq_lem_15716, aux_eq_lem_103] at m ⊢
    have := aux_sym_619 _ hU s hs _ m
    have e := aux_sym_7014 (γ * T * γ⁻¹)
    have e' := aux_eq_lem_7315 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [aux_eq_lem_13019, ← aux_eq_lem_3405]
    change aux_decl_677 (_ : AuxNs196 g ℝ) ∈ submoduleDef_133 Λ at this
    convert this using 2
    unfold auxDef_13176 at e
    generalize aux_sym_2041 ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize aux_sym_2041 ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (aux_sym_9222 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change aux_decl_677 (_ : AuxNs196 g ℝ) ∈ submoduleDef_133 Λ
    rw [← aux_eq_lem_15716]; exact aux_mem_lem_1948 aux_mem_lem_1661
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := aux_lem_7000 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := aux_lem_13115 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * aux_sym_9137 (s false) * xᵀᵀ * 1 = 0 := by
        unfold aux_sym_2941 at k
        rw [transpose_transpose, aux_sym_9137]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * aux_sym_822 (s false) * h2'
          - k * aux_sym_822 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [aux_eq_lem_11791] using hl γ

def aux_sym_3010 (l : ℕ) (v : aux_decl_822 g ℤ) : Subgroup (aux_sym_5458 g) where
  carrier := {δ | aux_sym_4569 l (auxDef_6169 δ * v - v * auxDef_6169 δ)}
  one_mem' := fun a b => by simp [aux_eq_lem_8759]
  mul_mem' {a b} ha hb := by
    change aux_sym_4569 l _
    convert aux_lem_16951 (of_matrix_lem_354 (auxDef_6169 a) hb) (of_matrix_lem_129 ha (auxDef_6169 b)) using 1
    rw [aux_eq_lem_740]; noncomm_ring
  inv_mem' {a} ha := by
    change aux_sym_4569 l _
    convert aux_lem_30920 (of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 a⁻¹) ha) (auxDef_6169 a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) aux_eq_lem_2144 a * v * auxDef_6169 a⁻¹ - auxDef_6169 a⁻¹ * v * aux_eq_lem_13210 a

section
variable {G : Type} [Group G] (ρ : Bool → G →* aux_sym_5458 g) (A : Set G)
def aux_sym_10162 : Set (aux_sym_5458 g × aux_sym_5458 g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def auxDef_12358 : Set (aux_decl_822 g ℤ) := aux_decl_638 (MonoidHom.fst (aux_sym_5458 g) (aux_sym_5458 g)) (MonoidHom.snd _ _) (aux_sym_10162 ρ A) 1
variable {ρ A}
theorem of_submonoid_lem_3 (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ auxDef_12358 ρ A, auxDef_6169 (ρ j γ) * y * auxDef_6169 (ρ false γ)⁻¹ ∈ auxDef_12358 ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (aux_sym_10162 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (aux_sym_10162 ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := mem_of_submonoid_lem_4 (σ := MonoidHom.fst (aux_sym_5458 g) (aux_sym_5458 g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem aux_mem_lem_561 {P : aux_decl_822 g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ auxDef_12358 ρ A, P y → P (auxDef_6169 (ρ j a) * y * auxDef_6169 (ρ false a)⁻¹)) : ∀ y ∈ auxDef_12358 ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, aux_eq_lem_8759, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, aux_eq_lem_740,
      mul_assoc] at this ⊢
    exact this
theorem aux_mem_lem_1913 {l : ℕ} {v v' : aux_decl_822 g ℤ}
    (hl : ∀ γ, aux_sym_4569 l (auxDef_6169 (ρ true γ * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ auxDef_12358 ρ A, aux_sym_4569 l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, aux_eq_lem_8759, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ aux_sym_3010 l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := aux_lem_14961 (hl γ) (of_matrix_lem_129 h1 (auxDef_6169 (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := aux_mem_lem_561 (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = auxDef_6169 δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ aux_sym_3010 l v)
    ⟨1, aux_eq_lem_8759.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [aux_eq_lem_740, aux_eq_lem_740], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

theorem aux_decl_167 : auxDef_5272 := fun l1 _ aux_sym_4680 aux_sym_9222 cg aux_sym_3081 g => by
  obtain ⟨c, rr⟩ := aux_sym_74 aux_sym_4680 cg g
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  refine ⟨c, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := of_submonoid_lem_3 (ρ := ρ) gen
  have aux_sym_6682 : Stab (aux_sym_4596 (aux_sym_822 b) (aux_sym_822 b)) (auxDef_12358 ρ A) := mem_of_submodule_linear_map_lem_4 _ _ (aux_mem_lem_561
    (by rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((aux_sym_3081 g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have aux_sym_9323 : Stab (aux_sym_4596 (aux_sym_822 (s false)) (aux_sym_822 (s false))) (auxDef_12358 ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (aux_sym_6682 y hy)
    rwa [aux_eq_lem_12910, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : AuxStruct242 (MonoidHom.fst (aux_sym_5458 g) (aux_sym_5458 g)) (aux_sym_10162 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : AuxStruct242 (MonoidHom.snd (aux_sym_5458 g) (aux_sym_5458 g)) (aux_sym_10162 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (aux_lem_804 aux_lem_5066 (by linarith)) s1 s2 hn hp hN aux_sym_9323).imp
    (fun h => ⟨aux_sym_822 (s true) - aux_sym_822 (s false), aux_lem_8923 ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (aux_eq_lem_5520 l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l v' hl => aux_sym_9946 l (aux_mem_lem_1913 hl)⟩
  · refine (aux_sym_9222 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [aux_eq_lem_11975]
    refine aux_mem_lem_2444 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (aux_mem_lem_1948 aux_mem_lem_1661)
    rwa [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_eq_lem_11355, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e

end aux_sym_9078.aux_sym_6091.G
