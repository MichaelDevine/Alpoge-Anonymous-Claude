import Proofs.Matrix.MatrixEq2
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.NumberField.NumberFieldMatrixSubmodule2

namespace aux_sym_9917.J

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AuxStruct297}
  {e : aux_sym_4014 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem finset_eq_lem_102 {j : V (Fin g) →+ A} {φ : AuxNs1944.aux_sym_34 (e '' M) →* Module.End ℤ A} (h : aux_sym_10526 Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset aux_sym_4014, ∀ σ : AuxNs1944.aux_sym_34 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : aux_sym_9092 (Fin g), n • a ∈ AuxStruct291 _ → φ σ (j (aux_sym_152 a)) = j (aux_sym_152 a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • aux_sym_5846 l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [aux_sym_5846]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (aux_iff_lem_303.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := aux_iff_lem_303.1 (aux_iff_lem_1845.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (aux_sym_152 a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem aux_sym_10526.aux_decl_322 [NumberField M] {j : V (Fin g) →+ A} {φ : AuxNs1944.aux_sym_34 (e '' M) →* Module.End ℤ A}
    (h : aux_sym_10526 Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : AuxStruct297) (_ : NumberField M')
      (Φ : AuxNs181 M' →* AddMonoid.End (aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ aux_sym_6412 e Ω c E θ ∧
      aux_sym_9593 E θ Φ ∧ ∀ (γ : AuxNs181 M') (σ : AuxNs1944.aux_sym_34 (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : aux_sym_9092 (Fin g), φ σ (j (aux_sym_152 a)) = j (aux_sym_152 a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.aux_decl_3
  have k₁ := h.ker.1
  let π : aux_sym_9092 (Fin g) →+ A := j.comp (auxDef_8694 g)
  have hπ : ∀ a, π a = j (aux_sym_152 a) := fun _ => rfl
  have h_step_4574 : ∀ a b : aux_sym_9092 (Fin g), (sym (aux_sym_152 a) (aux_sym_152 b) : ℂ) = (aux_sym_4960 a b : ℚ) := fun a b => by
    simp [sym, aux_sym_4960, aux_sym_152, dotProduct]
  have key : ∀ σ : AuxNs1944.aux_sym_34 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ AuxStruct291 _ → φ σ (π b) = π b) →
      ∃ (U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)) (d : ℂ), (∀ l ∈ AuxStruct291 _, U l ∈ AuxStruct291 _) ∧
        (∀ a, K • a ∈ AuxStruct291 _ → σ.1 (aux_sym_4578 Ω (aux_sym_152 a)) = d * aux_sym_4578 Ω (aux_sym_152 a)) ∧ ∀ a, n • a ∈ AuxStruct291 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (aux_sym_4578 Ω (aux_sym_152 a)) = d * aux_sym_4578 Ω (aux_sym_152 (U a)) ∧
            ∀ b, n • b ∈ AuxStruct291 _ → σ.1 (ex (aux_sym_4960 a b)) = ex (aux_sym_4960 (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, aux_sym_2424⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := linear_map_eq_lem_45 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ AuxStruct291 _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (aux_sym_2424 _ (aux_iff_lem_1845.2 ha)).1]
    have up : ∀ {c : ℕ} {a : aux_sym_9092 (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ AuxStruct291 _ →
        (n * (2 * K ^ 2)) • a ∈ AuxStruct291 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (aux_sym_2424 _ (aux_iff_lem_1845.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(aux_sym_2424 _ (aux_iff_lem_1845.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        eq_of_linear_map_lem_60 h.sg K0 (fun b hb => ?_) ha]
      refine aux_iff_lem_2033.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_step_4574, ← h_step_4574, v₁, v₁]
      exact (aux_sym_2424 _ (aux_iff_lem_1845.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (aux_iff_lem_1845.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : AuxNs1944.aux_sym_34 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := AuxNs4764.aux_lem_29426 a
      obtain ⟨S, hS⟩ := finset_eq_lem_102 h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, aux_sym_9368⟩ := aux_lem_20540.exists_mem_open (isOpen_ne_fun h.sg.aux_sym_5811.continuous_lem_6
    continuous_const) (Function.ne_iff.1 h.sg.aux_ne_zero_lem_255)
  obtain ⟨a₀, rfl⟩ := AuxNs4764.aux_eq_lem_13947 x1
  replace aux_sym_9368 : aux_sym_4578 Ω (aux_sym_152 a₀) ≠ 0 := aux_sym_9368
  obtain ⟨n₀, n0, hn⟩ := AuxNs4764.aux_lem_29426 a₀
  choose θ hθ using fun a : aux_sym_9092 (Fin g) => mem_of_complex_lem_99 e (x := aux_sym_4578 Ω (aux_sym_152 a) / aux_sym_4578 Ω (aux_sym_152 a₀)) fun σ hσ => by
    obtain ⟨k, aux_sym_5270, hk⟩ := AuxNs4764.aux_lem_29426 a
    let σ' : AuxNs1944.aux_sym_34 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero aux_sym_5270 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have aux_sym_5336 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have aux_sym_5555 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 aux_sym_9368 (by rw [aux_sym_5555, c, zero_mul])
    rw [map_div₀, aux_sym_5336, aux_sym_5555, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => mem_of_complex_lem_153 e (x := ex t)
    (let _ := e.toAlgebra; (aux_sym_6445.aux_lem_23223 t).tower_top aux_sym_4014)
  obtain ⟨S, hS⟩ := finset_eq_lem_102 h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset aux_sym_4014) : Set aux_sym_4014)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : AuxStruct297) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset aux_sym_4014) : Set aux_sym_4014), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : AuxNs181 M' => show ∃ σ : AuxNs1944.aux_sym_34 (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_21 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : AuxNs1944.aux_sym_34 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : AuxNs181 M') (N : ℕ), N ≠ 0 → ∃ U, aux_decl_536 E θ γ.1 N U ∧
      ∀ a : aux_sym_9092 (Fin g), N • a ∈ AuxStruct291 _ → φ (s γ) (π a) = π (U a) := fun γ N aux_sym_3759 => by
    obtain ⟨U, d, u₁, aux_sym_2424, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 aux_sym_3759
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 aux_sym_9368 (by rw [aux_sym_2424 a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, aux_sym_2424 a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : AuxNs181 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ AuxStruct291 _ → a' ∈ AuxStruct291 _) := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨U, u1, aux_sym_8753⟩ := lw γ N aux_sym_3759
    exact ⟨U a, aux_sym_8753 a hN, u1.1 a⟩
  let α : AuxNs181 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_11413 (L := AuxStruct291 (Fin g)) π.rangeRestrict
    (fun a ha => aux_iff_lem_2033.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : aux_sym_9092 (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, aux_sym_9368, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ aux_sym_9368]⟩, ⟨fun γ N aux_sym_3759 => (lw γ N aux_sym_3759).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N aux_sym_3759 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, aux_sym_5944⟩ := finset_eq_lem_102 h aux_sym_3759
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (aux_sym_5944 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end aux_sym_9917.J
