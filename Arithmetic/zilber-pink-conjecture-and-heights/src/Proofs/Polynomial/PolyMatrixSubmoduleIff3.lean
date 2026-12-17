import Proofs.Matrix.MatrixSubmoduleLinearMapEq48
import Proofs.Matrix.MatrixDetRingHomEq25

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_3000.Q aux_sym_6671.AuxNs6498.AuxNs6648
open aux_sym_6671.aux_sym_2902 hiding k
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_79 aux_decl_38)
open LT.A (aux_injective_lem_170 aux_eq_lem_7569 complex_eq_lem_416)
variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {δ : aux_sym_5046 D.n ℚ}

theorem aux_sym_557 {a : ℂ} (h : IsAlgebraic ℚ a) : aux_sym_1633 fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine of_prime_lem_76 (aux_lem_22987 (aux_mem_lem_838 h) (aux_lem_13018 fun b : P.rootSet ℂ => aux_mem_lem_838 (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := aux_lem_21176 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (aux_iff_lem_1633 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (aux_iff_lem_1633 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := aux_sym_236.2 ((aux_sym_236.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((aux_sym_236.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem aux_decl_759 (K : aux_sym_6424) [FiniteDimensional ℚ K] : aux_sym_298 fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := of_prime_lem_42 (aux_lem_18178 (aux_lem_12906 K) (aux_lem_19645 (aux_lem_13018 fun i => aux_sym_557
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem aux_decl_431 (b : aux_sym_6058 D c 𝔱) {A A' : aux_sym_5046 D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := MatrixSubmoduleNs17.aux_sym_9191 b.1 b.2.1
  have k : ∀ A : aux_sym_5046 D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = aux_decl_38 A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((aux_lem_4604 (V := LinearMap.ker (aux_decl_38 A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.aux_lem_40 β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (MatrixSubmoduleNs17.aux_sym_2649 β (e t) (by
        rw [← mulVec_smul, ← e, complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((aux_lem_4604 (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (aux_decl_38 A) ∘ₗ aux_sym_5248 D.L ℂ)
          (LinearMap.mulLeft ℂ (aux_decl_38 A) ∘ₗ aux_sym_5248 D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * aux_decl_38 A = aux_decl_38 A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.aux_decl_38 u) = aux_decl_38 (ad D.L ℚ u) from (eq_of_ring_hom_lem_405 D.L (Rat.castHom ℂ) u).symm, ← aux_eq_lem_12289, ← aux_eq_lem_12289, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, aux_eq_lem_12289, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem aux_eq_lem_11258 (aux_sym_5630 : auxDef_10135) (b : aux_sym_6058 D c 𝔱) {C : D.AuxNs171} {σ u} (n : C.AuxNs1714 σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    aux_sym_41 u * aux_sym_7848 δ = aux_sym_7848 δ * aux_sym_41 u := by
  obtain ⟨u', w, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, aux_sym_41 u *ᵥ aux_sym_4055 a = aux_sym_4055 a := fun a r => (aux_iff_lem_1864 w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := aux_lt_lem_566 a a
    refine ⟨d, A, A, p, e, e, fun N l i => aux_sym_5630 D C σ c u n A (aux_injective_lem_170 ((aux_eq_lem_7569 _ _).trans ((MatrixSubmoduleNs17.aux_eq_zero_lem_615 b.2.1 (aux_sym_6671.LT.A.aux_lem_1289.2 b.1.2.2)
      (aux_sym_8779.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have aux_sym_7933 : ∀ (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (x : aux_sym_7833) (q : ℚ), φ (x * algebraMap ℚ aux_sym_7833 q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (g : aux_sym_5046 D.n aux_sym_7833) (A : aux_sym_5046 D.n ℚ), (g * aux_sym_7848 A).map φ = g.map φ * A ∧ (aux_sym_7848 A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, aux_sym_7848, aux_sym_7933],
      Matrix.ext fun i j => by simp [mul_apply, aux_sym_7848, ← Algebra.smul_def]⟩
  suffices (aux_sym_41 u - 1) * aux_sym_7848 (δ - 1) = aux_sym_7848 (δ - 1) * (aux_sym_41 u - 1) by
    rw [map_sub, aux_eq_lem_885] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((aux_decl_431 b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (aux_sym_41 u - 1) *ᵥ aux_sym_4055 a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, aux_sym_4055, aux_sym_7933, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← aux_eq_lem_7134, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem aux_sym_5353 : auxDef_5297 := by
  intro _ _ fn aux_sym_5630 cn _ aux_sym_3081 aux_sym_1168 _ D C c 𝔱 aux_sym_7269
  obtain ⟨K, _, fx⟩ := aux_sym_3081 D C c 3 (aux_sym_1168 D c 𝔱 aux_sym_7269).1 three_pos dvd_rfl
  refine of_prime_lem_42 (aux_lem_18178 (cn D c 𝔱 3 aux_sym_7269 three_pos dvd_rfl) (aux_decl_759 K)) ?_
  rintro p v hp ⟨cn, aux_sym_3939⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (aux_mem_lem_280 (aux_mem_lem_280 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (aux_sym_3939 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
  have m₁ := aux_lem_28250 n a
  have m₂ := aux_lem_28250 n'' (inv_mem a')
  rw [← aux_eq_lem_2869, ← aux_lem_12298, ← mul_assoc, (aux_eq_lem_12538 γ').1, one_mul, aux_lem_12298, aux_eq_lem_2869, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (auxDef_13783 C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := aux_sym_6671.aux_sym_7922.aux_sym_192 fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (aux_eq_lem_11258 aux_sym_5630 aux_sym_7269 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using aux_sym_6724 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := aux_lt_lem_509 m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := aux_lt_lem_509 n₃ m₂
  replace e₁ := aux_sym_3133 e₁
  replace e₂ := aux_sym_3133 e₂
  rw [aux_iff_lem_888 (aux_sym_6375 n₂) (aux_sym_6375 n₃)] at l
  rw [aux_iff_lem_888 (aux_sym_6375 n) (aux_sym_6375 n'')] at li
  simp only [aux_eq_lem_308, aux_lem_10617] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, aux_lem_8156 ?_⟩
  rw [← mul_one (aux_sym_7848 β), ← w'.i, ← mul_assoc, ← li, aux_eq_lem_11842, aux_eq_lem_11842, aux_eq_lem_11842, aux_eq_lem_11842, ← mul_assoc (aux_sym_41 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (aux_sym_41 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_7848 (aux_sym_3395 γ⁻¹.1)), ← aux_eq_lem_11842, (aux_eq_lem_12538 γ).1, aux_eq_lem_885,
    one_mul, w'.i, mul_one]

end aux_sym_6671.aux_sym_9823
