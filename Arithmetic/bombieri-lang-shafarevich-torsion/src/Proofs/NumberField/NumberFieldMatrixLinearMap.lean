import Proofs.NumberField.NumberFieldMod18
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.Scheme.SchemeNumberFieldRingHomEq
import Proofs.Scheme.SchemeMvpolyPolyEq2
import Proofs.NumberField.NumberFieldMatrixSubmoduleEq2

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}

variable (ε A) in
def aux_sym_4831 (γ : AuxNs181 K) : Prop := (∀ P : AuxNs372.AuxStruct92 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def aux_sym_4396 (γ : AuxNs181 K) : Prop := ∃ F, aux_sym_8435 X.Ω 1 F ∧ (∀ l, π l = 0 → aux_sym_79 1 (aux_sym_152 (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (aux_sym_152 (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (aux_sym_4960 a b)) = ε (aux_sym_4960 (U a) (U b))

open CategoryTheory in
theorem aux_sym_3305.aux_sym_8840 [NumberField K] (h : aux_sym_3305 A X π) {γ : AuxNs181 K} (f : aux_sym_4831 A ε γ) : aux_sym_4396 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.aux_sym_5420
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs372.aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl
  replace hπ : ∀ a, io (π a) = j (aux_sym_152 a) := hπ
  have inj : Function.Injective io := AuxNs372.injective_of_ring_hom_lem_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AuxStruct232 A e} (q : n • y = 0) : ∃ P, io P = y :=
    AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (AuxNs372.aux_lem_16877 aux_sym_199) rfl z q
  have fx (σ : AuxNs1944.aux_sym_34 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (AuxStruct232 A e) :=
    { toFun σ := (aux_sym_4629 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 (RingHom.id ℂ) ≫ P.aux_decl_92 = _
        simp [AuxNs372.schemeRingHomDef_27])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.aux_decl_92 =
          AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 (τ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92
        simp [AuxNs372.schemeRingHomDef_27]) }
  have aux_sym_8265 (σ : AuxNs1944.aux_sym_34 (e '' K)) (ν : AuxNs181 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs372.aux_sym_3628.ext (by
    change AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 e ≫ _ =
      AuxNs372.schemeRingHomDef_27 e ≫ AuxNs372.schemeRingHomDef_27 (ν.1 : aux_sym_4014 →+* aux_sym_4014) ≫ _
    rw [← Category.assoc, ← Category.assoc, AuxNs372.AuxNs335.aux_eq_lem_7905, AuxNs372.AuxNs335.aux_eq_lem_7905]
    congr 2
    exact RingHom.ext q)
  have ga : J.aux_sym_10526 X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.aux_sym_1139 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AuxNs372.aux_lem_8912 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_51 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.aux_decl_295 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_21 e γ.1
  have aux_sym_4243 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := of_number_field_matrix_lem_8 ga ⟨σ, J.aux_sym_7615.aux_decl_371 aux_sym_4243⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, aux_sym_8265 _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.aux_sym_5355.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.aux_sym_7615.conj ga aux_sym_4243
  obtain rfl := J.aux_sym_7615.aux_eq_lem_10810 ga aux_sym_4243 (J.aux_sym_7615.of_linear_map_lem_2 aux_sym_4243 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N aux_sym_3759 => ?_⟩
  · rw [aux_eq_lem_1025, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • aux_sym_152 a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_1025, ← hπ, ha, map_zero]
  have aux_sym_1247 : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := linear_map_eq_lem_45 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (aux_sym_1247 _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, aux_sym_152 (((m : ℚ)⁻¹ • U₁) a) = U (aux_sym_152 a) := fun a => by
    rw [LinearMap.smul_apply, aux_eq_lem_12496, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.aux_sym_5355.sg.aux_ne_zero_lem_255
    (X.aux_sym_5355.sg.aux_sym_5811.continuous_lem_6.ext_on aux_lem_20540 continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := AuxNs4764.aux_eq_lem_13947 hx
      exact (X.aux_sym_5355.aux_sym_5344 a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (aux_sym_152 a) (aux_sym_1247 _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_1025, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (aux_sym_8265 _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.aux_sym_5355.aux_sym_5344, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [MatrixLinearMapNs2.aux_sym_6682, LinearMap.mk₂_apply] at this
    simp only [map_smul, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227] at this
    rw [← hσ, X.aux_sym_5355.ex, X.aux_sym_5355.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← aux_eq_lem_1589,
      ← aux_eq_lem_1589, v, v]
    convert this using 3 <;> push_cast <;> ring

end aux_sym_4240.aux_sym_7528

end
