import Proofs.Matrix.MatrixDetSubmodule54
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem aux_lem_509 (A : AuxNs196 G ℚ) : ∃ (d : ℚ) (B : AuxNs196 G ℤ), d ≠ 0 ∧ aux_sym_345 B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : aux_sym_6975 G × aux_sym_6975 G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [aux_sym_345] using hz (i, j)
theorem trace_eq_lem_38 (A : AuxNs196 G ℤ) : (aux_sym_345 A).trace = (A.trace : ℤ) := by simp [aux_sym_345, trace]
theorem aux_eq_lem_11200 (A B : AuxNs196 G ℤ) : aux_sym_345 (A - B) = aux_sym_345 A - aux_sym_345 B := by ext; simp [aux_sym_345]
theorem aux_ne_zero_lem_1145 (aux_sym_2187 : aux_sym_6390) {𝔥 h_step_36266 : Lie G} {z : aux_decl_822 G ℤ} {A : AuxNs196 G ℚ} (hA : A ∈ 𝔥)
    (h : aux_sym_387 (z.map (Int.cast : ℤ → ℚ)) A ∉ h_step_36266) : ∃ φ : aux_decl_822 G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, aux_sym_345 A ∈ 𝔥 → ∃ B, aux_sym_345 B ∈ h_step_36266 ∧ AuxNs1940 L (aux_sym_387 y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((aux_sym_2187 G).1 h_step_36266.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := aux_lem_509 A
  obtain ⟨d', C', d1, e'⟩ := aux_lem_509 C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * aux_sym_387 y A').trace) fun _ _ => by rw [aux_eq_lem_5425, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have aux_sym_5555 : aux_sym_387 (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • aux_sym_387 (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg aux_sym_6091.G.aux_decl_215 (Matrix.mulVec_smul _ d (aux_sym_5049 A))
    have := trace_eq_lem_38 (C' * aux_sym_387 z A')
    rw [show (C' * aux_sym_387 z A').trace = 0 from k, aux_sym_6091.G.aux_sym_2869, e',
      show aux_sym_345 (aux_sym_387 z A') = aux_sym_387 (z.map (Int.cast : ℤ → ℚ)) (aux_sym_345 A') from aux_sym_2216 (Int.castRingHom ℚ) z A', e, aux_sym_5555] at this
    simpa [d0, d1] using this
  · obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := trace_eq_lem_38 (C' * B)
    rw [aux_sym_6091.G.aux_sym_2869, e', smul_mul_assoc, trace_smul, (hT _).1 aux_sym_8407 C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * aux_sym_387 y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => of_matrix_lem_354 C' aux_sym_6691 i i
theorem of_finrank_lem_8 {u : aux_sym_5458 G} {𝔥 h_step_36266 : Lie G} (h : ∀ A ∈ 𝔥, auxDef_13176 ℚ u A ∈ h_step_36266) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ h_step_36266) :
    aux_sym_9078.aux_sym_8668 (aux_sym_345 u.1) 𝔥 h_step_36266 := by
  let f : AuxNs196 G ℚ →ₗ[ℚ] AuxNs196 G ℚ := ⟨⟨auxDef_13176 ℚ u, aux_eq_lem_16632 u⟩, aux_eq_lem_1680 u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (aux_eq_lem_3584 u)
  have : 𝔥.toSubmodule.map f = h_step_36266.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine aux_lem_8405 fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem aux_lem_2342 {l : ℕ} {x : AuxNs196 G ℤ} (h : aux_sym_4569 l x) : aux_sym_4569 l (aux_decl_677 x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem aux_lem_12402 {l : ℕ} {γ δ : aux_sym_5458 G} (h : AuxNs1940 l γ.1 δ.1) : aux_sym_4569 l (auxDef_6169 γ - auxDef_6169 δ) := fun p q => by
  have k : aux_sym_4569 l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert aux_lem_30920 (of_matrix_lem_129 (of_matrix_lem_354 (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) aux_eq_lem_10173 γ * (δ⁻¹).1 - (γ⁻¹).1 * aux_eq_lem_12303 δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [auxDef_6169, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem aux_lem_32661 {B : ℝ} {γ : aux_sym_5458 G} (h : aux_sym_5701 B γ.1) : aux_sym_5701 B (γ⁻¹).1 := by
  have : aux_sym_2041 ℝ γ⁻¹ = -(J (Fin G) ℝ * (aux_sym_2041 ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * aux_sym_2041 ℝ γ⁻¹ + J (Fin G) ℝ * aux_eq_lem_7439 (R := ℝ) γ * aux_sym_2041 ℝ γ⁻¹
      - J (Fin G) ℝ * (aux_sym_2041 ℝ γ)ᵀ * J (Fin G) ℝ * aux_eq_lem_14832 (R := ℝ) γ
  exact iff_of_matrix_lem_4.1 (show aux_sym_5701 B (aux_sym_2041 ℝ γ⁻¹) from this ▸ aux_lem_14407 (aux_lem_30968 (aux_lem_33447 (of_matrix_lem_127 (iff_of_matrix_lem_4.2 h)))))
theorem aux_lem_7557 {γ : aux_sym_5458 G} (α : aux_sym_5458 G) (h : AuxNs1940 4 γ.1 1) : AuxNs1940 4 (α * γ * α⁻¹).1 1 := by
  have := of_matrix_lem_129 (of_matrix_lem_354 α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, aux_eq_lem_12303] at this
def AuxNs1384 {Γ : Type} [Group Γ] (K c aux_sym_2733 : ℕ) (y : Γ → aux_decl_822 G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 →
  ∀ φ : aux_decl_822 G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, aux_sym_907 K c fun γ => ∃ γ', ∃ s : ℤ, aux_sym_4569 l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem aux_sym_3750 (aux_sym_4680 : aux_sym_6091.auxDef_12405) (gp : submonoidPrimeDef_2) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* aux_sym_5458 G) (α α' : aux_sym_5458 G) (A : Set Γ)
    (y : aux_decl_822 G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, AuxNs1940 4 (σ γ).1 1) → (∀ γ, AuxNs1940 4 (σ' γ).1 1) → 2 ≤ B →
    aux_sym_5701 B (auxDef_6169 α * y * auxDef_6169 α'⁻¹) → aux_sym_6091.AuxStruct242 (auxDef_6215 α σ) A B → aux_sym_6091.AuxStruct242 (auxDef_6215 α' σ') A B → ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧
      (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ AuxNs1384 K c aux_sym_2733 fun γ => auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ := by
  obtain ⟨c₃, aux_sym_4680⟩ := aux_sym_4680 G
  obtain ⟨c₄, gp⟩ := gp ((aux_sym_6975 G × aux_sym_6975 G) × (aux_sym_6975 G × aux_sym_6975 G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := aux_sym_4680 Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : aux_decl_822 G ℤ →+ ((aux_sym_6975 G × aux_sym_6975 G) × (aux_sym_6975 G × aux_sym_6975 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((aux_sym_6975 G × aux_sym_6975 G) × (aux_sym_6975 G × aux_sym_6975 G) → ℤ) →+ aux_decl_822 G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, auxDef_6169 (auxDef_6215 α σ γ) * (auxDef_6169 α * y * auxDef_6169 α'⁻¹) * auxDef_6169 (auxDef_6215 α' σ' γ)⁻¹ =
      auxDef_6169 α * (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) * auxDef_6169 α'⁻¹ := fun γ => by
    rw [aux_eq_lem_8186, aux_eq_lem_8186, _root_.conj_inv, aux_eq_lem_740, aux_eq_lem_740, aux_eq_lem_740, aux_eq_lem_740]
    linear_combination (norm := noncomm_ring) auxDef_6169 α * auxDef_6169 (σ γ) * aux_eq_lem_2144 α * y * auxDef_6169 α'⁻¹ * auxDef_6169 α' * auxDef_6169 (σ' γ)⁻¹ * auxDef_6169 α'⁻¹
      + auxDef_6169 α * auxDef_6169 (σ γ) * y * aux_eq_lem_2144 α' * auxDef_6169 (σ' γ)⁻¹ * auxDef_6169 α'⁻¹
  obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := gp Γ (fun γ => e (auxDef_6169 (auxDef_6215 α σ γ) * (auxDef_6169 α * y * auxDef_6169 α'⁻¹) * auxDef_6169 (auxDef_6215 α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := aux_decl_635 (auxDef_6215 α σ) (auxDef_6215 α' σ') (fun γ => aux_lem_7557 α (f γ)) (fun γ => aux_lem_7557 α' (f' γ))
        (auxDef_6169 α * y * auxDef_6169 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (aux_le_lem_10351 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have aux_sym_4725 : ∀ x, auxDef_6169 α⁻¹ * (auxDef_6169 α * x * auxDef_6169 α'⁻¹) * auxDef_6169 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) aux_eq_lem_2144 α * x * auxDef_6169 α'⁻¹ * auxDef_6169 α' + x * aux_eq_lem_2144 α'
  refine ⟨aux_sym_2733, n1, aux_sym_6544.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at aux_sym_1186
    have := aux_sym_1186 l hl hd (φ.comp (((AddMonoidHom.mulRight (auxDef_6169 α')).comp (AddMonoidHom.mulLeft (auxDef_6169 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (aux_sym_4725 _)).symm.trans (k γ))
    refine ⟨j, aux_lem_26520 (fun γ ⟨γ', s, aux_sym_5336, aux_sym_5555⟩ => ⟨γ', s, fun i => ?_, aux_sym_5555.trans (congrArg φ (aux_sym_4725 _)).symm.dvd⟩) (by omega) k⟩
    have := of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 α) aux_sym_5336) (auxDef_6169 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem aux_lem_721 {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → aux_decl_822 G ℤ)
    (h : ∀ i, P i → ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ W ∧ AuxNs1384 K c aux_sym_2733 (y i)) : ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → aux_decl_822 G ℤ → Prop), (∀ i, P i → ∃ φ : aux_decl_822 G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          aux_sym_907 K c fun γ => ∃ γ', ∃ s : ℤ, aux_sym_4569 l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ W ∧ (P i → AuxNs1384 K c aux_sym_2733 (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose aux_sym_2733 a b d using h'
  refine ⟨∏ i, aux_sym_2733 i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ aux_sym_5336 aux_sym_5555 using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (aux_sym_5336 i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => aux_lem_26520 (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := aux_sym_5555 i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem aux_sym_8728 {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem aux_lem_13991 {M : ℕ} {γ : aux_sym_5458 (g + r)} (h : γ ∈ aux_sym_5353 g r M) : AuxNs3229 γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact aux_sym_9937
  | mul x y _ _ a b => exact aux_sym_7901 a b
  | inv x _ a => exact aux_lem_7420 a

theorem aux_lem_27357 (F : aux_sym_2504) (aux_sym_2187 : aux_sym_6390) : auxDef_4785 := fun _ aux_sym_4680 _ _ gp e1 e2 aux_sym_5862 g r M c₀ d _ => by
  obtain ⟨c₁, aux_sym_5862⟩ := aux_sym_5862 g r c₀ d
  obtain ⟨c₂, aux_sym_3750⟩ := aux_sym_3750 aux_sym_4680 gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := aux_le_lem_373 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd aux_sym_3836 => ?_⟩
  obtain ⟨s, y, n, β, aux_sym_5201, T, π, A, α, aux_sym_2030, D, gen, aux_sym_8407, aux_sym_6691, a, ha, s1, s2, ad⟩ := aux_sym_5862 X e h S Γ ρ hX hd aux_sym_3836
  refine ⟨s, y, n, β, aux_sym_5201, T, aux_sym_2030, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have aux_sym_3652 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := aux_le_lem_10351 hE 2
  have aux_sym_9157 : ∀ j γ, AuxNs1940 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (aux_sym_3836.grp γ).2.1 (aux_sym_1143 j p) (aux_sym_1143 j q)
    rw [(aux_sym_3836.grp γ).1, ← aux_eq_lem_8418] at this
    change _ ∣ (aux_sym_6682 j j (aux_decl_170 fun j => (ρ j γ).1) - aux_sym_6682 j j (aux_decl_170 fun _ => 1) : AuxNs196 (g + r) ℤ) p q at this
    rwa [aux_eq_lem_1508, aux_eq_lem_1508, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, aux_sym_6091.AuxStruct242 (auxDef_6215 (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨aux_lem_804 ((aux_sym_8407 j).2 γ (.inl k)).1 aux_sym_3652, aux_lem_804 (aux_lem_32661 ((aux_sym_8407 j).2 γ (.inl k)).1) aux_sym_3652⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have aux_sym_4440 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := aux_sym_2030.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (aux_sym_8407 j).1
  rcases t with t | t
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := aux_lem_721 hW (fun i => aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : aux_sym_7292 g r M)) _
      fun i ⟨st, b, l1, aux_sym_1247⟩ => aux_sym_3750 Γ (ρ true) (ρ false) (α true) (α false) A (auxDef_6169 (κ i)) K _ gen (aux_sym_9157 _) (aux_sym_9157 _)
        (hE.trans aux_sym_3652) (by
          have := aux_sym_6691 i _ b (aux_lem_13991 st.1) l1 aux_sym_1247
          rw [← aux_eq_lem_740, ← aux_eq_lem_740]
          exact aux_lem_804 (of_matrix_lem_266 this (of_matrix_lem_127 (aux_lem_32661 this))) (aux_sym_8728 hE).1) (sh _) (sh _)
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans aux_sym_4440, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (aux_sym_1186 (fun L z => ∀ A, aux_sym_345 A ∈ aux_sym_10014 𝔲 (aux_sym_2646 false p.2.1) → ∃ B, aux_sym_345 B ∈ aux_sym_10014 𝔲 (aux_sym_2646 true p.2.1) ∧ AuxNs1940 L (aux_sym_387 z A) B)
      (fun i ⟨st, b, l1, aux_sym_1247⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i aux_sym_1028 => aux_lem_26520
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i aux_sym_1028)⟩
    · by_contra ne
      have aux_sym_4629 : ∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * κ i * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (aux_sym_2646 false p.2.1)) (aux_sym_10014 𝔲 (aux_sym_2646 true p.2.1)) :=
        fun γ => of_finrank_lem_8 (fun A hA => by_contra fun k => ne ((aux_ne_zero_lem_1145 aux_sym_2187 hA (by rwa [aux_eq_lem_3244])).imp fun φ k =>
          ⟨⟨γ, by rw [← aux_eq_lem_740, ← aux_eq_lem_740]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.aux_lem_9394 D hα
      obtain ⟨δ, d1, -, -, aux_sym_5663⟩ := F.aux_sym_3228 hα
      have hκ := aux_lem_13991 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.aux_lem_32856 (𝔲 := ⊥) (F.aux_eq_lem_12623 (D.mem a ha)).1 d1
      rw [aux_sym_5663 a (D.mem a ha)] at c
      have cl : (fun j => cond j (aux_sym_47 (κ i).1 b) b) ∈ closure (aux_sym_9431 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => aux_sym_2646 j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, aux_sym_1247.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (aux_sym_2030.aux_sym_1028 i).2 _ (by simpa [aux_sym_5475.AuxNs14] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (aux_sym_47 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (aux_sym_7901 (aux_sym_7901 (hα _) hκ) (aux_lem_7420 (hα _))) (by exact_mod_cast aux_sym_6691 i _ b hκ l1 aux_sym_1247) (F.aux_sym_3423 l1.1 (hα _)).1
        (by
          convert F.aux_mem_lem_79 hα D.mem (by rintro (_ | _); exacts [l1.1, aux_sym_1247.1]) cl using 1
          funext j; cases j
          · rfl
          · change aux_sym_47 _ (aux_sym_47 _ _) = aux_sym_47 _ (aux_sym_47 _ _)
            rw [← F.aux_eq_lem_6882 l1.1 (aux_sym_7901 (aux_sym_7901 (hα _) hκ) (aux_lem_7420 (hα _))) (hα _), inv_mul_cancel_right,
              F.aux_eq_lem_6882 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.aux_sym_79 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (aux_sym_2832.aux_sym_7570 _) (aux_sym_5663 P (D.mem P hP))).mp (((F.aux_sym_79 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine aux_lem_11961 (aux_lem_9933 (aux_lem_9933 (F.aux_lem_32856 (m true) (hα true)) (aux_sym_4629 γ)) (aux_lem_9174 (F.aux_lem_32856 (m false) (hα false)))) ?_
          simp only [aux_eq_lem_8186]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [aux_sym_192, F.aux_eq_lem_4093 (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, aux_sym_1323, aux_sym_1492⟩, aux_sym_4257⟩ := this
      exact no ⟨⟨𝔮, N, aux_sym_1323.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), aux_sym_1492⟩, aux_sym_4257⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← aux_eq_lem_740]
      exact aux_lem_12402 s2
    · have := of_matrix_lem_129 k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [aux_sym_7835] at this
      rw [sub_mul, mul_assoc B, aux_eq_lem_12303, mul_one] at this
      simp only [← aux_eq_lem_740, aux_eq_lem_15436]
      exact this
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := aux_lem_721 hW (fun i => aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : aux_sym_7292 g r M)) _
      fun i _ => aux_sym_3750 Γ (ρ true) (ρ true) (α true) (α true) A (aux_decl_677 ((ρ true (T i)).1 - 1)) K _ gen (aux_sym_9157 _) (aux_sym_9157 _)
        (hE.trans aux_sym_3652) (by
          rw [aux_eq_lem_4824, mul_sub, sub_mul, mul_one, aux_eq_lem_12303]
          exact aux_lem_804 (aux_lem_29361 (aux_lem_3376 ((aux_sym_8407 true).2 _ (.inr ⟨i, rfl⟩)).1 aux_lem_5066)) (aux_sym_8728 hE).2) (sh _) (sh _)
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans aux_sym_4440, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [aux_eq_lem_11791] at aux_sym_1186
    refine (aux_sym_1186 (fun L z => ∀ A, aux_sym_345 A ∈ aux_sym_10014 (submoduleDef_146 r) (aux_sym_2646 true p.2.1) → ∃ B, aux_sym_345 B ∈ aux_sym_10014 (submoduleDef_146 r) (aux_sym_2646 true p.2.1) ∧
      AuxNs1940 L (aux_sym_387 z A) B) (fun i aux_sym_1028 => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i aux_sym_1028 => aux_lem_26520
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i aux_sym_1028)⟩
    · by_contra ne
      obtain ⟨γ, N, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := e2 Γ ρ π _ (T i) _ D (aux_sym_2030.aux_sym_3790 i true).1 (aux_sym_2030.aux_sym_3790 i true).2 aux_sym_1028 a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => aux_iff_lem_2036.2 fun A hA => by_contra fun k => ne ((aux_ne_zero_lem_1145 aux_sym_2187 (z := aux_decl_677 ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from eq_of_ring_hom_lem_130 (Int.castRingHom ℚ) _, aux_eq_lem_14541])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, aux_sym_1323, aux_sym_1492.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), aux_sym_4257⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have aux_sym_10106 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← aux_eq_lem_1125, ← aux_eq_lem_11355]; exact aux_lem_2342 s2
    · rw [aux_eq_lem_14541]; exact k.2

end aux_sym_2832.aux_sym_7288.G
