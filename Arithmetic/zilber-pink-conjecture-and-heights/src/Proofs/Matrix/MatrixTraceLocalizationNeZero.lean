import Proofs.Matrix.MatrixDetSubgroup7
import Proofs.Matrix.MatrixFinsetSum2

set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxNs2791
open Matrix aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

lemma aux_lem_739 (f : AuxNs196 g ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ z : AuxNs196 g ℤ, aux_sym_345 z = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : aux_sym_6975 g × aux_sym_6975 g => f p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), of fun i j => z (i, j), ?_⟩
  ext i j
  simpa [aux_sym_345] using hz (i, j)
lemma aux_lem_12031 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := Matrix.map_mul (f := Int.castRingHom ℚ)
lemma trace_eq_lem_69 (A : AuxNs196 g ℤ) : (aux_sym_345 A).trace = (A.trace : ℤ) := by simp [aux_sym_345, trace]
lemma aux_decl_321 (aux_sym_2187 : aux_sym_6390) (𝔥 𝔨 : Lie g) : ∃ M : ℕ, 0 < M ∧ ∀ ε ε' : AuxNs196 g ℤ, AuxNs1940 M ε 1 → AuxNs1940 M ε' 1 →
    (∀ A ∈ 𝔥, aux_sym_345 ε * A * aux_sym_345 ε' ∈ 𝔨) → 𝔥 ≤ 𝔨 := by
  by_cases c : 𝔥 ≤ 𝔨
  · exact ⟨1, one_pos, fun _ _ _ _ _ => c⟩
  obtain ⟨A, hA, aux_sym_4⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨T, hT⟩ := ((aux_sym_2187 g).1 𝔨.toSubmodule).2
  obtain ⟨B, hB, t0⟩ : ∃ B ∈ T, (B * A).trace ≠ 0 := by
    by_contra! h; exact aux_sym_4 ((hT A).2 h)
  obtain ⟨a, a0, A', eA⟩ := aux_lem_739 A
  obtain ⟨b, aux_sym_3389, B', eB⟩ := aux_lem_739 B
  refine ⟨(B' * A').trace.natAbs + 1, Nat.succ_pos _, fun ε ε' h1 h2 h => (t0 ?_).elim⟩
  have z := (hT _).1 (h _ (eA ▸ 𝔥.smul_mem a hA)) B hB
  have z' : (B' * (ε * A' * ε')).trace = 0 := Int.cast_injective (α := ℚ) (by
    rw [← trace_eq_lem_69, aux_lem_12031, aux_lem_12031, aux_lem_12031, eB, smul_mul_assoc, trace_smul, z, smul_zero, Int.cast_zero])
  obtain ⟨C, hC⟩ := aux_sym_6397.aux_sym_4059.1 h1
  obtain ⟨C', hC'⟩ := aux_sym_6397.aux_sym_4059.1 h2
  generalize hM : (((B' * A').trace.natAbs + 1 : ℕ) : ℤ) = M at hC hC'
  simp only [hC, hC', add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul] at z'
  have t : (B' * A').trace = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := M)
    ⟨-((B' * (C * A')).trace + (B' * (A' * C')).trace + M * (B' * (C * A' * C')).trace), by linear_combination z'⟩
    (by rw [← hM, Int.natAbs_natCast]; omega)
  have := trace_eq_lem_69 (B' * A')
  rw [t, aux_lem_12031, eA, eB, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, Int.cast_zero] at this
  simpa [a0, aux_sym_3389] using this
lemma aux_lem_33209 (γ : aux_sym_5458 g) : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 := by
  rw [← aux_lem_12031, ← Submonoid.coe_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
lemma aux_lem_7557 {M : ℕ} (γ : aux_sym_5458 g) {δ : aux_sym_5458 g} (h : AuxNs1940 M δ.1 1) : AuxNs1940 M (γ * δ * γ⁻¹).1 1 := by
  obtain ⟨C, hC⟩ := aux_sym_6397.aux_sym_4059.1 h
  refine aux_sym_6397.aux_sym_4059.2 ⟨γ.1 * C * γ⁻¹.1, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hC, mul_add, add_mul, mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
    mul_smul_comm, smul_mul_assoc]; rfl
lemma aux_lem_17349 {M : ℕ} {δ : aux_sym_5458 g} (h : AuxNs1940 M δ.1 1) : AuxNs1940 M δ⁻¹.1 1 := by
  obtain ⟨C, hC⟩ := aux_sym_6397.aux_sym_4059.1 h
  refine aux_sym_6397.aux_sym_4059.2 ⟨-(δ⁻¹.1 * C), ?_⟩
  have : δ⁻¹.1 * δ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  rw [hC, mul_add, mul_one, mul_smul_comm] at this
  rw [smul_neg, ← sub_eq_add_neg]; exact eq_sub_of_add_eq this

theorem aux_sym_310 (red : auxDef_12687) (fin : auxDef_4529) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) : AuxNs383.AuxNs2791 := by
  intro g 𝔥 τ₀ adm
  obtain ⟨aux_sym_9307, -, -, dom, -⟩ := (aux_sym_9088 g τ₀).2.1 𝔥 adm
  obtain ⟨N, hN⟩ := (aux_sym_10256 g 𝔥 τ₀ aux_sym_9307).2.2.1
  obtain ⟨c, c0, red⟩ := red g
  have F := fin g c N c0
  choose M M0 hM using fun p : Lie g × Lie g => aux_decl_321 aux_sym_2187 p.1 p.2
  refine ⟨∏ p ∈ F.toFinset ×ˢ F.toFinset, M p, Finset.prod_pos fun p _ => M0 p, fun δ hδ τ hτ hτ' A hA => ?_⟩
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := aux_sym_1247 g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : aux_sym_5458 g), ∀ σ ∈ aux_sym_108 𝔥, AuxNs143 c (aux_sym_47 α.1 σ) → ∃ 𝔨 ∈ F.toFinset, ∀ X,
      X ∈ 𝔥 ↔ aux_sym_345 α.1 * X * aux_sym_345 α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := aux_sym_6849 g _ (a2 α).1
    obtain ⟨𝔨, aux_sym_4629⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ aux_sym_4629
    refine ⟨𝔨, F.mem_toFinset.2 ⟨f1 α rfl N hN, _, r, a1 _ _ ▸ (f2 σ hσ.1).1 ((aux_sym_9088 g σ).2.1 𝔥 ((dom σ).1 hσ)).1⟩, ?_⟩
    rw [← Matrix.inv_eq_left_inv (aux_lem_33209 α)]; exact aux_sym_4629
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555⟩ := k γ _ hτ' hγ
  obtain ⟨h_step_22272, aux_sym_3657, aux_sym_9236⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, aux_lem_12031, ((aux_sym_6438 _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have h_step_24808 : AuxNs1940 (M (h_step_22272, 𝔨)) δ.1 1 := fun i j => dvd_trans (Int.natCast_dvd_natCast.2
    (Finset.dvd_prod_of_mem M (Finset.mem_product.2 ⟨aux_sym_3657, aux_sym_5336⟩))) (hδ i j)
  have aux_sym_7848 : ∀ α β : aux_sym_5458 g, aux_sym_345 (α * β).1 = aux_sym_345 α.1 * aux_sym_345 β.1 := fun α β => aux_lem_12031 _ _
  have le := hM (h_step_22272, 𝔨) _ _ (aux_lem_7557 γ (aux_lem_17349 h_step_24808)) (aux_lem_7557 γ h_step_24808) fun X hX => by
    have i := aux_lem_33209 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (aux_sym_5555 _).1 ((aux_sym_9236 (aux_sym_345 (γ * δ)⁻¹.1 * X * aux_sym_345 (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, aux_sym_7848, mul_assoc] using this
  refine ⟨aux_sym_345 δ.1 * A * aux_sym_345 δ⁻¹.1, (aux_sym_5555 _).2 (by
    simpa only [_root_.mul_inv_rev, aux_sym_7848, mul_assoc] using le ((aux_sym_9236 A).1 hA)), ?_⟩
  have : aux_sym_833 δ = (aux_sym_345 δ.1).map (Rat.castHom ℝ) := by ext i j; simp [aux_sym_833, aux_sym_345]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, aux_lem_33209, mul_one]

end AuxNs383.AuxNs2791
