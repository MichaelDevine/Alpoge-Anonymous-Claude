import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe13
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15
import Proofs.IntermediateField.IntermediateFieldMatrixTraceDefs2
import Proofs.MvPolynomial.MvpolyMatrixDet253
import Proofs.Matrix.MatrixFinrankSubmodule
import Proofs.Polynomial.PolyMatrixDetLe3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 aux_sym_9078.aux_sym_7320.T IntermediateField
open W (aux_sym_1830 AuxNs173)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable {g m N : ℕ} {τ τ' : aux_sym_3628 g} {V : Fin m → AuxNs196 g ℤ}
theorem aux_le_lem_7994 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {c : ℝ} (hc : 0 < c) (aux_sym_533 : g ≤ aux_sym_6930) (aux_sym_2847 : c⁻¹ ≤ aux_sym_6930) : ∃ C ≤ aux_sym_4729.A 3 aux_sym_6930, ∀ (τ : aux_sym_3628 g) (A : AuxNs196 g ℤ) (N : ℕ), AuxNs143 c τ → aux_sym_345 A ∈ aux_sym_8038 τ → aux_decl_777 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', aux_sym_9858⟩ := aux_lem_20946 g c hc aux_sym_6930 aux_sym_8675 aux_sym_533 aux_sym_2847
  obtain ⟨C, β', aux_sym_4813⟩ := aux_lem_13601 (aux_sym_6975 g) c' hc' _ (aux_sym_3620.aux_sym_6058.E aux_sym_8675 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_1244 aux_sym_8675 aux_sym_533)) β
  refine ⟨⌈C⌉₊, aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 ((Nat.ceil_le.2 β').trans_eq (aux_sym_3620.aux_eq_lem_9873 5 2 aux_sym_6930)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, aux_sym_7167, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 τ r.1
  replace aux_sym_7167 : _ = _ := aux_sym_7167
  have aux_sym_10170 : matrixDef_73 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have aux_sym_4775 := J_squared (Fin g) ℝ
  have ad : ∀ A : AuxNs196 g ℤ, matrixDef_73 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixDef_73 A)ᵀ * J _ ℝ) := fun A => by
    rw [← aux_sym_10170, show (matrixDef_73 A)ᵀ = matrixDef_73 Aᵀ from rfl, ← aux_eq_lem_13430, ← aux_eq_lem_13430]
    exact Matrix.map_neg _ (by simp) _
  have aux_sym_5336 : ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ aux_sym_8038 τ → aux_sym_345 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ aux_sym_8038 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [aux_eq_lem_6066, transpose_mul, transpose_mul] at this
    change _ = _
    rw [aux_eq_lem_6066, ad]
    have h_step_51152 : J (Fin g) ℝ * (aux_sym_822 τ)ᵀ + aux_sym_822 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (aux_sym_822 τ)ᵀ * aux_sym_4775 + aux_sym_4775 * aux_sym_822 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * aux_sym_7167 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixDef_73 A)ᵀ * aux_sym_7167 - h_step_51152 * (matrixDef_73 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have aux_sym_5555 : ∀ A : AuxNs196 g ℤ, aux_sym_345 A ∈ aux_sym_8038 τ → (aux_sym_9137 τ)⁻¹ * (matrixDef_73 A)ᵀ * aux_sym_9137 τ = matrixDef_73 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := aux_sym_5336 A h
    rw [aux_eq_lem_6066] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixDef_73 (-_)) aux_sym_4350.det_pos.ne'.isUnit, aux_sym_9137, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -aux_sym_4775 * (matrixDef_73 A)ᵀ * J (Fin g) ℝ * aux_sym_822 τ
  refine (aux_sym_4813 _ _ (N + 1) {A | aux_sym_345 A ∈ aux_sym_8038 τ ∧ aux_decl_777 A ≤ N} (aux_sym_9858 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨aux_sym_5336 A a1, le_of_eq_of_le ?_ a2⟩, (aux_sym_5555 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_sym_5555 A hA.1, ← aux_eq_lem_13430, ← aux_eq_lem_6066, T.trace_eq_lem_32, trace_eq_lem_29, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [aux_decl_777, aux_decl_777, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem submodule_le_lem_35 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (base : aux_sym_9078.auxDef_369) (aux_sym_4651 : auxDef_6398) {c : ℝ} (hc : 0 < c) (aux_sym_533 : g ≤ aux_sym_6930) (aux_sym_2847 : c⁻¹ ≤ aux_sym_6930) : ∃ κ ≤ aux_sym_4729.A 12 aux_sym_6930, ∀ (τ : aux_sym_3628 g) m (V : Fin m → AuxNs196 g ℤ) (N : ℕ), AuxNs143 c τ →
    (∀ k, aux_sym_345 (V k) ∈ aux_sym_8038 τ ∧ aux_decl_777 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    aux_sym_822 τ ∈ Submodule.span ℝ (Set.range fun k => matrixDef_73 (V k)) → ∃ N', AuxStruct232 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, h_step_39726, en⟩ := aux_le_lem_7994 aux_sym_8675 hc aux_sym_533 aux_sym_2847
  obtain ⟨b, h_step_6302, Z⟩ := aux_sym_2859.Z.aux_lem_2048 aux_sym_2859.aux_decl_167 (aux_sym_6975 g) _ (aux_sym_3620.aux_sym_6058.E aux_sym_8675 1) (aux_sym_3620.aux_sym_1244 aux_sym_8675 aux_sym_533)
  replace h_step_6302 := aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 (h_step_6302.trans_eq (aux_sym_3620.aux_eq_lem_9873 2 1 aux_sym_6930))
  obtain ⟨κ, h_step_31205, H⟩ := aux_sym_4651 g c hc aux_sym_6930 aux_sym_8675 aux_sym_533 aux_sym_2847
  replace h_step_31205 := aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 h_step_31205
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun τ m V N r h1 h2 h3 => ?_⟩
  clear h_step_39726 h_step_6302 h_step_31205
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (aux_lem_29848 g).2.1
  have ad : aux_sym_7570 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (aux_eq_lem_7561 aux_lem_29848 _ _).ge ⟨a2, (s2 _).2 ((aux_lem_18853 g).1 τ r.1).2.1⟩⟩
  have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
  have aux_sym_9368 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have t2 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔰) ((N + 2) ^ b) := by
    convert (Z N aux_sym_3759).2.1 _ (aux_sym_3693 aux_lem_18853 base (aux_decl_247 aux_lem_18853) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * aux_sym_345 _ + aux_sym_345 _ * A = 0
    rw [← zero_sub, aux_eq_lem_11200, T.aux_sym_9508, show aux_sym_345 (0 : AuxNs196 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, aux_sym_2941]
  obtain ⟨N', aux_sym_8407, aux_sym_6691⟩ := (H _ τ ((aux_lem_25793 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((aux_decl_80 C 1 aux_sym_9368).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, aux_sym_8407⟩,
    aux_sym_6691.trans (T.up aux_sym_9368 (by positivity) (T.up aux_sym_9368 (by positivity) le_rfl b) κ)⟩
theorem aux_sym_6211 (base : aux_sym_9078.auxDef_369) (g1 : auxDef_7294) (aux_sym_4651 : auxDef_6398) : aux_sym_4729.AuxNs4685.finrankDef_46 := fun g M c₁ aux_sym_1573 ht => by
  have aux_sym_8675 : aux_sym_4729.aux_sym_6058 c₁ := aux_sym_1573.aux_sym_7269
  have hM := aux_sym_1573.aux_sym_233
  have aux_sym_533 := aux_sym_1573.aux_sym_1786
  have hc : (0 : ℝ) < 1 / aux_sym_9078.N.aux_sym_27 g := one_div_pos.2 (by exact_mod_cast aux_sym_9078.N.aux_lt_lem_743 g)
  have aux_sym_2847 : (1 / aux_sym_9078.N.aux_sym_27 g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast aux_sym_1573.red.2.2
  have aux_sym_3555 : ∀ σ ∈ aux_sym_5808 g, ∃ γ : aux_sym_9078.aux_sym_5458 g, AuxNs143 (1 / aux_sym_9078.N.aux_sym_27 g) (aux_sym_9078.aux_sym_47 γ.1 σ) := fun σ h => (aux_sym_1573.red.1 σ h).imp fun _ => aux_sym_1573.red.2.1 _
  have b := aux_sym_1573.base
  generalize (1 / aux_sym_9078.N.aux_sym_27 g : ℝ) = c at hc aux_sym_2847 aux_sym_3555 b
  obtain ⟨M₂, aux_sym_1112, g1⟩ := g1 g
  obtain ⟨C, h_step_39726, en⟩ := aux_le_lem_7994 aux_sym_8675 hc aux_sym_533 aux_sym_2847
  obtain ⟨κ, h_step_6302, cs⟩ := submodule_le_lem_35 aux_sym_8675 base aux_sym_4651 hc aux_sym_533 aux_sym_2847
  obtain ⟨C', h_step_31205, aux_sym_8421⟩ := aux_lem_29138 aux_lem_15994 (aux_sym_3693 aux_lem_18853 base (aux_decl_247 aux_lem_18853)) (aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067) g M c _ b hM c₁ aux_sym_8675 aux_sym_1573.le.1 aux_sym_1573.le.2
  replace h_step_31205 := aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 h_step_31205
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have h_step_55954 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ aux_sym_4729.A 3 c₁ := by
    have := aux_sym_1573.le.1
    rw [adjoin.finrank aux_sym_2279, ← Polynomial.cyclotomic_eq_minpoly_rat (aux_lem_5273 hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have h_step_25527 : c₁ ≤ c₁ := le_rfl
  have h_step_17182 : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ aux_sym_4729.A 30 c₁ := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  have h_step_50722 : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ aux_sym_4729.A 30 c₁ :=
    fun N => by repeat' first | exact aux_sym_4729.AuxNs4685.aux_le_lem_56 aux_sym_8675 | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.up ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4685.aux_sym_4055 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_sym_7848 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_decl_331 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675
  clear h_step_39726 h_step_6302 h_step_31205 h_step_55954 h_step_25527 aux_sym_533 aux_sym_2847
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize aux_sym_4729.A 30 c₁ = ω at h_step_17182 h_step_50722
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : AuxNs196 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : AuxNs196 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : AuxNs196 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : aux_sym_4373 N τ V := ⟨hτ, fun k => ⟨show _ = _ from aux_eq_lem_6066 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [aux_eq_lem_6066]
      exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 (hA k).symm).trans (aux_eq_lem_13430 _ _))) _ hs).eq⟩
  have aux_sym_5049 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.aux_decl_297 (ι := Fin m × aux_sym_6975 g × aux_sym_6975 g) (C * (N + 1))
    (fun d (σ : aux_sym_3628 g) => aux_sym_4373 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.aux_sym_1952 hp
  obtain ⟨k₁, aux_sym_5336, aux_sym_5555⟩ := aux_sym_8421 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ aux_sym_1112 dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := aux_sym_3555 τ' mk.tgt
    obtain ⟨u', -, aux_sym_1850⟩ := (AuxNs6879.aux_sym_5002 aux_lem_18853 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.aux_sym_79 mk.tgt aux_sym_1850 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.aux_sym_307 (AuxNs6879.aux_sym_5002 aux_lem_18853) mk
    obtain ⟨V'', p''⟩ := p'.aux_sym_79 r.1 (fun n _ => (aux_sym_539 γ n).1) (fun n _ => ⟨1, (aux_sym_539 γ n).2.1⟩) fun φ h =>
      ⟨_, aux_sym_4629 γ mk.tgt h, fun n _ => (aux_sym_539 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := aux_sym_3555 τ hτ
  obtain ⟨N', n1, aux_sym_6544⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨aux_sym_4629 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [trace_eq_lem_59, trace_eq_lem_59, aux_eq_lem_16149 fun n _ => aux_eq_lem_2623 (aux_sym_539 γ n).2.1 (aux_sym_539 γ n).1 ((aux_sym_539 γ n).2.2 _) ((aux_sym_539 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.aux_lem_84 γ * V l - V l * T.aux_lem_84 γ * V k + aux_sym_5049 k l) * γ⁻¹.1) (by
      rw [T.aux_eq_lem_16387 aux_lem_15994 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixDef_73 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (aux_eq_lem_13430 _ _).trans (congrArg (· * _) (aux_eq_lem_13430 _ _))⟩)
  replace n1 := (aux_sym_10718 aux_lem_15994 aux_lem_27086 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_lem_15994 g
  rw [l1, l1, ← ((aux_sym_3490 _ (aux_sym_1247 γ).1).2 τ hτ).2.2 _ (aux_sym_1247 γ⁻¹).1, ← T.aux_sym_2869, T.aux_lem_84, aux_eq_lem_9282, (aux_sym_2187 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, aux_sym_9368, -⟩ := ht τ k₁ N' aux_sym_5336 n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, aux_sym_5336, aux_sym_5555.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (h_step_50722 N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.aux_sym_3091.mono (hs i).2 ?_⟩⟩
    have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
    have aux_sym_9368 : (2 : ℝ) ≤ N + 2 := by linarith
    have aux_sym_6360 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up aux_sym_9368 (by positivity) (le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)) _).trans (pow_le_pow_right₀ (by linarith) h_step_17182)
    have aux_sym_2778 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (aux_decl_80 (2 * C + 1) 1 aux_sym_9368) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 aux_sym_5555) y2 aux_sym_6360 (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_2778 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel aux_sym_5049 hs
    have le := aux_sym_9368.trans (((aux_lem_29848 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem aux_sym_1552 (hq : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_9078.aux_sym_6091.finsetCardDef_52 T) (good : aux_sym_3620.auxDef_1748) (aux_sym_6827 : aux_sym_3620.auxDef_13752) (eqn : aux_sym_3620.auxDef_9641) (ht : aux_sym_3620.auxDef_9219) :
    aux_sym_4729.AuxNs4685.aux_sym_3618 := fun g M hM hd => by
  have aux_sym_1573 := good g M hM hd
  obtain ⟨e1, -⟩ := aux_sym_6827 g M _ aux_sym_1573
  have lv : aux_sym_9078.aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, hq g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have h := ht g M _ lv ⟨aux_sym_1573.mono (aux_sym_3620.aux_le_lem_6896 30 _), e1, (eqn g M _ aux_sym_1573 lv).mono (aux_sym_3620.up le_rfl)⟩
  rw [aux_sym_3620.aux_eq_lem_9873, aux_sym_3620.aux_eq_lem_9873] at h
  exact ⟨aux_sym_1573.mono (aux_sym_3620.up le_rfl), h⟩
end aux_sym_6671.aux_sym_10278.T
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Complex
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 toR aux_sym_2941 aux_lem_18853 aux_lem_15994 aux_sym_9137 aux_sym_9136)
open W (aux_sym_1372 aux_sym_816 aux_sym_4831 aux_sym_2804 auxDef_194)
open aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_10665.Y (grw linearMapNormDef aux_lem_30529 aux_lem_12298 aux_sym_9676)
open aux_sym_10665.P (aux_eq_lem_10405)
open R (aux_sym_3178 aux_eq_lem_11820)
open H (aux_sym_1524 aux_sym_3093 G aux_sym_1963 aux_sym_3392 aux_lt_lem_1105 aux_sym_5029)
open N (complexDef_122)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_decl_416)
open scoped N.aux_sym_10325
theorem aux_sym_1098 (red : auxDef_12687) (sg : auxDef_2420) (up : auxDef_9595) : aux_sym_4729.AuxNs4685.normDef_26 := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h aux_sym_5344 Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := aux_eq_lem_13806 up s h one_pos
  obtain ⟨R, -, hR⟩ := aux_lem_173 (of_subgroup_lem_25 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using aux_sym_7565 h aux_sym_5344 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.aux_sym_5807 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (linearMapNormDef aux_sym_1524 (aux_decl_416 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, aux_sym_5270⟩ := aux_decl_818 L₀
  obtain ⟨C₀, c1, e⟩ := aux_sym_5344.aux_sym_2804
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, aux_sym_8244⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ aux_sym_8244
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, aux_sym_5663⟩ := u _ d3.2
  have aux_sym_5336 := (s2 (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a) (aux_sym_47 δ (aux_sym_47 γ y)) ⟨t, t0, aux_sym_47 δ x, Set.mem_image_of_mem _ a2, (aux_sym_10665.Y.eq_of_complex_lem_101 aux_sym_1524 (aux_decl_416 d2) a _).symm.subst
    (motive := fun Z => D.aux_sym_1065 Z _ _) (aux_sym_10665.Y.of_complex_lem_970 aux_sym_1524 (aux_decl_416 d2) a _ (a.aux_sym_1588.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have aux_sym_5555 := (aux_sym_5270 _ (aux_mem_lem_2394 ε' (aux_sym_1584 h m))).1 _ (s1 (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a))
  rw [← aux_sym_10665.P.aux_sym_10662, aux_sym_6529.AuxNs5161.aux_eq_lem_3502 H.aux_decl_458 (L.1 d3.1) m ((aux_iff_lem_1079.1 hf).2 _ d3.1 _ m), aux_sym_5663 y m, H.aux_sym_9005] at aux_sym_5336
  rw [aux_eq_lem_9802 L₀ _ (aux_sym_1584 h m)] at aux_sym_5555
  generalize aux_sym_4202 (aux_sym_9078.aux_sym_47 ε'.1 (τ y)) (S (linearMapNormDef aux_sym_1524 (aux_decl_416 d2) a)) = w at aux_sym_5336 aux_sym_5555
  haveI : Nonempty (aux_sym_9078.aux_sym_6119 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have aux_sym_6713 := aux_lt_lem_1105 m
  have n0 := (aux_sym_1584 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (aux_lem_612 (aux_sym_9136 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos aux_sym_6713 (p * k))
  calc _ = ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * (aux_sym_344 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * aux_decl_156 D y ^ (p * k) * w ^ (b * k) * (aux_sym_344 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (aux_sym_344 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right aux_sym_5336 (by rw [aux_sym_344]; positivity)
    _ = |C'| * ‖aux_sym_9136 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [aux_sym_344]; ring
    _ = _ := by rw [← e y (aux_sym_773 m)]; ring
end aux_sym_6671.aux_sym_10278.U
