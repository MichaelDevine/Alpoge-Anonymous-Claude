import Proofs.Matrix.MatrixDetFinrankEqZero5
import Proofs.Polynomial.PolyMatrixSubmoduleEq2
import Proofs.Matrix.MatrixDetTraceEq8
import Proofs.Matrix.MatrixTraceSubmodule
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq11
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq7
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Matrix.MatrixFinrankSubmoduleMem2
import Proofs.Matrix.MatrixDetTrace7
import Proofs.Matrix.MatrixComplexFinsetEq9
import Proofs.Matrix.MatrixTraceSubmoduleEq2
import Proofs.Matrix.MatrixDetTraceEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 aux_sym_9078.aux_sym_7320.T IntermediateField
open W (aux_sym_1830 AuxNs173)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : aux_sym_3628 g} {V : Fin m → AuxNs196 g ℤ}

structure aux_sym_4373 (N : ℕ) (τ : aux_sym_3628 g) (V : Fin m → AuxNs196 g ℤ) : Prop where
  pt : τ ∈ aux_sym_5808 g
  en : ∀ k, aux_sym_345 (V k) ∈ aux_sym_8038 τ ∧ aux_decl_777 (V k) ≤ N
  ce : ∀ A : AuxNs196 g ℤ, (∀ k, A * V k = V k * A) → aux_sym_345 A ∈ aux_sym_8038 τ

theorem trace_eq_lem_59 (x : AuxNs196 g ℤ) : aux_decl_777 x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [aux_decl_777, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem aux_sym_4373.aux_sym_79 (h : aux_sym_4373 N τ V) (h' : τ' ∈ aux_sym_5808 g) {u u' : ℕ → AuxNs196 g ℤ} (aux_sym_1850 : ∀ n, 0 < n → AuxNs1940 n (u' n * u n) 1)
    (aux_sym_2765 : ∀ n, 0 < n → ∃ k : ℤ, AuxNs1940 n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (aux_sym_3262 : ∀ φ, aux_sym_345 φ ∈ aux_sym_8038 τ → ∃ ψ, aux_sym_345 ψ ∈ aux_sym_8038 τ' ∧ ∀ n, 0 < n → AuxNs1940 n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → AuxNs196 g ℤ, aux_sym_4373 N τ' V' := by
  classical
  choose V' v1 v2 using fun k => aux_sym_3262 _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (aux_sym_2859.aux_sym_5270 (aux_sym_6975 g)).2 (aux_sym_8038 τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [trace_eq_lem_59, trace_eq_lem_59, aux_eq_lem_16149 fun n n0 => aux_eq_lem_2623 (aux_sym_2765 n n0).choose_spec (aux_sym_1850 n n0) (v2 k n n0) (v2 k n n0)]
  have aux_sym_5555 : ∀ (t A : AuxNs196 g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [trace_eq_lem_36, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (aux_sym_2859.aux_sym_5270 (aux_sym_6975 g)).1 (Finset.univ.image fun p : Fin m × aux_sym_6975 g × aux_sym_6975 g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, aux_sym_5555] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.aux_sym_4059.2 ?_ : AuxNs1940 (e * n) _ _) p.2.1 p.2.2
    have aux_sym_7167 := T.aux_sym_4059.1 (aux_sym_1850 _ hp)
    have aux_sym_725 := T.aux_sym_4059.1 (v2 p.1 _ hp)
    have aux_sym_5151 := congrArg (aux_sym_27 (e * n)) (hA p.1)
    simp only [map_mul, map_one] at aux_sym_7167 aux_sym_725 aux_sym_5151 ⊢
    have aux_sym_4350 := mul_eq_one_comm.1 aux_sym_7167
    generalize aux_sym_27 (e * n) (u _) = a, aux_sym_27 (e * n) (u' _) = a', aux_sym_27 (e * n) (V _) = s, aux_sym_27 (e * n) (V' _) = s',
      aux_sym_27 (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← aux_sym_725, ← mul_assoc, aux_sym_7167, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * aux_sym_4350 * b - b * aux_sym_4350 * s' - aux_sym_5151) * a
  obtain ⟨ψ, aux_sym_1323, aux_sym_1492⟩ := aux_sym_3262 A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, aux_sym_1323, T.aux_sym_4059.2 ?_⟩
  have f2 := aux_lem_15829 (aux_sym_1492 _ hp)
  have aux_sym_2616 := aux_lem_15829 (aux_sym_1850 _ hp)
  replace a2 := T.aux_sym_4059.1 a2
  simp only [T.aux_sym_4059, map_mul, map_one] at f2 aux_sym_2616 a2
  rw [← mul_one (aux_sym_27 n ψ), ← mul_eq_one_comm.1 aux_sym_2616, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 aux_sym_2616,
    one_mul, mul_assoc, mul_eq_one_comm.1 aux_sym_2616, mul_one]

theorem aux_sym_4629 (γ : aux_sym_9078.aux_sym_5458 g) (hτ : τ ∈ aux_sym_5808 g) {φ : AuxNs196 g ℤ} (h : aux_sym_345 φ ∈ aux_sym_8038 τ) : aux_sym_345 (γ.1 * φ * γ⁻¹.1) ∈ aux_sym_8038 (aux_sym_9078.aux_sym_47 γ.1 τ) := by
  change _ = _ at h ⊢
  rw [aux_eq_lem_6066] at h ⊢
  rw [T.aux_eq_lem_16387 aux_lem_15994 γ hτ, aux_eq_lem_13430, aux_eq_lem_13430]
  linear_combination (norm := noncomm_ring) matrixDef_73 γ.1 * (aux_sym_822 τ * aux_eq_lem_446 γ * matrixDef_73 φ - matrixDef_73 φ * aux_eq_lem_446 γ * aux_sym_822 τ + h) * matrixDef_73 γ⁻¹.1
theorem aux_sym_539 (γ : aux_sym_9078.aux_sym_5458 g) (n : ℕ) : AuxNs1940 n (γ⁻¹.1 * γ.1) 1 ∧ AuxNs1940 n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, AuxNs1940 n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.aux_sym_4059.2 (by rw [T.aux_lem_84]), T.aux_sym_4059.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.aux_sym_4059.2 (by rw [mul_assoc _ _ γ.1, T.aux_lem_84, mul_one])⟩

theorem aux_sym_4373.aux_sym_1952 (h : aux_sym_4373 N τ V) (h' : aux_sym_4373 N τ' V) : τ' = τ := by
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (aux_lem_29848 g).2.2.2.1 (Set.range fun k => aux_sym_345 (V k))
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 τ h.pt
  obtain ⟨aux_sym_725, -, aux_sym_5151, -⟩ := (aux_lem_18853 g).1 τ' h'.pt
  have k := aux_lem_21089 (𝔩 := 𝔷) (Z := aux_sym_822 τ) (Y := aux_sym_822 τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.aux_sym_226 A
    refine ((aux_sym_8038 τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.aux_sym_5009 ?_)
    rw [T.aux_sym_2869, T.aux_sym_2869, e1, smul_mul_assoc, mul_smul_comm, (aux_sym_7014 A).1 hA _ ⟨k, rfl⟩])
    ((aux_sym_619 _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (aux_lem_18853 g).2.1 h'.pt h.pt ((aux_sym_4350.add aux_sym_5151).isUnit.mul_left_cancel ?_)
  rw [aux_sym_9137, aux_sym_9137]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (aux_sym_7167 - aux_sym_725 - k)

theorem aux_sym_6188 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : aux_sym_3628 g) (A : AuxNs196 g ℤ) (N : ℕ), AuxNs143 c τ → aux_sym_345 A ∈ aux_sym_8038 τ → aux_decl_777 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', aux_sym_9858⟩ := aux_lem_11003 g c hc
  obtain ⟨C, aux_sym_4813⟩ := aux_lem_3321 (aux_sym_6975 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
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

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : aux_sym_822 τ ∈ Submodule.span ℝ (Set.range fun k => matrixDef_73 (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => aux_sym_345 (V k)) ∧ aux_sym_822 τ ∈ aux_sym_9078.aux_sym_4713 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => aux_sym_345 (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => aux_sym_345 (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.aux_sym_2869 _ _).symm.trans ((congrArg aux_sym_345 (hV k l)).trans
      (T.aux_sym_2869 _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (aux_eq_lem_6066 (V k)).symm (aux_lem_33201 (Submodule.subset_span ⟨k, rfl⟩))

theorem aux_lem_20446 (base : aux_sym_9078.auxDef_369) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : aux_sym_3628 g) m (V : Fin m → AuxNs196 g ℤ) (N : ℕ), AuxNs143 c τ →
    (∀ k, aux_sym_345 (V k) ∈ aux_sym_8038 τ ∧ aux_decl_777 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    aux_sym_822 τ ∈ Submodule.span ℝ (Set.range fun k => matrixDef_73 (V k)) → ∃ N', AuxStruct232 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := aux_sym_6188 g hc
  obtain ⟨b, Z⟩ := aux_sym_2859.Z.aux_sym_619 aux_sym_2859.aux_decl_167 aux_sym_2859.Z.aux_sym_7014 (aux_sym_6975 g)
  obtain ⟨κ, H⟩ := aux_sym_4651 aux_lem_3471 (aux_lem_26356 aux_lem_18853 aux_lem_17026 aux_lem_3471 aux_lem_15465 aux_lem_22147 aux_lem_11003 aux_lem_3321) aux_sym_2859.Z.aux_sym_7014 g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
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

theorem aux_lem_29342 (base : aux_sym_9078.auxDef_369) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (g1 : auxDef_7294) (ht : aux_sym_7320.aux_sym_6091) : traceSubmoduleDef := fun g => by
  obtain ⟨c, hc, aux_sym_3555⟩ := aux_sym_3555 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, aux_sym_1112, g1⟩ := g1 g
  obtain ⟨C, en⟩ := aux_sym_6188 g hc
  obtain ⟨κ, cs⟩ := aux_lem_20446 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', aux_sym_8421⟩ := aux_sym_8421 aux_lem_15994 (aux_sym_3693 aux_lem_18853 base (aux_decl_247 aux_lem_18853)) (aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067) g M c 𝒯 b hM
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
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
  · refine ⟨Function.ne_iff.2 (aux_ne_zero_lem_848 b hτ), s, s0, fun i => W.aux_sym_3091.mono (hs i).2 ?_⟩
    have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
    have aux_sym_9368 : (2 : ℝ) ≤ N + 2 := by linarith
    have aux_sym_6360 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up aux_sym_9368 (by positivity) (le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)) _
    have aux_sym_2778 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (aux_decl_80 (2 * C + 1) 1 aux_sym_9368) _)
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

end aux_sym_6671.aux_sym_10278.T
