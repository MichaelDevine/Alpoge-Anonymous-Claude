import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.Matrix.MatrixComplexFinsetEq6
import Proofs.Matrix.MatrixTraceSubmoduleEq10
import Proofs.Matrix.MatrixComplexFinsetIff
import Proofs.Matrix.MatrixSubmoduleRingHomEq11
import Proofs.Matrix.MatrixDetTraceEq31
import Proofs.Matrix.MatrixDetSubmoduleEq53
import Proofs.Matrix.MatrixTraceFinrankEq5
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aux_lem_22248 : aux_sym_6662.submoduleCardSumDef_2 := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, aux_sym_3783, he⟩ := ((AuxNs4753.aux_sym_1352 κ).add (AuxNs4753.aux_sym_1352 (Option κ))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨e, aux_sym_3783, fun ι N A b h => ?_⟩
  have h0 : (aux_sym_1352 κ N : ℤ) + aux_sym_1352 (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := aux_sym_3958 A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := aux_sym_3958 (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [aux_decl_329, dotProduct, hx]) none
      simp [aux_decl_329, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end aux_sym_2832.aux_sym_6390
end
section
set_option linter.deprecated false
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
variable {g r : ℕ}
theorem aux_lem_16560 {c e : ℕ} {f : ℕ → ℕ} (h : AuxNs4753 e f) (k : c + 2 ≤ e) (n : ℕ) : AuxNs4753 (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((AuxNs4753.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem aux_lem_30469 : auxDef_12811 := fun g R₀ hR hg => by
  have c1 : Fintype.card (aux_sym_6975 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, AuxNs4753 ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : AuxNs196 g ℚ), aux_sym_10453 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, aux_sym_10453 (f X) α ∧ aux_sym_10453 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * aux_decl_62 ℚ (fun _ : Fin 1 => j) = t • aux_decl_62 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, AuxNs4753.aux_decl_6.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, aux_lem_22503 (aux_sym_6390.matrix_lem_126.mono a.aux_sym_233) a.aux_sym_233, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact aux_lem_16560 hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, aux_sym_10106, h7⟩ := ih X ε a b c
      obtain ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, ⟨t, aux_sym_5270, aux_sym_4183⟩, aux_sym_7150⟩ : ∃ β β' : AuxNs196 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ aux_sym_10453 ((F (g + g))^[7] (f X)) β ∧ aux_sym_10453 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * aux_decl_62 ℚ (fun _ : Fin 1 => i) = t • aux_decl_62 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * aux_decl_62 ℚ (fun _ : Fin 1 => j) = aux_decl_62 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_lem_14215 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((aux_lem_22503 (aux_sym_6390.matrix_lem_126.mono h3.aux_sym_233) h3.aux_sym_233).aux_sym_60 (g + g) h3)
          refine ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 aux_sym_5555, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at aux_sym_4183
            rw [aux_sym_4183, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact aux_sym_7150 j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_lem_14215 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, ⟨1, .inr rfl, by rw [aux_sym_4183, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; aux_sym_7150 j t (fun e => hi (e ▸ hj)) ht⟩
      have h_step_35667 : ∀ A : AuxNs196 g ℚ, aux_sym_10453 (f X) A → aux_sym_10453 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have aux_sym_9378 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose aux_sym_5336
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have aux_sym_7587 : ∀ M : AuxNs196 g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, aux_sym_5555, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [aux_sym_5336, mul_assoc, aux_sym_5555, mul_one])) h1, β * η * β',
        (aux_sym_3657.mul c1 (h_step_35667 _ h2)).up _, (aux_sym_3657.mul c1 (h_step_35667 _ h3)).mul c1 (aux_sym_9236.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, aux_sym_7587]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, aux_sym_5336, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, aux_sym_9378]
        simp only [mul_assoc]
      · simp only [mul_assoc, aux_sym_7587, aux_sym_10106]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, aux_sym_5270, aux_sym_4183⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, aux_sym_7150 j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← aux_sym_7150 j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 aux_sym_5555, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, aux_sym_2847, hc⟩ := ((AuxNs4753.const (g + g + 2)).mul (hf.mul hf)).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, aux_sym_2847, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, aux_sym_10106, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((eq_of_matrix_lem_68 _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [aux_decl_62, Matrix.one_apply, h] using this
    · have := congrFun₂ ((eq_of_matrix_lem_68 _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [aux_decl_62, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (aux_decl_62 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((aux_lem_22503 ((aux_lem_19981 _).mono h2.aux_sym_233) h2.aux_sym_233).aux_sym_79.mul c1 h2).mono (hc X), ?_⟩
  · rw [aux_eq_lem_11360, transpose_transpose, mul_assoc, aux_eq_lem_5963 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (aux_eq_lem_15092 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, aux_sym_10106, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end aux_sym_2832.aux_sym_6662
end
section
set_option linter.deprecated false
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_mem_lem_411 (fr : aux_sym_7320.Frame) (aux_sym_3555 : auxDef_4536) (g R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (hg : g ≤ R₀) : ∃ f, AuxNs4753 (aux_sym_3620.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, aux_sym_10647 D α →
    ∃ γ : aux_sym_5458 g, aux_sym_5701 (f D) (aux_sym_345 γ.1 * α) := by
  obtain ⟨c₀, aux_sym_3389, c0, red⟩ := aux_sym_3555 g R₀ hR hg
  obtain ⟨c, aux_sym_8407, hc, aux_sym_9858⟩ := aux_lem_20946 g c₀ c0 _ (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hg) aux_sym_3389
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_8407
  replace aux_sym_8407 := Nat.ceil_le.2 aux_sym_8407
  refine ⟨_, ((AuxNs4753.const (Fintype.card (aux_sym_6975 g))).mul (((AuxNs4753.const (Fintype.card (aux_sym_6975 g))).mul ((AuxNs4753.const 1).mul
    (AuxNs4753.aux_decl_6.mul (AuxNs4753.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (aux_sym_3620.aux_sym_302 (k := 3) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : aux_sym_3628 g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : aux_sym_3628 g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : aux_sym_3628 g) ∈ aux_sym_5808 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := aux_lem_16410 hD γ.1 1
  rw [aux_eq_lem_9282, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize aux_sym_345 γ.1 * α = A at *
  obtain ⟨aux_sym_1531, W, hW⟩ := aux_lem_16410 s2 (J _ ℤ) (J _ ℤ)
  rw [aux_sym_9508] at hW
  have tm : ∀ A B : AuxNs196 g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have aux_sym_7858 : aux_sym_9137 (complexDef_601 A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [aux_sym_9137, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show aux_sym_822 (I • 1 : aux_sym_3628 g) = J _ ℝ by simp [aux_sym_822, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact aux_sym_7288.G.matrix_eq_lem_314), aux_lem_970 s1,
      ← show toR (J _ ℚ) = J _ ℝ from aux_sym_7288.G.aux_eq_lem_13394 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, aux_sym_3055, aux_sym_2416, -⟩, -⟩ := aux_sym_9858 _ hγ
  have aux_sym_9490 := fun x => ((fr.aux_sym_9303 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [aux_sym_7858] at aux_sym_2416 aux_sym_9490
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have aux_sym_6384 := aux_lem_20981 (D := 1) one_pos (by simpa using aux_lem_29001 (g := g))
  refine (aux_sym_6384.mul fun x y => ?_).mul aux_sym_6384
  have D1 : (0 : ℝ) < D := by exact_mod_cast aux_sym_1531
  have aux_sym_755 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have aux_sym_8407 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have aux_sym_6595 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [aux_sym_755, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (aux_sym_9490 x)
    rw [aux_sym_6595] at this ⊢
    exact_mod_cast this
  have aux_sym_6691 := fun x => (le_mul_of_one_le_right hc.le (aux_sym_8407 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (aux_sym_2416 x x)) (sq_nonneg _)))
  have aux_sym_5404 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (aux_sym_2416 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (aux_sym_3055 (.inr i))).2 (aux_sym_6691 (.inr i))
    · exact (le_mul_inv_iff₀ (aux_sym_3055 (.inr i))).1 (aux_sym_6691 (.inl i))
  have aux_sym_9087 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← aux_sym_755] at aux_sym_9087
  have aux_sym_7089 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left aux_sym_9087 (sq_nonneg c)]) D1.le).2
  have aux_sym_4226 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 aux_sym_7089).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast aux_sym_4226
theorem aux_lem_3210 (aux_sym_3555 : auxDef_4536) : Ext → auxDef_14220 := by
  rintro ⟨fr, -, -, ⟨m1, aux_sym_1112, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := aux_mem_lem_411 fr aux_sym_3555 g R₀ hR hg
  have aux_sym_3389 := le_refl (aux_sym_3620.E 4 R₀)
  obtain ⟨e, aux_sym_3783, he⟩ := (AuxNs4753.aux_decl_6.mul ((hf.add (.const 1)).add (((AuxNs4753.const (Fintype.card (aux_sym_6975 g))).mul
    ((AuxNs4753.const (Fintype.card (aux_sym_6975 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (aux_sym_6975 g) * (Fintype.card (aux_sym_6975 g) * (1 * 1) * 1)))))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 4) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨e, aux_sym_3783, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((aux_sym_1112 g r).1 ℚ).1 α).1 hα
  obtain ⟨aux_sym_1531, X, x1, aux_sym_9368⟩ := iff_of_matrix_lem_14.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (iff_of_matrix_lem_14.2 ⟨aux_sym_1531, X, x1, ((iff_of_matrix_lem_11 x1).1 aux_sym_9368).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : aux_sym_2832.aux_sym_8656 g r ℤ, aux_sym_5701 1 (b'.map Int.cast + aux_sym_345 γ₀.1 * b) :=
    ⟨of fun i j => -round ((aux_sym_345 γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (aux_sym_1112 g r).2.2.2 γ₀ b' _ ((hc.add ((aux_sym_6390.aux_lem_19593 (m1 := m1) (v := b'.map Int.cast)
    (v' := aux_sym_345 γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, aux_sym_3129, y⟩ := iff_of_matrix_lem_14.1 (aux_lem_16410 hD γ.1 1)
  rw [aux_eq_lem_9282, mul_one] at y
  rw [h3, (((aux_sym_1112 g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := (iff_of_matrix_lem_11 aux_sym_3129).1 y
  have aux_sym_6384 := aux_sym_5701.mul (A := _ᵀ) (fun i j => h2 j i) (aux_lem_20981 (D := 1) one_pos (by simpa using aux_lem_29001 (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine aux_sym_8780.2 ⟨D, aux_sym_1531, d1, (iff_of_matrix_lem_11 d1).2 ⟨(aux_lem_15982 aux_sym_2778 h1).mono (le _ (by omega)), (aux_lem_15982 y2 h2).mono (le _ (by omega)),
    (aux_lem_15982 h_step_28263 fun i j => (abs_neg _).trans_le (aux_sym_6384.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (aux_lem_15982 aux_sym_9215 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact aux_le_lem_6924 (h4 i j) (aux_sym_6384.mul h2 i j)
theorem aux_lem_6414 : Ext → auxDef_5463 → auxDef_14220 → auxDef_3982 := by
  rintro ⟨fr, -, -, ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, -, aux_sym_4723, -⟩, -⟩ aux_sym_629 aux_sym_6672 g r R₀ hR hg hr
  obtain ⟨c, aux_sym_3389, aux_sym_6672⟩ := aux_sym_6672 (g + g) (r + r) _ (hR.E 1) (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))) (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_3389
  have k := AuxNs4753.const (Fintype.card (aux_sym_6975 ((g + g) + (r + r))))
  have p := (AuxNs4753.aux_decl_6.add (.const 2)).pow c
  obtain ⟨e, aux_sym_3783, he⟩ := (k.mul ((k.mul (p.mul .aux_decl_6)).mul (k.mul ((k.mul ((AuxNs4753.const 1).mul p)).mul (.const 1))))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 6) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨e, aux_sym_3783, fun α α' D 𝔲 Y T T' h h' ⟨aux_sym_1531, Z, aux_sym_5944⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, aux_sym_6544, ⟨δ, hδ, aux_sym_1186⟩, aux_sym_9071⟩ => ?_⟩
  have hμ := aux_lem_12138 h h'
  have h_step_24211 := aux_sym_6390.det_lem_19 hμ
  have aux_sym_3191 : ∀ {A : AuxNs196 (g + r) ℚ}, aux_decl_405 A → aux_sym_2832.toC A * (aux_sym_2832.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (aux_sym_6390.det_lem_19 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r, complexDef_601 (aux_sym_5776 α α') (aux_sym_2836 T T') = aux_sym_2836 (complexDef_601 α T) (complexDef_601 α' T') :=
    fun T a T' a' => by
      obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_3185 g r T a).2.2.2 α h
      obtain ⟨aux_sym_5404, aux_sym_9087, -⟩ := (aux_sym_3185 g r T' a').2.2.2 α' h'
      have c1 := ((aux_sym_629 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((aux_sym_629 g r g r).1 _ _).1.2 ⟨aux_sym_8407, aux_sym_5404⟩
      obtain ⟨aux_sym_7089, aux_sym_4226, -⟩ := (aux_sym_3185 _ _ _ c1).2.2.2 _ hμ
      refine aux_lem_13777 aux_sym_3185 aux_sym_7089 c2 ?_
      rw [aux_sym_4226, ((aux_sym_629 g r g r).1 _ _).2.2 c1, ((aux_sym_629 g r g r).1 _ _).2.2 c2, aux_sym_6691, aux_sym_9087,
        show aux_sym_2832.toC (aux_sym_5776 α α') = aux_sym_5776 (aux_sym_2832.toC α) (aux_sym_2832.toC α') from eq_of_ring_hom_lem_77 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := aux_sym_5776 (aux_sym_2832.toC α)⁻¹ (aux_sym_2832.toC α')⁻¹) (by rw [aux_eq_lem_1489, aux_sym_3191 h, aux_sym_3191 h', aux_eq_lem_3011]), aux_eq_lem_1489, aux_eq_lem_1489]
  obtain ⟨hT, hT'⟩ := ((aux_sym_629 g r g r).1 _ _).1.1 aux_sym_6544.1
  obtain ⟨h_step_15204, aux_sym_4629⟩ := aux_sym_6390.exists_of_det_lem_2 h_step_24211 𝔮
  have aux_sym_9054 : aux_sym_10647 D (aux_sym_5776 α α') := ⟨aux_sym_1531, aux_sym_5776 Z Z', (eq_of_ring_hom_lem_77 (Int.castRingHom ℚ) _ _).trans (by
    erw [aux_sym_5944, hZ']; rw [aux_eq_lem_4751, aux_eq_lem_4751, aux_sym_7291, aux_sym_7291, smul_add])⟩
  have hν := aux_lem_23640 hμ ((aux_sym_1112 _ _).2.2.1 _ (aux_sym_7288.G.aux_lem_7420 hδ)).1
  obtain ⟨γ, hγ, aux_sym_10448⟩ := aux_sym_6672 _ D hν (by simpa only [aux_eq_lem_9282, one_mul] using aux_lem_16410 aux_sym_9054 1 δ⁻¹.1)
  obtain ⟨E, aux_sym_5432, -, ib⟩ := aux_sym_8780.1 (aux_sym_10448.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨h_step_15204, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((aux_sym_4723 _ _ _ hμ).2.2.2 _ _ aux_sym_4629).2.2 _ aux_sym_6544.1).2.1 aux_sym_6544,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← aux_sym_6390.eq_of_det_lem_62 h_step_24211 A] at hA ⊢
    show aux_sym_6390.auxDef_9545 (aux_sym_5776 α α') ((aux_sym_5776 α α')⁻¹ * A * aux_sym_5776 α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (aux_sym_1186 ((aux_sym_4629 _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show aux_sym_5776 α α' * A * (aux_sym_5776 α α')⁻¹ ∈ Submodule.span ℚ _
    have aux_sym_10280 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_5432.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero aux_sym_10280 aux_sym_10280)).1 (Submodule.subset_span ⟨h_step_15204.smul_mem _ ((aux_sym_4629 A).1 a1), ?_⟩)
    obtain ⟨B', aux_sym_8407, aux_sym_6691⟩ := ((ib.mul (aux_sym_6390.aux_sym_4484.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((aux_lem_29001.mul ib.aux_sym_79).mul aux_lem_29001).aux_sym_191).mono (he (D + N))
    refine ⟨B', aux_sym_8407, aux_sym_6691.trans ?_⟩
    have h_step_46040 := aux_sym_6390.det_lem_19 ((aux_sym_1112 _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← aux_lem_970 (aux_lem_23640 ((aux_sym_1112 _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, aux_sym_6390.aux_eq_lem_16242, aux_sym_6390.aux_eq_lem_16242, inv_inv,
      ← aux_sym_6390.aux_eq_lem_16242 δ]
    show _ = _ * ((E * E : ℚ) • (aux_sym_5776 α α' * A * (aux_sym_5776 α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_step_46040]
  · rw [← (((aux_sym_4723 _ _ _ h).2.2.2 _ _ ((aux_sym_4723 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨aux_sym_8407, -, aux_sym_6691⟩ := (aux_sym_3185 g r T₁ h1).2.2.2 _ (aux_sym_4723 _ _ _ h').1
    have aux_sym_5404 := aux_sym_6691 _ h'
    rw [mul_nonsing_inv _ (aux_sym_6390.det_lem_19 h'), ((fr.hL2 _).2.2.1 _).1] at aux_sym_5404
    rw [aux_sym_5404, ← (((aux_sym_4723 _ _ _ h').2.2.2 _ _ ((aux_sym_4723 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, aux_sym_9071 T₀ h0 _ aux_sym_8407 ?_, rfl⟩
    have aux_sym_9087 := (((aux_sym_4723 _ _ _ (aux_sym_4723 _ _ _ hμ).1).2.2.2 _ _ (aux_sym_6390.aux_lem_2776 h_step_24211 aux_sym_4629)).2.2 _ ad.1).2.1 ad
    rwa [aux_sym_5404, ← act _ h0.1 _ aux_sym_8407, ← ((aux_sym_3185 _ _ _ (((aux_sym_629 g r g r).1 _ _).1.2 ⟨h0.1, aux_sym_8407⟩)).2.2.2 _ hμ).2.2 _ (aux_sym_4723 _ _ _ hμ).1,
      nonsing_inv_mul _ h_step_24211, ((fr.hL2 _).2.2.1 _).1] at aux_sym_9087
end aux_sym_2832.aux_sym_6662
end
section
set_option linter.deprecated false
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem card_lem_16 {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ aux_sym_2941 A) :
    AuxNs2290 𝔰.toSubmodule (Fintype.card (aux_sym_6975 g) * (1 * 1) + Fintype.card (aux_sym_6975 g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : aux_sym_6975 g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact aux_sym_6390.iff_of_matrix_lem_27.2 fun i j => aux_sym_6390.iff_of_matrix_lem_27.1 (((aux_sym_6390.aux_lem_32845 i j).aux_sym_79.mul aux_lem_29001).add (aux_lem_29001.mul (aux_sym_6390.aux_lem_32845 i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem aux_le_lem_1566 (fr : aux_sym_7320.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (aux_sym_3389 : c₀⁻¹ ≤ aux_sym_3620.E 1 R₀) : ∃ f, AuxNs4753 (aux_sym_3620.E 10 R₀) f ∧ ∀ τ : aux_sym_3628 g, AuxNs143 c₀ τ →
    ∀ D P, AuxNs61 (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', aux_sym_8407, hc', aux_sym_9858⟩ := aux_lem_20946 g c₀ c0 _ (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hg) aux_sym_3389
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_8407
  have hc := lt_min hc' one_pos
  obtain ⟨C, aux_sym_6691, aux_sym_4813⟩ := aux_lem_13601 (aux_sym_6975 g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (aux_sym_3620.aux_sym_302 (k := 3) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))) (aux_sym_3620.aux_decl_526 (k := 3) hR
    ((aux_sym_3620.AuxNs1116.aux_sym_2072 (aux_sym_3620.aux_le_lem_6840 aux_sym_8407 (hR.E 3).aux_le_lem_125) (by positivity)).aux_lem_38 aux_sym_3620.Le.aux_sym_373))
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_6691
  replace aux_sym_6691 := Nat.ceil_le.2 aux_sym_6691
  refine ⟨_, ((AuxNs4753.const ⌈C⌉₊).mul ((AuxNs4753.aux_decl_6.mul (AuxNs4753.aux_decl_6.mul (.const (Fintype.card (aux_sym_6975 g × Fin r))))).add (.const 1))).mono (aux_sym_3620.aux_sym_302 (k := 9) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.aux_sym_6639 _ (Fin r) _ _ _ hc ((fr.aux_sym_6639 _ (Fin r) _ _ _ hc' (aux_sym_9858 τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (aux_sym_9137 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = aux_sym_2926 (Fin r) (aux_sym_9137 τ) from kronecker_one _] at w
  have u : IsUnit (aux_sym_2926 (Fin r) (aux_sym_9137 τ)).det := isUnit_det_of_right_inverse (B := aux_sym_2926 (Fin r) (aux_sym_9137 τ)⁻¹) (by
    rw [← aux_eq_lem_12757, mul_nonsing_inv _ (by rw [((fr.aux_sym_9303 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), aux_eq_lem_3015])
  have tm : ∀ A B : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, matrixDef_73 (A * B) = matrixDef_73 A * matrixDef_73 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg matrixDef_73 h.2.1
  have h3 := congrArg matrixDef_73 h.2.2.1
  have h4 : aux_sym_2926 (Fin r) (aux_sym_822 τ) * aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P) = aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P) * aux_sym_2926 (Fin r) (aux_sym_822 τ) := h.2.2.2
  rw [show aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P) = matrixDef_73 P by ext; simp [aux_sym_2859.aux_sym_4062, aux_sym_2859.aux_sym_3395, matrixDef_73]] at h4
  rw [tm, show matrixDef_73 ((D : ℤ) • P) = (D : ℝ) • matrixDef_73 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show matrixDef_73 (aux_sym_2926 (Fin r) (J (Fin g) ℤ)) = aux_sym_2926 (Fin r) (J (Fin g) ℝ) from (eq_of_ring_hom_lem_52 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show matrixDef_73 Pᵀ = (matrixDef_73 P)ᵀ from rfl] at h3
  have h5 : (matrixDef_73 P)ᵀ * aux_sym_2926 (Fin r) (aux_sym_9137 τ) = aux_sym_2926 (Fin r) (aux_sym_9137 τ) * matrixDef_73 P := by
    rw [aux_sym_9137, aux_eq_lem_1273, aux_eq_lem_12757, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have aux_sym_1531 : (0 : ℝ) < D := by exact_mod_cast h.1
  have aux_sym_10106 := trace_lem_5 (e := (D : ℝ)⁻¹ • matrixDef_73 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ aux_sym_1531.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ aux_sym_1531] at aux_sym_10106
  have := aux_sym_4813 _ _ (D * (D * Fintype.card (aux_sym_6975 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left aux_sym_10106 aux_sym_1531.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem aux_lem_3440 (aux_sym_3555 : auxDef_4536) : Ext → matrixSubmoduleDef_10 := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, aux_sym_3389, c0, red⟩ := aux_sym_3555 g R₀ hR hg
  obtain ⟨f, hf, H⟩ := aux_le_lem_1566 fr g r c0 R₀ hR hg hr aux_sym_3389
  have aux_sym_8407 := le_refl (aux_sym_3620.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, aux_sym_3490, -⟩ := fr.aux_sym_2854 g
  obtain ⟨f', hf', H'⟩ : ∃ f', AuxNs4753 (aux_sym_3620.E 10 R₀) f' ∧ ∀ U N, AuxNs2290 U N → AuxNs4273 (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((AuxNs4753.aux_sym_1352 (aux_sym_6975 g × aux_sym_6975 g)).comp (AuxNs4753.aux_decl_6.add (.const (Fintype.card (aux_sym_6975 g) * (1 * 1) + Fintype.card (aux_sym_6975 g) * (1 * 1))))).mono
      (aux_sym_3620.aux_sym_302 (k := 9) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), fun _ _ hU => aux_sym_6390.aux_lem_6833 (hU.aux_decl_208 (card_lem_16 s1))⟩
  have k := AuxNs4753.const (Fintype.card (aux_sym_6975 g))
  obtain ⟨e, aux_sym_3783, he⟩ := ((hf'.comp ((k.mul ((AuxNs4753.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((AuxNs4753.aux_sym_1352 (aux_sym_6975 g × Fin r)).comp (hf.add (AuxNs4753.aux_decl_6.mul (.const 1))))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 10) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨e, aux_sym_3783, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := aux_lem_12772 fr.hL2 hτ h γ
  have aux_sym_7081 : ∀ A B : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, aux_sym_2859.aux_sym_3395 (A * B) = aux_sym_2859.aux_sym_3395 A * aux_sym_2859.aux_sym_3395 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have aux_sym_10669 : ∀ A : AuxNs196 g ℤ, aux_sym_2859.aux_sym_3395 (aux_sym_2926 (Fin r) A) = aux_sym_2926 (Fin r) (aux_sym_345 A) := fun A => eq_of_ring_hom_lem_52 A (Int.castRingHom ℚ)
  have aux_sym_7635 : aux_sym_2926 (Fin r) (aux_sym_345 γ⁻¹.1) * aux_sym_2926 (Fin r) (aux_sym_345 γ.1) = 1 := by
    rw [← aux_eq_lem_12757, ← aux_sym_6390.aux_eq_lem_16242, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), aux_eq_lem_3015]
  have aux_sym_4725 : ∀ w, aux_sym_4831 D (aux_sym_2926 (Fin r) γ.1 * P * aux_sym_2926 (Fin r) γ⁻¹.1) (aux_sym_345 γ.1 * w) ↔ aux_sym_4831 D P w := fun w => by
    rw [aux_sym_4831, aux_sym_4831, ← aux_eq_lem_8763, mulVec_mulVec, aux_sym_7081, aux_sym_7081, aux_sym_10669, aux_sym_10669, mul_assoc, aux_sym_7635, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (aux_sym_2926 (Fin r) (aux_sym_345 γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (aux_sym_2926 (Fin r) (aux_sym_345 γ⁻¹.1)), aux_sym_7635, one_mulVec] using this
  generalize aux_sym_2926 (Fin r) γ.1 * P * aux_sym_2926 (Fin r) γ⁻¹.1 = P' at h' aux_sym_4725
  have ib : aux_sym_4484 (f D) (aux_sym_2859.aux_sym_3395 P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := aux_sym_3490 (Set.range fun p : Fin r × Fin r => (aux_sym_2859.aux_sym_3395 P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at aux_sym_7014 aux_sym_619
  let ψ : aux_sym_2832.aux_sym_8656 g r ℚ →ₗ[ℚ] (aux_sym_6975 g × Fin r → ℚ) := toLin' (aux_sym_2859.aux_sym_3395 P' - (D : ℚ) • 1) ∘ₗ (matrixLinearMapDef_14 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ aux_sym_4831 D P' w := fun w => by
    show (aux_sym_2859.aux_sym_3395 P' - (D : ℚ) • 1) *ᵥ aux_sym_5049 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, aux_sym_4831]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    aux_sym_6390.of_matrix_lem_315 (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : aux_sym_6975 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((aux_sym_2859.aux_sym_3395 P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((aux_sym_2859.aux_sym_3395 P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (aux_sym_7014 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    aux_sym_6390.of_matrix_lem_315 (aux_sym_6390.aux_lem_6833 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (aux_sym_4725 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(aux_sym_619 _).2 ((aux_iff_lem_916 _ (aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P'))).1 h'.2.2.2), (s2 _).2 ((fr.aux_sym_9303 g).1 _ hγ.1).2.1⟩
  · rw [aux_sym_4831, ← aux_eq_lem_8763, mulVec_mulVec, ← (aux_iff_lem_916 _ _).2 ((aux_sym_7014 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact aux_sym_6390.iff_of_matrix_lem_27.2 fun i j => aux_sym_6390.iff_of_matrix_lem_27.1 (((aux_sym_6390.aux_lem_32845 i j).mul (ib.sub' (·, p.1) (·, p.2))).aux_sym_60
      ((ib.sub' (·, p.1) (·, p.2)).mul (aux_sym_6390.aux_lem_32845 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine aux_sym_6390.iff_of_matrix_lem_27.2 fun i j => (aux_sym_6390.iff_of_matrix_lem_27.1 (ib.aux_sym_60 (aux_sym_6390.matrix_lem_126.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((aux_sym_2859.aux_sym_3395 P' - (D : ℚ) • 1) *ᵥ aux_sym_5049 (single i j 1)) p
    rw [show aux_sym_5049 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [aux_sym_5049, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end aux_sym_2832.aux_sym_6662
end
section
namespace aux_sym_2832.aux_sym_6662
open Matrix aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem aux_lem_4700 (l1 : AuxNs382) : submoduleDef_77 := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (aux_sym_6975 g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), fun τ hτ B Y hB aux_sym_5952 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : aux_sym_2832.aux_sym_8656 g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := aux_sym_5404.setFinite.fintype
  have aux_sym_3546 : Fintype.card b ≤ n := aux_sym_5404.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z aux_sym_7014 aux_sym_619 using fun l : b => (aux_sym_8407 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (aux_sym_6975 g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = aux_sym_5049 (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, aux_sym_5049, hC, ← aux_sym_619, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = aux_sym_5049 w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, aux_sym_6691]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg aux_sym_5049 h)
  have aux_sym_10146 : ∀ y ∈ aux_sym_9204 ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = aux_sym_5049 y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, aux_sym_5049] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => aux_sym_10146 _ (aux_sym_5952 _ (aux_sym_8407 l.2).1)
  have e : (aux_sym_2926 (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = aux_sym_2926 (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := matrix_det_ne_zero_of_ring_hom_lem (E := aux_sym_2926 (Fin r) (J (Fin g) ℤ)) (j := aux_sym_2926 (Fin r) (aux_sym_822 τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, aux_sym_2926, aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, aux_sym_2926, aux_sym_2926, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ aux_sym_9137 τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← eq_of_matrix_lem_890]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 aux_sym_5404
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((eq_of_matrix_lem_890 (aux_sym_822 τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, aux_sym_5049, mul_apply, hC, ← aux_sym_619, aux_sym_4062, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (aux_le_lem_4495 (aux_le_lem_4495 (A := Cᵀ) (B := aux_sym_2926 (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (aux_sym_7014 _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [aux_sym_2926, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (aux_sym_7014 _ _ _))
  generalize (Cᵀ * aux_sym_2926 (Fin r) (J (Fin g) ℤ) * C).det = d at d0 aux_sym_5336 dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at aux_sym_5336
  have aux_sym_1531 := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨aux_sym_1531, by rw [← Matrix.mul_assoc, aux_sym_5336, Matrix.smul_mul], aux_sym_5555, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le aux_sym_3546).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) aux_sym_3546)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * aux_sym_2859.aux_sym_4062 _ = aux_sym_2859.aux_sym_4062 _ * _
    rwa [show aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [aux_sym_4831, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [aux_sym_5336]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ aux_sym_5049 w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ aux_sym_5049 w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 aux_sym_1531.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (aux_sym_8407 l.2).1
end aux_sym_2832.aux_sym_6662
end
section
namespace aux_sym_2832.aux_sym_6662
open Matrix aux_sym_9078
theorem aux_lem_8676 : traceDef_5 := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (AuxNs4330 r ℚ) = n := ⟨_, rfl⟩
  have aux_sym_3389 : n ≤ aux_sym_3620.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (aux_sym_3620.aux_sym_302 (k := 0) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  obtain ⟨e, aux_sym_8407, he⟩ := aux_sym_6390.aux_lem_22248 (Fin n × Fin n) _ (hR.E 2) (aux_sym_3620.aux_sym_302 (k := 1) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_8407
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (aux_sym_3620.aux_sym_302 (k := 3) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ aux_sym_2594.finrank_submodule_le_lem_6 {A ∈ L | ∃ B : AuxNs4330 r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have aux_sym_10106 : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (aux_sym_10106 k).apply]
  have aux_sym_9404 : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have aux_sym_3129 : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, aux_sym_1323, aux_sym_7014, aux_sym_619⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (aux_sym_9404 (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          aux_sym_9404 (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, aux_sym_5944⟩ := matrix_eq_lem_341 (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ aux_sym_5944 a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have aux_sym_3389 : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have aux_sym_8407 : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (aux_sym_3389 _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have aux_sym_6691 : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (aux_sym_3389 _) (Nat.mul_le_mul_right _ aux_sym_8407)
  have aux_sym_7014 : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast aux_sym_7014 p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at aux_sym_1323 aux_sym_7014 aux_sym_6691
  have aux_sym_5404 : q ≤ W * (Y + 2) ^ 2 := aux_sym_1323.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) aux_sym_5404).trans aux_sym_6691, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (aux_sym_10106 _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (aux_sym_10106 l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast aux_sym_6691 : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (aux_sym_9404 (by rw [Nat.abs_cast]; exact_mod_cast aux_sym_5404) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        aux_sym_9404 (aux_sym_9404 (aux_sym_9404 abs_two.le (aux_sym_7014 p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_sum_eq_lem_10 β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (aux_sym_619 ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, trace_sum_eq_lem_10 β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end aux_sym_2832.aux_sym_6662
end
