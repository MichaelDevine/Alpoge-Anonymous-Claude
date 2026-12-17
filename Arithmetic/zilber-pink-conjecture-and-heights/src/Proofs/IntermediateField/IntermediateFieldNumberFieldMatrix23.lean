import Proofs.Finset.FinsetSumLe31
import Proofs.Galois.GaloisIntermediateFieldNumberField58

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module NumberField aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_9078.aux_sym_3096
open aux_sym_7836 (AuxNs5604 AuxNs34 AuxNs57)
open scoped IntermediateField
theorem _root_.aux_sym_4729.AuxNs301.aux_decl_77 (f1 : aux_sym_2859.aux_sym_5369) (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) (t1 : auxDef_10135) (aux_sym_8463 : auxDef_10222)
    (aux_sym_3795 : auxDef_306) (S : aux_sym_10109) : aux_sym_4729.AuxNs301.aux_sym_3450 S := by
  rintro D U₀ D' h_step_45381 aux_sym_6930 n aux_sym_9789 aux_sym_2016 aux_sym_8675 aux_sym_2886 iso ⟨c, _, core⟩ ⟨aux_sym_6792, _, aux_sym_7065⟩
  haveI : NumberField (⊥ : AuxStruct297) := ⟨⟩
  have : (NumberField.discr (⊥ : AuxStruct297)).natAbs ≤ aux_sym_6930 := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) aux_sym_8675
  obtain ⟨c₁, _, aux_sym_8407⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun W => (3 * (W + (NumberField.discr (⊥ : AuxStruct297)).natAbs)) ^ aux_sym_6792) (b := aux_sym_4729.A 5 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c₂, _, aux_sym_6691⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ aux_sym_6792) (b := aux_sym_4729.A 20 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c₃, _, aux_sym_5404⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := aux_sym_4729.A 30 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c₄, _, aux_sym_9087⟩ := aux_sym_4729.AuxNs301.aux_le_lem_9808 (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := aux_sym_4729.A 40 aux_sym_6930)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow) (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨2 * c₄, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun y hy y' hy' k η U U' t B β e e' ψ aux_sym_7635 h1 aux_sym_4725 h2 gp ex aux_sym_9054 aux_sym_8248 aux_sym_3262 => ?_⟩
  specialize aux_sym_7065 y hy y' hy' k η U U' t B β e e' ψ aux_sym_7635 h1 aux_sym_4725 h2 gp ex aux_sym_9054 aux_sym_8248 aux_sym_3262
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at aux_sym_7065 ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at aux_sym_7065 x0 aux_sym_9368
  have aux_sym_2926 : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ aux_sym_6792 → a ≤ (3 * W') ^ aux_sym_6792 := fun d r W W' a aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at aux_sym_2416 aux_sym_9490 aux_sym_4648 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) aux_sym_6792).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : aux_sym_5898 D.n} {σ u}, (∀ a ∈ V, aux_sym_8701 D z a) → (S.C D).AuxNs1714 σ z z u → auxDef_8316 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ complexDef_399 ψ q N := fun W r aux_sym_3055 aux_sym_2416 aux_sym_6612 aux_sym_1252 => by
    obtain ⟨aux_sym_9490, aux_sym_4648, h_step_39768, aux_sym_2875⟩ := x0 W aux_sym_3055
    obtain ⟨p, v, E₁, P, p1, p2, aux_sym_838⟩ := aux_sym_7065 ⊥ r (by simp) aux_sym_6612
    replace p2 := (aux_sym_2926 _ r W _ (p + E₁) aux_sym_3055 le_self_add le_add_self (aux_sym_2416.trans le_self_add) (by exact_mod_cast p2)).trans (aux_sym_8407 W h_step_39768)
    obtain ⟨K, _, aux_sym_5336, aux_sym_5555⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.aux_sym_3986.1, gp.aux_sym_3986.2.imp fun _ u => ⟨u.1.trans aux_sym_4648, u.2⟩⟩, gp.aux_sym_6069.1,
      fun i => (gp.aux_sym_6069.2.1 i).trans (Int.ofNat_le.2 aux_sym_4648), gp.aux_sym_6069.2.2⟩ ex (aux_sym_9054.imp fun _ u => ⟨u.1.trans aux_sym_4648, u.2⟩) aux_sym_8248
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := aux_sym_838 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right aux_sym_1252).symm⟩
    have aux_sym_3657 := (aux_sym_5555 p E₁ x 𝔱 δ v.hp.1 aux_sym_1323 aux_sym_1492 aux_sym_4257).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := aux_sym_7065 K (r * p) (aux_sym_5336.trans n.le_succ) (Nat.mul_pos aux_sym_6612 v.hp.1.pos)
    replace aux_sym_7726 := (aux_sym_2926 _ _ W _ (p' + E₂) aux_sym_3055 le_add_self (aux_sym_3657.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul aux_sym_2416
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast aux_sym_7726)).trans (aux_sym_6691 W h_step_39768)
    have aux_sym_10146 := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 aux_sym_2364).coprime_mul_right_right
    have ne : p ≠ p' := fun e => aux_sym_2364 (e ▸ dvd_mul_left p r)
    have aux_sym_1545 := isLeast_csInf (s := {N | complexDef_399 ψ (p * p') N}) (exists_of_matrix_complex_lem_9 aux_sym_5655 gp.aux_sym_3986.1.1 ex.1 aux_sym_8248 _)
    generalize sInf {N | complexDef_399 ψ (p * p') N} = N at aux_sym_1545
    obtain ⟨M₀, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_sym_2000 (aux_sym_10146.coprime_dvd_right aux_sym_1252) (N ^ c)
    obtain ⟨x, 𝔱, δ, aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_9620, -⟩ := aux_sym_838 M₀ ⟨m1, aux_sym_1112, aux_sym_9946.coprime_mul_right_right⟩
    obtain ⟨x', h_step_6848, δ', -, aux_sym_4065, aux_sym_3922, h_step_35026, -, aux_sym_1366⟩ := aux_sym_8279 M₀ ⟨m1, aux_sym_1112, aux_sym_9946.coprime_mul_left_right⟩
    replace aux_sym_1492 := aux_sym_1492.le (E' := E₁ + E₂) le_self_add
    replace aux_sym_4065 := aux_sym_4065.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, aux_sym_10146, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans aux_sym_7726))) (aux_sym_5404 W h_step_39768), aux_sym_1545.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712⟩ := (aux_sym_5555 p _ x 𝔱 δ v.hp.1 aux_sym_1323 aux_sym_1492
      (aux_sym_4257.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' h_step_6848 δ' N v'.hp.1 ne (aux_sym_10146.coprime_dvd_right aux_sym_1252) aux_sym_4065
        (aux_sym_3922.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_step_35026 aux_sym_1545
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have aux_sym_2778 : ∀ a i, a ≤ Y ^ i → i ≤ 2 * aux_sym_2016 + 4 → (a : ℝ) ≤ Y ^ (2 * aux_sym_2016 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_step_7904 δ}, AuxNs104 D y U t (E₁ + E₂) x h_step_7904 δ → h_step_7904 = 𝔱 ∨ h_step_7904 = h_step_6848 → ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (aux_sym_2016 + 1) ∧ ∀ k'' : AuxStruct297, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * aux_sym_2016 + 4) →
          AuxNs5672 S M 𝒢 k'' (Y ^ (2 * aux_sym_2016 + 4)) x := fun T o => by
      obtain ⟨N', n1, aux_sym_6544⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 aux_sym_6544 T.tor.1.1 (T.aux_sym_369 aux_sym_5791)
      have aux_sym_6438 := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) aux_sym_2016
      obtain ⟨k', aux_sym_6135, aux_sym_1912, a7⟩ := aux_sym_7325 S f1 lv c2 m0 aux_sym_8421 aux_sym_3795 a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => aux_sym_712 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (aux_mem_lem_482 T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (aux_mem_lem_482 T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', aux_sym_6135, aux_sym_1912.trans (Nat.mul_le_mul_right Y (a2.trans aux_sym_6438)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast aux_sym_2778 _ _ aux_sym_6438 (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp aux_sym_1492 (.inl rfl)
    obtain ⟨k₂, _, a3, aux_sym_6438⟩ := sp aux_sym_4065 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 aux_sym_8421 aux_sym_3795 aux_sym_4725
    obtain ⟨k₃, _, aux_sym_6135, aux_sym_1912⟩ := aux_sym_7325 S f1 lv c2 m0 aux_sym_8421 aux_sym_3795 aux_sym_7635 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => aux_sym_712 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨aux_sym_8463 D _ _ _ _ U (m g) gp.aux_sym_3986.1.1, fx (fun a u => gp.aux_sym_6069.1.2 a u.1 ((aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 u.2))) (m g),
        aux_sym_3262 _ _ _ (aux_iff_lem_440.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := aux_sym_2778 _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (aux_sym_6135.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have aux_sym_10581 := aux_sym_2778 Y 1 (pow_one Y).ge (by omega)
    have aux_sym_6807 := aux_sym_3185 M aux_sym_10718 g1.2.2.1.1 aux_sym_8244
    obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, ι, Y', aux_sym_6272, aux_sym_1203, aux_sym_8625⟩ := g1
    have := aux_sym_2886 D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, aux_sym_2616, aux_sym_9157.trans aux_sym_10581, aux_sym_3991.trans aux_sym_10581, aux_sym_2362.trans aux_sym_10581, ι, Y', aux_sym_6272,
      aux_sym_1203.trans aux_sym_10581, aux_sym_8625⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (aux_sym_1912 _ _ inferInstance le_sup_right
        (aux_sym_2875.trans (aux_sym_2778 W 1 (by rw [pow_one]; omega) (by omega))) a7) (aux_sym_6438 _ inferInstance (le_sup_right.trans le_sup_left) a7) ne aux_sym_8244
      (by exact_mod_cast aux_sym_2778 (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (aux_lem_13978 aux_sym_9620 le_self_add aux_sym_6807)
      (aux_lem_13978 aux_sym_1366 le_add_self aux_sym_6807) aux_sym_421 aux_sym_9160
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) aux_sym_4651.not_ge
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans aux_sym_9368)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (aux_sym_9368.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, aux_sym_1323, aux_sym_1492, aux_sym_4257, j, aux_sym_9620⟩ := pair W 3 aux_sym_3055 aux_sym_2416 three_pos dvd_rfl
  obtain ⟨q', N', aux_sym_4065, aux_sym_3922, h_step_35026, j', aux_sym_1366⟩ := pair (3 * W ^ c₃ + W) (3 * q) (aux_sym_3055.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at aux_sym_1323)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (aux_sym_4065.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos aux_sym_4257 h_step_35026, 0, fun i l => ?_⟩, ?_⟩
  · convert ((aux_sym_1366 i l).smul (a * N)).add ((aux_sym_9620 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg aux_sym_9490 c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans aux_sym_1492) (le_self_add.trans aux_sym_3922)).trans (aux_sym_9087 W (by omega))
end aux_sym_6671.aux_sym_2639.R
