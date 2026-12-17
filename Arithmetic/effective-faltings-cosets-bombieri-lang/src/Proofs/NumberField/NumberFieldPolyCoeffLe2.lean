module
public import Proofs.NumberField.NumberFieldPolyCoeff2

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

private theorem poly_coeff_le_lem_10 (e H : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ e ∧ ∀ i, |f.coeff i| ≤ (H : ℤ)}.Finite := by
  refine Set.Finite.of_injOn (f := fun f : ℤ[X] => fun i : Fin (e + 1) => f.coeff i)
    (t := Set.pi Set.univ fun _ => Set.Icc (-(H : ℤ)) H) ?_ ?_ (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · intro f hf i _
    exact abs_le.mp (hf.2 i)
  · intro f hf g hg hfg
    ext i
    by_cases hi : i ≤ e
    · exact congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.1 (by omega))]

private theorem poly_coeff_le_lem_56 (g : ℤ[X] → ℕ) (e H : ℕ) :
    ∃ M : ℕ, ∀ f : ℤ[X], f.natDegree ≤ e → (∀ i, |f.coeff i| ≤ (H : ℤ)) → g f ≤ M := by
  obtain ⟨M, hM⟩ := ((poly_coeff_le_lem_10 e H).image g).bddAbove
  exact ⟨M, fun f he hH => hM ⟨f, ⟨he, hH⟩, rfl⟩⟩

private theorem aux_le_lem_6069 {c X R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (h : c * X ≤ R) :
    X ≤ (⌈1 / c⌉₊ : ℝ) * R := by
  calc X = 1 / c * (c * X) := by field_simp
    _ ≤ 1 / c * R := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (⌈1 / c⌉₊ : ℝ) * R := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hR

private theorem aux_le_lem_4186 {X R : ℝ} {k K : ℕ} (hR : 0 ≤ R) (h_step_54400 : k ≤ K) (h : X ≤ (k : ℝ) * R) :
    X ≤ (K : ℝ) * R :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_54400) hR)

theorem aux_exists_lem_92 (h : auxDef_917) : ∃ K : ℕ → ℕ → ℕ → ℕ, polyCoeffDef_47 K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (aux_sym_9553 (b * aux_decl_911 f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        aux_le_lem_6069 hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => poly_coeff_le_lem_56 (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => aux_le_lem_4186 (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem aux_exists_lem_54 (h : polyDef_176) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, polyCoeffDef_20 K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → aux_decl_911 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (aux_sym_9553 (aux_decl_911 f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        aux_le_lem_6069 hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => poly_coeff_le_lem_56 (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => aux_le_lem_4186 (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem aux_exists_lem_470 (h : polyEvalDef_38) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, polyCoeffEvalDef_5 K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
        |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ (k : ℝ) * (aux_sym_9553 (f.eval m).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ m hm h0 =>
        aux_le_lem_6069 hc (Nat.cast_nonneg _) (hC m hm h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => poly_coeff_le_lem_56 (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH m hm h0 => aux_le_lem_4186 (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep m hm h0)⟩

end AuxNs3019
