module
public import Proofs.Polynomial.PolyMatrixAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

private lemma of_poly_lem_147 {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : polyCoeffDef_27 G r) :
    polyCoeffDef_27 G s :=
  fun i j h => hG i j (by omega)

private lemma sum_mem_of_poly_finset_lem_10 {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, polyCoeffDef_27 (f k) r) : polyCoeffDef_27 (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma of_poly_lem_205 {G H : ℚ[X][X]} {r : ℕ} (hG : polyCoeffDef_27 G r) (hH : polyCoeffDef_27 H r) :
    polyCoeffDef_27 (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma of_poly_lem_152 {G H : ℚ[X][X]} {r s : ℕ} (hG : polyCoeffDef_27 G r) (hH : polyCoeffDef_27 H s) :
    polyCoeffDef_27 (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl aux_sym_8910 => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun aux_sym_6281 hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at aux_sym_8910 hmn
  by_cases h1 : r < kl.1 + aux_sym_6281.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 aux_sym_6281.2 (by omega), mul_zero]

private lemma aux_lem_24981 (c : ℚ) : polyCoeffDef_27 (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma aux_lem_5710 : polyCoeffDef_27 (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma poly_lem_121 : polyCoeffDef_27 (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma of_poly_lem_65 {G : ℚ[X][X]} {r : ℕ} (hG : polyCoeffDef_27 G r) (n : ℕ) :
    polyCoeffDef_27 (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using aux_lem_24981 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using of_poly_lem_152 ih hG

private lemma coeff_sum_eq_of_poly_lem_16 (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def auxDef_13343 (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma aux_eq_lem_526 (G : ℚ[X][X]) (a b : ℚ) : shift G a b = auxDef_13343 a b G := rfl

private lemma aux_eq_lem_3139 (a b c : ℚ) : auxDef_13343 a b (C (C c)) = C (C c) := by
  simp [auxDef_13343]

private lemma aux_eq_lem_15400 (a b : ℚ) : auxDef_13343 a b (C X) = C X + C (C a) := by
  simp [auxDef_13343]

private lemma aux_eq_lem_15498 (a b : ℚ) : auxDef_13343 a b X = X + C (C b) := by
  simp [auxDef_13343]

theorem aux_sym_4009 : polyDef_99 := by
  intro G a b r hG
  rw [aux_eq_lem_526, coeff_sum_eq_of_poly_lem_16 G, map_sum]
  refine sum_mem_of_poly_finset_lem_10 fun i _ => ?_
  rw [map_sum]
  refine sum_mem_of_poly_finset_lem_10 fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, aux_eq_lem_3139, aux_eq_lem_15400, aux_eq_lem_15498]
  have hx : polyCoeffDef_27 (C X + C (C a) : ℚ[X][X]) 1 :=
    of_poly_lem_205 aux_lem_5710 (of_poly_lem_147 (by omega) (aux_lem_24981 a))
  have hy : polyCoeffDef_27 (X + C (C b) : ℚ[X][X]) 1 :=
    of_poly_lem_205 poly_lem_121 (of_poly_lem_147 (by omega) (aux_lem_24981 b))
  refine of_poly_lem_147 ?_
    (of_poly_lem_152 (of_poly_lem_152 (aux_lem_24981 _) (of_poly_lem_65 hx j))
      (of_poly_lem_65 hy i))
  omega

end aux_sym_5167.AuxNs6785.AuxStruct209
