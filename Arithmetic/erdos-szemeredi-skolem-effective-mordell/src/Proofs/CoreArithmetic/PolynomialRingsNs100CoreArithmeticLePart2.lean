import Proofs.WittSubspace.PolynomialRingsNs100CalculusWittSubspace388

namespace Arithmetic2.PolynomialRingsNs100
open D E

private theorem core_arithmetic_le_lem_2952 {a N d u : ℕ} (ha : a ≤ u) (hN : N ≤ u) (hd : d ≤ u) (hu : 1 ≤ u) :
    wittSubspaceDef_244 a N d ≤ 15 ^ 40 * u ^ 40 := by
  have P : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => Nat.pow_le_pow_right (by omega) h
  have O : ∀ k : ℕ, 1 ≤ u ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have L : ∀ k : ℕ, k ≠ 0 → u ≤ u ^ k := fun k hk => Nat.le_self_pow hk u
  have hAN : a * N ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hN
  have hu2 : u ≤ u ^ 2 := L 2 (by norm_num)
  have hR : coreArithmeticDef_1018 a N d ≤ 24 * u ^ 4 :=
    calc coreArithmeticDef_1018 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * u) ^ 2 * (3 * u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (by linarith [O 2])
      _ = 24 * u ^ 4 := by ring
  have hQ : N * (a * (N - 1)) ≤ u ^ 3 :=
    calc N * (a * (N - 1)) ≤ u * (u * u) := Nat.mul_le_mul hN (Nat.mul_le_mul ha (by omega))
      _ = u ^ 3 := by ring
  have val_fld_1746 : combinatoricsGraphDef_656 a N d ≤ 2 * u ^ 3 :=
    calc combinatoricsGraphDef_656 a N d = d + N * (a * (N - 1)) := rfl
      _ ≤ 2 * u ^ 3 := by linarith [L 3 (by norm_num)]
  have h_le_hyp_7514 : combinatoricsGraphDef_468 a N d ≤ 15 * u ^ 5 :=
    calc combinatoricsGraphDef_468 a N d = (a * N + 2) * (combinatoricsGraphDef_656 a N d + d + 2) := rfl
      _ ≤ (3 * u ^ 2) * (5 * u ^ 3) :=
        Nat.mul_le_mul (by linarith [O 2]) (by linarith [L 3 (by norm_num), O 3])
      _ = 15 * u ^ 5 := by ring
  have h_le_hyp_88 : IsCombinatoricsGraphLePred84 coreArithmeticDef_1018 a N d ≤ 426 * u ^ 9 :=
    calc IsCombinatoricsGraphLePred84 coreArithmeticDef_1018 a N d
        = coreArithmeticDef_1018 a N d * (1 + N + combinatoricsGraphDef_468 a N d) + 1 + combinatoricsGraphDef_656 a N d + combinatoricsGraphDef_468 a N d := rfl
      _ ≤ 24 * u ^ 4 * (17 * u ^ 5) + u ^ 9 + 2 * u ^ 9 + 15 * u ^ 9 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul hR (by linarith [O 5, L 5 (by norm_num)])) (O 9))
          (by linarith [P 3 9 (by norm_num)])) (by linarith [P 5 9 (by norm_num)])
      _ = 426 * u ^ 9 := by ring
  have hIP : IsAbelianHeightsLePred40 a N d ≤ 6400 * u ^ 6 :=
    calc IsAbelianHeightsLePred40 a N d = 100 * (a * N + d + 2) ^ 3 := rfl
      _ ≤ 100 * (4 * u ^ 2) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith [O 2]) _)
      _ = 6400 * u ^ 6 := by ring
  have val_fld_5610 : IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 coreArithmeticDef_1018) IsAbelianHeightsLePred40 a N d ≤ 2733226 * u ^ 15 :=
    calc IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 coreArithmeticDef_1018) IsAbelianHeightsLePred40 a N d
        = IsCombinatoricsGraphLePred84 coreArithmeticDef_1018 a N d +
          IsAbelianHeightsLePred40 a N d * (IsCombinatoricsGraphLePred84 coreArithmeticDef_1018 a N d + 1) := rfl
      _ ≤ 426 * u ^ 15 + 6400 * u ^ 6 * (427 * u ^ 9) :=
        Nat.add_le_add (by linarith [P 9 15 (by norm_num)]) (Nat.mul_le_mul hIP (by linarith [O 9]))
      _ = 2733226 * u ^ 15 := by ring
  have val_fld_6544 : matrixLinearDef_1194 a N ≤ 2 * u ^ 3 :=
    calc matrixLinearDef_1194 a N = N * (a * N - 1) + N * (a * (N - 1)) := rfl
      _ ≤ u * u ^ 2 + u ^ 3 := Nat.add_le_add (Nat.mul_le_mul hN (le_trans (Nat.sub_le _ _) hAN)) hQ
      _ = 2 * u ^ 3 := by ring
  have hRA : coreArithmeticDef_1018 a N d * (a * N + N + a + 6) ≤ 216 * u ^ 6 :=
    calc coreArithmeticDef_1018 a N d * (a * N + N + a + 6) ≤ 24 * u ^ 4 * (9 * u ^ 2) :=
        Nat.mul_le_mul hR (by linarith [O 2])
      _ = 216 * u ^ 6 := by ring
  have h_step_hyp_55322 : matrixLinearDef_1178 coreArithmeticDef_1018 a N d ≤ 1338 * u ^ 10 :=
    calc matrixLinearDef_1178 coreArithmeticDef_1018 a N d = d * (2 * matrixLinearDef_1194 a N + 2) *
          (coreArithmeticDef_1018 a N d * (a * N + N + a + 6) + 2 * matrixLinearDef_1194 a N + 3) := rfl
      _ ≤ u * (6 * u ^ 3) * (223 * u ^ 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith [O 3]))
          (by linarith [P 3 6 (by norm_num), O 6])
      _ = 1338 * u ^ 10 := by ring
  have h_step_hyp_58062 : polynomialRingsDef_742 a N ≤ 11 * u ^ 3 :=
    calc polynomialRingsDef_742 a N = (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + (3 * u) * (3 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [O 2]))
          (Nat.mul_le_mul (by omega) (by linarith [O 2]))
      _ = 11 * u ^ 3 := by ring
  have hSC : matrixDef_812 a N ≤ 4 * u ^ 3 :=
    calc matrixDef_812 a N = (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + u * (2 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [O 2]))
          (Nat.mul_le_mul (by omega) (by linarith [O 2]))
      _ = 4 * u ^ 3 := by ring
  have hIS : polynomialRingsDef_518 a N ≤ 65536 * u ^ 14 :=
    calc polynomialRingsDef_518 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * u) ^ 6 * (2 * u ^ 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by linarith [O 2]) _)
      _ = 65536 * u ^ 14 := by ring
  have val_fld_5822 : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * u ^ 3 :=
    calc (3 * N + 1) * (3 * a * N + 1) ≤ (4 * u) * (4 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [O 2])
      _ = 16 * u ^ 3 := by ring
  have val_fld_6406 : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * u ^ 3 :=
    calc (2 * N + 1) * (2 * a * N + 1) ≤ (3 * u) * (3 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [O 2])
      _ = 9 * u ^ 3 := by ring
  have h_step_hyp_22550 : mvpolyPolyDef_704 a N d ≤ 2622458 * u ^ 18 :=
    calc mvpolyPolyDef_704 a N d
        = d * ((3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N) *
            (polynomialRingsDef_518 a N + (3 * N + 1) * (3 * a * N + 1) + polynomialRingsDef_742 a N + 3) +
          d * ((2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N) *
            (polynomialRingsDef_518 a N + (2 * N + 1) * (2 * a * N + 1) + matrixDef_812 a N + 3) := rfl
      _ ≤ u * (27 * u ^ 3) * (65566 * u ^ 14) + u * (13 * u ^ 3) * (65552 * u ^ 14) :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [P 3 14 (by norm_num), O 14]))
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [P 3 14 (by norm_num), O 14]))
      _ = 2622458 * u ^ 18 := by ring
  have val_fld_1626 : mvpolyPolyInjDef_10 (matrixLinearDef_1178 coreArithmeticDef_1018) mvpolyPolyDef_704 a N d ≤ 2623796 * u ^ 18 :=
    calc mvpolyPolyInjDef_10 (matrixLinearDef_1178 coreArithmeticDef_1018) mvpolyPolyDef_704 a N d
        = matrixLinearDef_1178 coreArithmeticDef_1018 a N d + mvpolyPolyDef_704 a N d := rfl
      _ ≤ 2623796 * u ^ 18 := by linarith [P 10 18 (by norm_num)]
  have h_mem_hyp_1210 : coreArithmeticDef_1018 a N d * (N + 1) ≤ 48 * u ^ 5 :=
    calc coreArithmeticDef_1018 a N d * (N + 1) ≤ 24 * u ^ 4 * (2 * u) := Nat.mul_le_mul hR (by omega)
      _ = 48 * u ^ 5 := by ring
  have val_fld_3622 : D.abelianHeightsDef_626 coreArithmeticDef_1018 a N d ≤ 101 * u ^ 6 :=
    calc D.abelianHeightsDef_626 coreArithmeticDef_1018 a N d
        = d * (1 + 4 * (N * (a * (N - 1))) + 2 * (coreArithmeticDef_1018 a N d * (N + 1))) := rfl
      _ ≤ u * (101 * u ^ 5) :=
        Nat.mul_le_mul hd (by linarith [P 3 5 (by norm_num), O 5])
      _ = 101 * u ^ 6 := by ring
  have val_fld_4070 : polynomial_rings_ne_zero_lem_12 a N ≤ 26 * u ^ 5 :=
    calc polynomial_rings_ne_zero_lem_12 a N = 8 * a * N ^ 2 * (a * N + 2) + 2 * a * (N - 1) := rfl
      _ ≤ 8 * u * u ^ 2 * (3 * u ^ 2) + 2 * u * u :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hN _))
            (by linarith [O 2]))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega))
      _ ≤ 26 * u ^ 5 := by linarith [P 2 5 (by norm_num)]
  calc wittSubspaceDef_244 a N d
      = (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 coreArithmeticDef_1018) IsAbelianHeightsLePred40 a N d + 1) *
          (mvpolyPolyInjDef_10 (matrixLinearDef_1178 coreArithmeticDef_1018) mvpolyPolyDef_704 a N d + D.abelianHeightsDef_626 coreArithmeticDef_1018 a N d + 1) *
          (4 * polynomial_rings_ne_zero_lem_12 a N + 4) := rfl
    _ ≤ 2733227 * u ^ 15 * (2623898 * u ^ 18) * (108 * u ^ 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by linarith [O 15]) (by linarith [P 6 18 (by norm_num), O 18]))
        (by linarith [O 5])
    _ = 2733227 * 2623898 * 108 * u ^ 38 := by ring
    _ ≤ 15 ^ 40 * u ^ 40 := Nat.mul_le_mul (by norm_num) (P 38 40 (by norm_num))

theorem core_arithmetic_le_lem_2192 : IsWittSubspaceLePred132 := by
  intro a N d ha hN hd
  have ha' : a ≤ a * N * d :=
    calc a = a * 1 * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_left a (by omega)) hd
  have hN' : N ≤ a * N * d :=
    calc N = 1 * N * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_right N ha) hd
  have hd' : d ≤ a * N * d :=
    calc d = 1 * 1 * d := by ring
      _ ≤ a * N * d := Nat.mul_le_mul_right d (Nat.mul_le_mul ha (by omega))
  calc wittSubspaceDef_244 a N d ≤ 15 ^ 40 * (a * N * d) ^ 40 := core_arithmetic_le_lem_2952 ha' hN' hd' (by omega)
    _ = (15 * a * N * d) ^ 40 := by ring

end Arithmetic2.PolynomialRingsNs100
