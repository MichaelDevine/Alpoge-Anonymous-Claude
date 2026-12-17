module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyMem5

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K] {σ : AuxNs38} {ξ υ : K}
  {x : σ.AuxInd2 → k}

namespace AuxNs38
omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem alg_hom_le_lem_11 (P : aux_sym_360 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem le_of_poly_lem_121 (P : aux_sym_360 k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (aux_sym_6589 : P.1 v ≤ μ) : P.1 (aux_decl_932 d q w u v) ≤ μ ^ d := by
  unfold aux_decl_932
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (alg_hom_le_lem_11 P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' aux_sym_6589 j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem aux_eq_lem_11953 {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra aux_sym_8036
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb aux_sym_8036)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem Core.aux_sym_7629 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) (b : Fin 2)
    (j : Fin 3) :
    σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b) j ^ (4 * σ.auxDef_1669 + 1) =
      ∑ b', aux_decl_932 (3 * σ.auxDef_1669 + 1) (polyDef_74 x b j b')
          (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 0)
          (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 1)
          (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 2) *
        (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 0 *
          aux_decl_932 (σ.auxDef_1669 - 1) (derivative (aux_sym_4716 x (σ.base b')))
            (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 0)
            (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 1)
            (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.auxDef_1669 := by have := σ.two_le; unfold auxDef_1669; omega
  have hb := hc.aux_ne_zero_lem_912
  have key := (hb.1.iff_of_poly_lem_8 hb.2.1 σ.auxDef_1669 (4 * (4 * σ.auxDef_1669 + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, aux_sym_10157 ξ υ (aux_sym_4716 x σ.aux_decl_918) σ.auxDef_1669 (4 * d) (σ.auxDef_9070 (polyDef_198 x) c d q) =
      aux_decl_932 d q (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0)
        (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 1) (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 2) :=
    fun c d q => hc.of_poly_lem_289 c d q
  rw [show 4 * (4 * σ.auxDef_1669 + 1) = (4 * σ.auxDef_1669 + 1) * 4 by ring, eq_of_poly_lem_119] at key
  refine key.trans ?_
  rw [show (4 * σ.auxDef_1669 + 1) * 4 = 4 * (3 * σ.auxDef_1669 + 1) + (4 + 4 * (σ.auxDef_1669 - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.auxDef_9070 (polyDef_198 x) (σ.base b') (3 * σ.auxDef_1669 + 1)
    (polyDef_74 x b j b') * (polyDef_198 x (σ.s (σ.base b') 0) * σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) (σ.base b'))),
    sum_eq_of_poly_finset_lem_5]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, eq_of_poly_lem_179, eq_of_poly_lem_179, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_lem_17088 (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) (c : σ.Γ) :
    σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0 *
        aux_decl_932 (σ.auxDef_1669 - 1) (derivative (aux_sym_4716 x c))
          (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0)
          (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 1)
          (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 2) =
      σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0 ^ σ.auxDef_1669 *
        aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
          (derivative (aux_sym_4716 x c)) := by
  have hn : 1 ≤ σ.auxDef_1669 := by have := σ.two_le; unfold auxDef_1669; omega
  have hp := hc.aux_lem_8403 c
  have hF := hc.of_poly_lem_289 c (σ.auxDef_1669 - 1) (derivative (aux_sym_4716 x c))
  unfold polyDef_216 at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [polyDef_167]
  rw [show 4 * σ.auxDef_1669 = 4 + 4 * (σ.auxDef_1669 - 1) by omega, eq_of_poly_lem_179]
  rfl

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem Core.aux_lem_13037 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) (P : aux_sym_360 k K) :
    σ.auxDef_920 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base 0) P ∨
      σ.auxDef_920 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.auxDef_1669 := by have := σ.two_le; unfold auxDef_1669; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have h_step_44196 := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 h_step_44196)
  have aux_sym_5406 : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have aux_sym_8526 := h.aux_sym_7629 hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.auxDef_1669 + 1) ≤
      P.1 (aux_decl_932 (3 * σ.auxDef_1669 + 1) (polyDef_74 x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * aux_decl_932 (σ.auxDef_1669 - 1) (derivative (aux_sym_4716 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra aux_sym_8036
    simp only [not_exists, not_le] at aux_sym_8036
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (aux_sym_5406 _) fun b' _ => aux_sym_8036 b'
    rw [← aux_sym_8526, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := le_of_poly_lem_121 P (3 * σ.auxDef_1669 + 1) (polyDef_74 x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := le_of_poly_lem_121 P (σ.auxDef_1669 - 1) (derivative (aux_sym_4716 x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.auxDef_1669 + 1) =
      P.1 (S b j) ^ (3 * σ.auxDef_1669 + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.auxDef_1669 - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := aux_eq_lem_11953 hH (mul_le_mul' (hle b' 0) hQ) (aux_sym_5406 _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine aux_eq_lem_11953 hQ (hle b' 0) (aux_sym_5406 _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (aux_decl_932 (σ.auxDef_1669 - 1) (derivative (aux_sym_4716 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.auxDef_1669 - 1) := by
    refine aux_eq_lem_11953 (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have aux_sym_10215 := aux_lem_17088 hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.auxDef_1669 = z * z ^ (σ.auxDef_1669 - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at aux_sym_10215
  have h_step_45187 := mul_left_cancel₀ hS0 aux_sym_10215
  have h_step_52168 : σ.auxDef_920 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have aux_sym_6589 := congrArg P.1 h_step_45187
      rw [h3, map_mul, map_pow, h2] at aux_sym_6589
      exact (mul_eq_left₀ (aux_sym_5406 _)).1 aux_sym_6589.symm
  fin_cases b'
  · exact Or.inl h_step_52168
  · exact Or.inr h_step_52168

theorem Core.aux_lem_21904 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) (c : σ.Γ)
    (s : σ.aux_sym_4509) : σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) s =
      σ.polyDef_134 ξ υ (aux_sym_4716 x) (polyDef_198 x) c (σ.wt s) (aux_sym_1845 x c s) :=
  (hc.iff_of_poly_lem_16 c _ (aux_lem_11053 x c s)).1 (h.transition c s)

theorem Core.aux_mem_lem_2134 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) (s : σ.aux_sym_4509) :
    σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) s ∈ submoduleDef_147 k ξ (σ.wt s) :=
  hc.mem_of_poly_lem_27 (h.aux_lem_13037 hc) (h.aux_lem_21904 hc _ s)

theorem Core.aux_lem_25073 (h : Core x) (hc : σ.AuxNs1586 ξ υ (aux_sym_4716 x) (polyDef_198 x)) {c : σ.Γ}
    {P : aux_sym_360 k K} (hP : σ.auxDef_920 ξ υ (aux_sym_4716 x) (polyDef_198 x) c P) :
    AuxNs2323 (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) (σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0) P := by
  have aux_sym_1515 := hc.exp_of_poly_lem hP (σ.wt (σ.s c 0)) (aux_sym_1845 x c (σ.s c 0))
  rw [← h.aux_lem_21904 hc c (σ.s c 0)] at aux_sym_1515
  have h_step_6366 : σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) (σ.s c 0) =
      σ.auxDef_6814 ξ υ (aux_sym_4716 x) (polyDef_198 x) c 0 := by
    change σ.polyDef_167 ξ υ (aux_sym_4716 x) (σ.wt (σ.s c 0)) _ = σ.polyDef_167 ξ υ (aux_sym_4716 x) 4 _
    rw [σ.aux_sym_8720]
  rw [h_step_6366, σ.aux_sym_8720] at aux_sym_1515
  unfold AuxNs2323
  rw [aux_sym_1515]
  have aux_sym_7039 := hc.aux_sym_3472 c
  have hx := hP.1
  have hy := le_of_poly_lem_2 P aux_sym_7039.monic aux_sym_7039.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
    (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)) hq
  rw [map_sub, map_mul, map_mul, aux_sym_7039.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
      (aux_sym_1845 x c (σ.s c 0))) * P.1 (aevalAeval (σ.aux_sym_10431 ξ υ (aux_sym_4716 x) (polyDef_198 x) c)
      (σ.aux_sym_2797 ξ υ (aux_sym_4716 x) (polyDef_198 x) c) (polyDef_17 x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (le_of_poly_lem_13 P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (le_of_poly_lem_13 P hx hy _)))
  rw [hN, one_mul]

end AuxNs38

end aux_sym_5167.aux_sym_3096
