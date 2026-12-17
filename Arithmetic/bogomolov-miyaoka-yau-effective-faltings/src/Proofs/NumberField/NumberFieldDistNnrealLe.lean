import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

namespace AuxNs182
variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}

private theorem aux_le_lem_361 (h : L.AuxNs220) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_step_256 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_step_256.trans hρ

private theorem aux_le_lem_5762 (h : L.AuxNs220) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h_step_24191 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [aux_sym_1884.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem aux_le_lem_1391 (h : L.AuxNs220) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.aux_sym_9825.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_step_21294 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := aux_le_lem_361 h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_step_256 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have aux_sym_8595 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_step_45198 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.fld_2906
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [aux_sym_1884.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [aux_sym_1884.ε]; positivity
        gcongr
end AuxNs182

open AuxNs182 in
theorem aux_lem_20882 : auxDef_2520 := by
  intro h_step_49001 h_step_28269 h_step_39162 h_step_21929 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk aux_sym_10730 hD
    rep aux_sym_425 loc off aux_sym_5285 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_step_47321
  have two := aux_le_lem_361 h
  have cpos : 0 < c := by rw [h_step_47321]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.AuxNs1526 (k⁻¹ • y) := aux_sym_10730.smul k⁻¹
  obtain ⟨y₃, f₃, h_step_31615, D₃, d₃⟩ :=
    A.dist_le_of_nnreal_lem_53 (f1.aux_decl_133 c) (aux_sym_6440.of_nnreal_lem_371 (k⁻¹ • y) c) 1
  have aux_sym_5829 : aux_sym_10033.AuxNs2652 y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_step_47321, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_step_31615
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.aux_sym_2338 k⁻¹ 0 y
    rw [aux_sym_6440.aux_eq_lem_6083] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.aux_sym_192 g, AuxNs2793.aux_lem_1490 aux_sym_5829 g, ?_⟩, ?_⟩
  · change A.D (A.toAuxStruct53.aux_sym_192 g y₃) ≤ D
    rw [A.aux_eq_lem_5493 g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).aux_decl_133 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.le_of_nnreal_lem_203 f1 c
      _ ≤ D := hD1
  refine (h_step_49001 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.aux_sym_10912.1
  have hπ' : L.π ≤ 1 / 1000 := h.aux_sym_10912.2.1
  have m1 := (h_step_21929 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have aux_sym_6527 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [aux_sym_6527] at m1
  have aux_sym_1252 : L.S.AuxNs4076 P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_step_39162 L.S P w E hP m1.1 hE.1
    have aux_sym_10533 : 0 ≤ aux_sym_1573 L.S a 0 := Real.sqrt_nonneg _
    have h_step_13380 : aux_sym_1573 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have aux_sym_2375 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.fld_2906
      calc aux_sym_1573 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ aux_sym_10533 (h_step_28269 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt aux_sym_2375]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have h_step_28838 : dist ((L.S.aux_sym_283 w a P E).aux_decl_133 c) (L.S.aux_sym_283 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := aux_le_lem_1391 h h_step_13380
      rwa [h_step_47321, NNReal.coe_natCast]
    have d1 : dist (A.auxDef_6224 P y₃) (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) ≤ 2 := by
      refine ((A.aux_lem_20003 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) ((L.S.aux_sym_283 w a P E).aux_decl_133 c) ≤ e := by
      rw [A.eq_of_nnreal_lem_417]
      refine ((aux_sym_6440.of_nnreal_lem_366 c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.auxDef_6224 P y₃) (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) (L.S.aux_sym_283 w a P E),
      dist_triangle (A.auxDef_6224 P ((k⁻¹ • y).aux_decl_133 c)) ((L.S.aux_sym_283 w a P E).aux_decl_133 c) (L.S.aux_sym_283 w a P E)]
  have aux_sym_8663 := (h_step_21929 L.S P Z w a y₃ _ _ hP aux_sym_1252).aux_sym_3679 y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := aux_sym_425 P hP
  have aux_sym_1726 := (h_step_21929 L.S P Z w a y₃ _ _ hP aux_sym_8663).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    aux_sym_5285 (by linarith)
  have h_step_29838 : 0 ≤ L.S.aux_sym_2300 (L.π + L.π + 100 * L.π) := by
    unfold AuxNs218.aux_sym_2300; positivity
  have h_step_54761 := h.aux_sym_10912.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have h_step_38185 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.aux_sym_2300 (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.aux_sym_2300 (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := aux_le_lem_5762 h
  refine (h_step_21929 L.S P Z' w' a (g • y₃) _ _ hP aux_sym_1726).aux_sym_3679 (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
