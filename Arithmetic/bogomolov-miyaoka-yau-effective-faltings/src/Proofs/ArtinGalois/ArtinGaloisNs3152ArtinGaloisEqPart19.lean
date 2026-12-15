import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_7374 : IsArtinGaloisEqPred932 := by
  intro hC hK hS hB L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  let R := coreArithmeticDef_346 V hC β C
  obtain ⟨s, s0, hs⟩ := hB L Ω F b S V hb hV β hβ C t g g' ht
  have lift : ∀ γ ∈ S.convexMeasureDef_14, V.Germ b γ C → ∃ a ∈ V.Loc γ C, γ.2.nat_deg_exists_lem (V.red γ.1 a) = 1 ∧ V.v (S.matrix_linear_eq_lem_3368 γ).1 a < 1 := by
    intro γ hγ h
    obtain ⟨z, hz⟩ := hC.val_fld_3306 _ _ γ.2
    have h0 : γ.2.suppSumProdDef 0 z := Or.inr (by omega)
    obtain ⟨a, ha, h1, h2⟩ := h.lift z h0
    refine ⟨a, ha, h1 ▸ hz, (hV.core_arithmetic_eq_zero_lem_196 _ _ ha.2.2).1 ?_⟩
    rw [h2 hγ, (γ.2.matrix_linear_iff_lem_4 hC h0).2 (Or.inr hz.ge), map_zero]
  obtain ⟨a, ha, matrix_linear_le_lem_2040, s2⟩ := lift β hβ g
  obtain ⟨a', ha', polynomial_rings_le_lem_1078, s1⟩ := lift _ (S.artin_galois_ne_zero_lem_92.2 hβ) g'
  rw [core_arithmetic_eq_lem_23090] at ha'
  rw [S.prop_fld_1118] at s1
  have matrix_linear_le_lem_2338 : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
  have keep : ∀ (i) (y z : F), V.v i y ≤ 1 → V.v i z < 1 → V.red i (y - z) = V.red i y := fun i y z h1 h2 => by
    rw [hV.core_arithmetic_eq_lem_7778 h1 h2.le, (hV.core_arithmetic_eq_zero_lem_196 _ _ h2.le).2 h2, sub_zero]
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Ω, c ≠ 0 ∧ b c < 1 ∧ V.v β.1 (a * a') ≤ b c ∧ V.v (S.matrix_linear_eq_lem_3368 β).1 (a * a') ≤ b c := by
    obtain ⟨c₁, h1⟩ := (k.prop_fld_744 β.1).2 (a * a')
    obtain ⟨c₂, h2⟩ := (k.prop_fld_744 (S.matrix_linear_eq_lem_3368 β).1).2 (a * a')
    have p : a * a' ≠ 0 := mul_ne_zero (by rintro rfl; simp [k.zero, Place.artin_galois_eq_zero_lem_4] at matrix_linear_le_lem_2040)
      (by rintro rfl; simp [k.zero, Place.artin_galois_eq_zero_lem_4] at polynomial_rings_le_lem_1078)
    rcases le_total (b c₁) (b c₂) with h | h
    · exact ⟨c₂, by rintro rfl; exact p (by simpa using h2), h2 ▸ matrix_linear_le_lem_2338 _ _ _ s2 ha'.2.2, h1 ▸ h, h2.le⟩
    · exact ⟨c₁, by rintro rfl; exact p (by simpa using h1), h1 ▸ mul_comm a a' ▸ matrix_linear_le_lem_2338 _ _ _ s1 ha.2.1, h1.le, h2 ▸ h⟩
  have complexAnalyticDef_134 : 0 < b c := by simpa [pos_iff_ne_zero] using c0
  have cp : ∀ n : ℕ, b (c ^ (n + 1)) < 1 := fun n => by rw [map_pow]; exact pow_lt_one₀ zero_le c1 n.succ_ne_zero
  have step : ∀ n : ℕ, ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.nat_deg_exists_lem (V.red β.1 x) = 1 ∧ V.v (S.matrix_linear_eq_lem_3368 β).1 x < 1 ∧
      (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (V.red (S.matrix_linear_eq_lem_3368 β).1 y) = 1 ∧ V.v β.1 y < 1 ∧ ∃ e : Ω, ∃ r ∈ V.Loc β C,
        x * y = algebraMap Ω F e + algebraMap Ω F (c ^ (n + 1)) * r := by
    intro n
    induction n with
    | zero =>
      refine ⟨a, ha, a', ha', matrix_linear_le_lem_2040, s2, polynomial_rings_le_lem_1078, s1, 0, a * a' / algebraMap Ω F c, ⟨fun x hx => ?_, ?_, ?_⟩, ?_⟩
      · simpa [div_eq_mul_inv] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((R.mul_mem ha ha').1 x hx) (x.artin_galois_eq_lem_1500 hC.val_fld_270 c⁻¹)
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ complexAnalyticDef_134).2 hc.1
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ complexAnalyticDef_134).2 hc.2
      · rw [map_zero, zero_add, zero_add, pow_one, mul_div_cancel₀ _ (by simpa using c0)]
    | succ n ih =>
      obtain ⟨x, hx, y, hy, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, e, r, hr, he⟩ := ih
      obtain ⟨e', -, r₁, h₁, r₂, h₂, mvpoly_poly_submodule_exists_lem_6⟩ := hS L Ω F b S V hb hV β hβ C g g' x hx y hy p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 r hr
      have cm := matrix_linear_mem_lem_1210 V hC hV β C (cp n).le
      have q : ∀ i z, V.v i z ≤ 1 → V.v i (algebraMap Ω F (c ^ (n + 1)) * z) < 1 := fun i z h =>
        matrix_linear_le_lem_2338 _ _ _ ((hV.ext _ _).trans_lt (cp n)) h
      refine ⟨_, R.sub_mem hx (R.mul_mem cm h₂), _, R.sub_mem hy (R.mul_mem cm h₁), ?_,
        Valuation.map_sub_lt _ p2 (q _ _ h₂.2.2), ?_, Valuation.map_sub_lt _ matrix_linear_le_lem_512 (q _ _ h₁.2.1), e + c ^ (n + 1) * e',
        _, R.mul_mem (R.pow_mem (matrix_linear_mem_lem_1210 V hC hV β C c1.le) n) (R.mul_mem h₁ h₂), ?_⟩
      · rwa [keep _ _ _ hx.2.1 (q _ _ h₂.2.1)]
      · rwa [keep _ _ _ hy.2.2 (q _ _ h₁.2.2)]
      · simp only [map_add, map_mul, map_pow] at he ⊢
        linear_combination he + algebraMap Ω F c ^ (n + 1) * mvpoly_poly_submodule_exists_lem_6
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one s0 c1
  obtain ⟨x, hx, y, hy, p1, p2, core_arithmetic_ne_zero_lem_70, -, e, r, hr, he⟩ := step n
  have core_arithmetic_le_lem_1694 : V.v (S.matrix_linear_eq_lem_3368 β).1 y = 1 := (hV.core_arithmetic_iff_lem_1046 hy.2.2).2 fun h => by simp [h, Place.artin_galois_eq_zero_lem_4] at core_arithmetic_ne_zero_lem_70
  have lt : b (c ^ (n + 1)) < V.v (S.matrix_linear_eq_lem_3368 β).1 x := by
    rw [map_pow]
    exact ((pow_le_pow_of_le_one zero_le c1.le n.le_succ).trans_lt hn).trans_le (hs x hx p1)
  have be : b e = V.v (S.matrix_linear_eq_lem_3368 β).1 x := by
    have h1 : V.v (S.matrix_linear_eq_lem_3368 β).1 (algebraMap Ω F (c ^ (n + 1)) * r) < V.v (S.matrix_linear_eq_lem_3368 β).1 (x * y) := by
      rw [map_mul, map_mul, core_arithmetic_le_lem_1694, mul_one, hV.ext]
      exact (mul_le_of_le_one_right zero_le hr.2.2).trans_lt lt
    have h2 := Valuation.map_sub_eq_of_lt_left _ h1
    rwa [map_mul, core_arithmetic_le_lem_1694, mul_one, he, add_sub_cancel_right, hV.ext] at h2
  have e0 : 0 < b e := be ▸ zero_le.trans_lt lt
  have e1 : e ≠ 0 := by simpa [pos_iff_ne_zero] using e0
  have κ : b (c ^ (n + 1) / e) < 1 := by rw [map_div₀, div_lt_one₀ e0, be]; exact lt
  set u := 1 + algebraMap Ω F (c ^ (n + 1) / e) * r with hu
  have q : ∀ i, V.v i r ≤ 1 → V.v i u = 1 ∧ V.red i u = 1 := fun i h => by
    have h1 := matrix_linear_le_lem_2338 i _ _ ((hV.ext _ _).trans_lt κ) h
    exact ⟨Valuation.map_one_add_of_lt _ h1, by
      rw [hu, hV.zmod_le_lem_42 _ _ _ (by simp) h1.le, (hV.core_arithmetic_eq_zero_lem_196 _ _ h1.le).2 h1, add_zero, k.one]⟩
  have matrix_linear_le_lem_562 : u ∈ V.Loc β C := R.add_mem R.one_mem (R.mul_mem (matrix_linear_mem_lem_1210 V hC hV β C κ.le) hr)
  have u0 : u ≠ 0 := fun h => by simpa [h] using (q _ hr.2.1).1
  have tensor_liouville_eq_lem_620 : u⁻¹ ∈ V.Loc β C := ⟨fun z hz => z.core_arithmetic_ne_zero_lem_790 hC u0 ((z.core_arithmetic_iff_lem_16 hC u0 (matrix_linear_le_lem_562.1 z hz)).1 fun h => by
    simpa [h, CoreArithmeticNs3360.ev, (q _ hr.2.1).2, Place.tensor_liouville_eq_zero_lem_2 _ hC] using (g.value u matrix_linear_le_lem_562).2 z hz),
    by simp [(q _ hr.2.1).1], by simp [(q _ hr.2.2).1]⟩
  refine ⟨x, hx, _, R.mul_mem hy tensor_liouville_eq_lem_620, p1, ?_, e, e1, be ▸ p2, ?_⟩
  · rwa [hV.zmod_le_lem_74 _ _ _ hy.2.2 tensor_liouville_eq_lem_620.2.2, hV.core_arithmetic_ne_zero_lem_542 (q _ hr.2.2).1, (q _ hr.2.2).2, inv_one, mul_one]
  · rw [← mul_assoc, mul_inv_eq_iff_eq_mul₀ u0, he, hu, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ e1]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
