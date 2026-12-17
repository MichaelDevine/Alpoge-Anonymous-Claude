import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Analytic.ComplexAnalyticEventuallyEq
import Proofs.Polynomial.PolyComplexAnalytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P
namespace AuxNs2207

open Polynomial Filter Topology

noncomputable section

theorem aux_ne_zero_lem_1042 {u : AuxStruct4} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem aux_ne_zero_lem_297 (n : ℕ) (hn : n ≠ 0) : (n : AuxStruct4) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem aux_eq_lem_2523 (f : AuxStruct4) : aux_sym_5212 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : aux_sym_4746) = ((g : ℂ → ℂ) : aux_sym_4746)
  congr 1
  funext t
  simp

theorem aux_eq_lem_7520 (h0 : AuxNs49) (e e' : ℕ+) : (aux_sym_5212 e').comp (aux_sym_5212 e) = aux_sym_5212 (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem le_of_poly_complex_lem_6 (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have aux_sym_5102 : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root aux_sym_5102, h1]
    omega

theorem poly_complex_ne_zero_lem_11 (h0 : AuxNs49) (h1 : aux_sym_918) (ν : ℕ) :
    ∀ (F : AuxStruct4[X]) (aux_sym_3129 : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity aux_sym_3129 = ν → 0 < ν →
      ∃ (e : ℕ+) (y : AuxStruct4), ev y = aux_sym_3129 ∧ (F.map (aux_sym_5212 e)).IsRoot y := by
  classical
  have : IsDomain AuxStruct4 := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F aux_sym_3129 hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity aux_sym_3129 = 1 := by
    rw [← iterate_derivative_map, le_of_poly_complex_lem_6 _ _ _ (by omega), hν]
    omega
  obtain ⟨aux_sym_2778, hy1, hr1⟩ := h1 _ aux_sym_3129 hd
  obtain ⟨G, hG⟩ : ∃ G : AuxStruct4[X], G = taylor aux_sym_2778 F := ⟨_, rfl⟩
  have h_step_45444 : G.map ev = taylor aux_sym_3129 (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have h_step_41509 : taylor aux_sym_3129 (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have aux_sym_6778 : (taylor aux_sym_3129 (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have h_step_38519 : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [h_step_45444]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have h_step_48965 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [h_step_45444, ← aux_sym_6778]; exact trailingCoeff_nonzero_iff_nonzero.mpr h_step_41509
    rwa [coeff_map] at h2
  have aux_sym_4153 : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval aux_sym_2778 = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (aux_ne_zero_lem_297 _ (Nat.factorial_ne_zero _))
  by_cases h_step_44196 : G.coeff 0 = 0
  · refine ⟨1, aux_sym_2778, hy1, ?_⟩
    have hm : F.map (aux_sym_5212 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext aux_eq_lem_2523
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact h_step_44196
  choose! k u hu hku using h0.2.1
  have h_step_42514 : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, h_step_44196⟩
  obtain ⟨aux_sym_7933, h_step_24072, aux_sym_2099⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, h_step_42514⟩
  have h_step_17229 : aux_sym_7933 < ν := Finset.mem_range.mp (Finset.mem_filter.mp h_step_24072).1
  have h_step_10728 : G.coeff aux_sym_7933 ≠ 0 := (Finset.mem_filter.mp h_step_24072).2
  obtain ⟨p, u0, hu0, h_step_43971, h_step_15087⟩ : ∃ (p : ℕ) (u0 : AuxStruct4), IsUnit u0 ∧ G.coeff aux_sym_7933 = aux_sym_987 ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - aux_sym_7933) := by
    refine ⟨k (G.coeff aux_sym_7933), u (G.coeff aux_sym_7933), hu _ h_step_10728, hku _ h_step_10728, ?_⟩
    intro l hl aux_sym_8854
    have h := aux_sym_2099 l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, aux_sym_8854⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - aux_sym_7933))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := h_step_38519 aux_sym_7933 h_step_17229
      rw [h_step_43971, h, pow_zero, one_mul] at h3
      exact aux_ne_zero_lem_1042 hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - aux_sym_7933 := ⟨⟨ν - aux_sym_7933, by omega⟩, rfl⟩
  have h_step_13756 : ∀ l, ∃ c : AuxStruct4, aux_sym_987 ^ (p * ν) * c = aux_sym_5212 e (G.coeff l) * aux_sym_987 ^ (p * l) := by
    intro l
    by_cases aux_sym_8854 : G.coeff l = 0
    · exact ⟨0, by rw [aux_sym_8854, map_zero, mul_zero, zero_mul]⟩
    by_cases h_step_39763 : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h_step_39763
      exact ⟨aux_sym_5212 e (G.coeff (ν + d)) * aux_sym_987 ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := h_step_15087 l hl aux_sym_8854
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - aux_sym_7933) + p * l := Nat.add_le_add_right hm _
          _ = (ν - aux_sym_7933) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨aux_sym_987 ^ d * aux_sym_5212 e (u (G.coeff l)), ?_⟩
      have hgl := hku _ aux_sym_8854
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, aux_eq_lem_7895, ← pow_mul]
      calc aux_sym_987 ^ (p * ν) * (aux_sym_987 ^ d * aux_sym_5212 e (u (G.coeff l)))
          = aux_sym_987 ^ (p * ν + d) * aux_sym_5212 e (u (G.coeff l)) := by ring
        _ = aux_sym_987 ^ ((e : ℕ) * k (G.coeff l) + p * l) * aux_sym_5212 e (u (G.coeff l)) := by rw [← hd]
        _ = aux_sym_987 ^ ((e : ℕ) * k (G.coeff l)) * aux_sym_5212 e (u (G.coeff l)) * aux_sym_987 ^ (p * l) := by ring
  choose c hc using h_step_13756
  have htne : ∀ n : ℕ, aux_sym_987 ^ n ≠ 0 := fun n => pow_ne_zero n aux_ne_zero_lem_810
  have h_step_28915 : c ν = aux_sym_5212 e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (aux_sym_5212 e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have h_step_1166 : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [aux_sym_4153, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have h_step_42069 : c aux_sym_7933 = aux_sym_5212 e u0 := by
    have h2 := hc aux_sym_7933
    rw [h_step_43971, map_mul, map_pow, aux_eq_lem_7895, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * aux_sym_7933 = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel h_step_17229.le]
    have h4 : aux_sym_987 ^ (p * ν) * c aux_sym_7933 = aux_sym_987 ^ (p * ν) * aux_sym_5212 e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : aux_sym_987 ^ (p * ν) * c (ν + d + 1) =
        aux_sym_987 ^ (p * ν) * (aux_sym_5212 e (G.coeff (ν + d + 1)) * aux_sym_987 ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, aux_eq_zero_lem_2010,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have h_step_10993 : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : AuxStruct4[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have h_step_3871 : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (h_step_10993 l (by omega)).symm
  have h_step_22721 : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, h_step_3871]
  have h_step_10284 : (H.map ev).coeff ν ≠ 0 := by rw [h_step_22721, h_step_28915, aux_eq_lem_2963]; exact h_step_48965
  have h_step_5908 : H.map ev ≠ 0 := fun h => h_step_10284 (by rw [h, coeff_zero])
  have aux_sym_8921 : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_step_22721]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero h_step_10284
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree h_step_5908, aux_sym_8921]; exact_mod_cast hpos.ne')
  have h_step_8699 : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos h_step_5908).mpr hz
  have h_step_52370 : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff h_step_5908).mp hcon
    have aux_sym_2439 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact h_step_5908 hq
    have h_step_8192 : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) aux_sym_2439, natDegree_pow,
        natDegree_X_sub_C, aux_sym_8921] at h2
      omega
    have h_step_49011 : q.coeff 0 ≠ 0 := fun h => aux_sym_2439 (by rw [eq_C_of_natDegree_eq_zero h_step_8192, h, C_0])
    rw [eq_C_of_natDegree_eq_zero h_step_8192, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have aux_sym_514 := congrArg (fun P => P.coeff aux_sym_7933) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 aux_sym_514
    rw [h_step_22721, h_step_1166, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have h_step_18726 : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h h_step_49011
    rw [h_step_22721, h_step_42069, aux_eq_lem_2963, h_step_18726, neg_zero, zero_pow (by omega : ν - aux_sym_7933 ≠ 0), zero_mul,
      zero_mul] at aux_sym_514
    exact aux_ne_zero_lem_1042 hu0 aux_sym_514
  obtain ⟨e', y2, hy2, aux_sym_4352⟩ := ih _ h_step_52370 H z h_step_5908 rfl h_step_8699
  refine ⟨e' * e, aux_sym_5212 e' (aux_sym_5212 e aux_sym_2778) + aux_sym_987 ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, aux_eq_zero_lem_2010, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, aux_eq_lem_2963, aux_eq_lem_2963, hy1]
  have h_step_41074 : (G.map ((aux_sym_5212 e').comp (aux_sym_5212 e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (aux_sym_5212 e').comp (aux_sym_5212 e)) (p := G)
    omega
  have h_step_3066 : (H.map (aux_sym_5212 e')).natDegree < N := by
    have h2 := natDegree_map_le (f := aux_sym_5212 e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [h_step_3871]
      exact h_step_10993 l hl
    omega
  have key : (G.map ((aux_sym_5212 e').comp (aux_sym_5212 e))).eval (aux_sym_987 ^ (p * e') * y2) = 0 := by
    have h_step_11167 := aux_sym_4352
    rw [IsRoot.def, eval_eq_sum_range' h_step_3066] at h_step_11167
    rw [eval_eq_sum_range' h_step_41074]
    calc ∑ i ∈ Finset.range N, (G.map ((aux_sym_5212 e').comp (aux_sym_5212 e))).coeff i * (aux_sym_987 ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, aux_sym_5212 e' (aux_sym_987 ^ (p * ν)) * ((H.map (aux_sym_5212 e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, h_step_3871, RingHom.comp_apply]
          have hci := congrArg (aux_sym_5212 e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [aux_eq_lem_7895] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = aux_sym_5212 e' (aux_sym_987 ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (aux_sym_5212 e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [h_step_11167, mul_zero]
  rw [← aux_eq_lem_7520 h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem aux_lem_10018 (h0 : AuxNs49) (h1 : aux_sym_918) : polyComplexDef_18 := by
  intro F aux_sym_3129 hF hr
  exact poly_complex_ne_zero_lem_11 h0 h1 _ F aux_sym_3129 hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end AuxNs2207

theorem aux_lem_28369 : polyComplexDef_18 := AuxNs2207.aux_lem_10018 aux_lem_14565 aux_lem_13358

end aux_sym_1422.P
