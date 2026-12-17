import Mathlib
import Proofs.Matrix.MatrixFinrankSubmoduleMem3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs3264

open Finset

noncomputable section

theorem lt_of_complex_lem_20 {n : ℕ} (P : AuxStruct203 n) (u : ℂ) (hu : u ∈ AuxNs14) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : aux_sym_2758 u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_eq_lem_101, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.complex_dist_fld k (aux_sym_2758 u) hq
  have h2 := P.fld_2935
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (aux_sym_2758 u)).im := by
    simp [AuxStruct203.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem aux_lem_18583 (E X z s : ℕ) (hz2 : 2 ≤ z) (h_step_40277 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have aux_sym_4200 : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := aux_sym_4200.symm

def auxDef_3681 {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem prod_eq_of_complex_finset_lem {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ auxDef_3681 T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [auxDef_3681, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [auxDef_3681, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem eq_of_finset_lem_172 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem eq_of_finset_lem_161 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← eq_of_finset_lem_172 m s, ← eq_of_finset_lem_172 m' s, h]

theorem mvpoly_complex_eq_of_finset_lem_2 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [eq_of_finset_lem_172]

end

end aux_sym_1422.H.AuxNs3264

namespace aux_sym_1422.H

open aux_sym_1422.H.AuxNs3264 Finset

theorem aux_lem_24423 (h_step_55372 : cardDef_52) (h1b : finsetCardDef_15) (h2 : AuxNs138) : aux_sym_9345 := by
  classical
  intro n P S i k i' k' v1 v2 aux_sym_4990 x z δ hconst h_step_20312 hv1 h_step_47417 h_step_52325 h_step_23446 aux_sym_3543 h_step_52683 hrel h_step_49645
    aux_sym_9897 h_step_31198 hz2 h_step_40277 hδ h_step_37160 J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := AuxNs78 S i k i' k' with hT
  have aux_sym_395 : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ aux_sym_4990, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (h_step_52683 (Finset.mem_coe.2 hu))⟩
  have h_step_51829 : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have aux_sym_6739 : ∀ (a : Fin n), ∀ u ∈ aux_sym_4990, 0 < (P.β u a).im :=
    fun a u hu => lt_of_complex_lem_20 P u (h_step_52683 (Finset.mem_coe.2 hu)) a
  have h_step_51954 : v1 ∈ T := h_step_51829 v1 h_step_20312 (by rcases hv1 with h | h <;> simp [h])
  have h_step_12254 : v2 ∈ T := h_step_51829 v2 h_step_23446 (by rcases aux_sym_3543 with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases aux_sym_3543 with h | h
    · exact h_step_47417 h
    · exact h_step_52325 h
  have h_step_27877 : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, h_step_12254⟩
  set aux_sym_1183 := (T.erase v1).erase v2 with aux_sym_10464
  have h_step_55692 : aux_sym_1183.card + 2 = T.card := by
    rw [aux_sym_10464, Finset.card_erase_of_mem h_step_27877, Finset.card_erase_of_mem h_step_51954]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, h_step_51954⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem h_step_51954
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, h_step_27877⟩
      omega
    omega
  have h_step_11852 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have aux_sym_6438 := Finset.card_singleton k'
    omega
  have aux_sym_1323 : complexFinsetDef_2 P.β aux_sym_4990 x (T.erase v1) v1 := by
    refine aux_lem_14793 n P.β aux_sym_4990 x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨aux_sym_6739 i u hu, aux_sym_6739 k u hu⟩)
      hrel aux_sym_9897 (fun hik h_step_10227 => aux_sym_395 i _ (fun hiS => Finset.mem_erase.2 ⟨?_, h_step_51829 i hiS (by simp)⟩))
      (fun hik h_step_41242 => aux_sym_395 k _ (fun h_step_16911 => Finset.mem_erase.2 ⟨?_, h_step_51829 k h_step_16911 (by simp)⟩))
    · rw [h_step_10227]; exact hik
    · rw [h_step_41242]; exact fun h => hik h.symm
  have aux_sym_1492 : complexFinsetDef_2 P.β aux_sym_4990 x aux_sym_1183 v2 := by
    refine aux_lem_14793 n P.β aux_sym_4990 x 1 i' k' v2 aux_sym_1183 aux_sym_3543 (fun u hu => ⟨aux_sym_6739 i' u hu, aux_sym_6739 k' u hu⟩)
      h_step_49645 h_step_31198 (fun hik h_step_10227 => aux_sym_395 i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_step_47417 h.symm, h_step_51829 i' hiS (by simp)⟩⟩))
      (fun hik h_step_41242 => aux_sym_395 k' _ (fun h_step_16911 => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => h_step_52325 h.symm, h_step_51829 k' h_step_16911 (by simp)⟩⟩))
    · rw [h_step_10227]; exact hik
    · rw [h_step_41242]; exact fun h => hik h.symm
  have r1 := aux_lem_2646 n P.β aux_sym_4990 x (T.erase v1) v1 (8 * E) E aux_sym_1323
  rw [Finset.insert_erase h_step_51954] at r1
  have r2 := aux_lem_2646 n P.β aux_sym_4990 x aux_sym_1183 v2 (8 * E + E) (2 * E) aux_sym_1492
  rw [aux_sym_10464, Finset.insert_erase h_step_27877] at r2
  have aux_sym_1252 := finrank_complex_le_of_finset_lem P.β aux_sym_4990 x (8 * E + E + 2 * E) (2 * (2 * E)) aux_sym_1183
  have aux_sym_8663 := h2 n P.β aux_sym_4990 x z δ (8 * E + E + 2 * E) hδ h_step_37160
  have aux_sym_1726 := h_step_55372 z δ (8 * E + E + 2 * E) (by omega) h_step_40277 hδ
  have hrank : Module.finrank ℂ (submoduleComplexFinsetDef P.β aux_sym_4990 x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ aux_sym_1183.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← aux_sym_10464] at r2
    calc Module.finrank ℂ (submoduleComplexFinsetDef P.β aux_sym_4990 x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (submoduleComplexFinsetDef P.β aux_sym_4990 x (8 * E + E + 2 * E) (2 * (2 * E)) aux_sym_1183)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ aux_sym_1183.card *
            Module.finrank ℂ (submoduleComplexFinsetDef P.β aux_sym_4990 x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ aux_sym_1183.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := aux_sym_8663.trans aux_sym_1726
          have aux_sym_10106 := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ aux_sym_1183.card) this
          omega
  have h_step_16063 : (E + 1) ^ (z - 2) ≤ (finsetDef_62 J' (8 * E)).card := by
    have aux_sym_8036 : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E aux_sym_8036
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have h_step_41027 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, h_step_41027]
    omega
  have hlt := aux_lem_18583 E (δ ^ 8) z aux_sym_1183.card hz2 h_step_40277 (by omega) hK
  let W := submoduleComplexFinsetDef P.β aux_sym_4990 x (8 * E) E T
  let ι := finsetDef_436 J' (8 * E) × (T → Fin (E + 1))
  have h_step_10088 : Fintype.card ι = (finsetDef_62 J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let aux_sym_425 : ι → W := fun q => ⟨fun u : aux_sym_4990 => mono P.β x q.1.1 (auxDef_3681 T (fun s => (q.2 s : ℕ))) u,
    aux_lem_27281 P.β aux_sym_4990 x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [auxDef_3681, hk])
      (fun k => by
        unfold auxDef_3681
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have aux_sym_9871 : ∀ (q : ι) (u : aux_sym_4990), ((aux_sym_425 q : W) : aux_sym_4990 → ℂ) u =
      mono P.β x q.1.1 (auxDef_3681 T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [h_step_10088]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (aux_sym_1183.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (finsetDef_62 J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [h_step_55692]
          exact Nat.mul_le_mul_right _ h_step_16063
  have h_step_45328 : ¬ LinearIndependent ℂ aux_sym_425 := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, aux_sym_2439⟩ := Fintype.not_linearIndependent_iff.1 h_step_45328
  have hg' : ∀ u : aux_sym_4990, ∑ q : ι, g q * mono P.β x q.1.1 (auxDef_3681 T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : aux_sym_4990 → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, aux_sym_9871] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ finsetDef_62 J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : finsetDef_436 J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact aux_sym_2439 hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (eq_of_finset_lem_161 h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ finsetDef_62 J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with h_step_23904
      · rw [← h_step_23904, eq_of_finset_lem_172]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (finsetDef_62 J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, mvpoly_complex_eq_of_finset_lem_2]
    simp only [mono, prod_eq_of_complex_finset_lem]
    ring

end aux_sym_1422.H
