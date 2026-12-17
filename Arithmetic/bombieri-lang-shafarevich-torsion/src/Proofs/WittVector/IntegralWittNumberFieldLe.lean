import Proofs.NumberField.NumberFieldMatrixFinrank3
import Proofs.General.AuxLemmas209

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs2838
variable {A : AuxStruct6}

private theorem aux_le_lem_2621 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k} (h : E.AuxNs3959 π E')
    (s q : A.AuxStruct4) (e : ℕ) :
    AuxStruct315.rel ((E'.aux_decl_973 e).map (aux_sym_8762 (π.aux_sym_81 s, π.aux_sym_81 q) e) : (A.aux_sym_81 π).M.Sub Unit)
      (A.aux_sym_27 π ((E.aux_decl_973 e).map (aux_sym_8762 ((s : A.F), (q : A.F)) e))) ≤ aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) := by
  have low := A.B.matrix_fld_2 π (aux_sym_8762 (s, q) e) (E.aux_decl_973 e)
  rw [aux_sym_10033.eq_of_ring_hom_lem_368, aux_sym_137, aux_sym_10033.eq_of_ring_hom_lem_368] at low
  refine (AuxStruct315.aux_le_lem_9646 _ low).trans ?_
  rw [← aux_sym_3844.aux_eq_lem_6490, ← A.B.aux_sym_9838 π (E.aux_decl_973 e),
    ← aux_sym_3844.aux_eq_lem_7888 (AuxNs3802.AuxNs2286.aux_le_lem_9334 E h e)]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (AuxStruct318.aux_le_lem_1306 _ _ _ _)


private theorem aux_lem_26122 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k} (h : E.AuxNs3959 π E')
    {s q : A.AuxStruct4} (hs : E'.aux_sym_10349 (π.aux_sym_81 s, π.aux_sym_81 q)) : E.aux_sym_10349 ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.aux_sym_9587 v 0 0 : A.AuxStruct4) * s + (E.aux_sym_9587 v 0 1 : A.AuxStruct4) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, aux_sym_9362] using h₀
  simpa [aux_sym_10033.AuxStruct29.aux_sym_378, h.1 v, aux_sym_9362] using congrArg π.aux_sym_81 int

private theorem aux_lem_11009 {k : ℕ} (E : A.B.AuxNs3693 k) (π : A.aux_sym_7730) (E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k) (s q : A.AuxStruct4)
    (h : E.AuxNs3959 π E') (hs' : E'.aux_sym_10349 (π.aux_sym_81 s, π.aux_sym_81 q)) :
    dist (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), (q : A.F)))) (E'.aux_sym_347 (π.aux_sym_81 s, π.aux_sym_81 q)) ^ 2 ≤
      4 * E.aux_sym_5734 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1))) := by
  have hp := aux_lem_26122 E h hs'
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by rw [aux_sym_10033.AuxStruct29.aux_sym_5734, h.2.2, aux_sym_10033.AuxStruct29.aux_sym_5734]
  have hx : AuxNs3783 (E'.aux_sym_347 (π.aux_sym_81 s, π.aux_sym_81 q)) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (h_step_10213 ▸ E'.aux_eq_lem_13012 hs' ▸ E'.aux_lem_3719 hs'.1)
  have hy : AuxNs3783 (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), (q : A.F)))) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (AuxStruct6.aux_lem_9393 π (E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1))
  have mean : (E'.aux_sym_347 (π.aux_sym_81 s, π.aux_sym_81 q)).aux_sym_181 = (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), (q : A.F)))).aux_sym_181 := by
    rw [AuxStruct6.aux_eq_lem_3563, ← E.aux_eq_lem_13012 hp, ← E'.aux_eq_lem_13012 hs', E.sum_eq_lem_765 hp.1, E'.sum_eq_lem_765 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact AuxStruct6.aux_eq_lem_3563 π (E.z v)
  have l1 : ∫ a, AuxStruct315.rel ((E'.aux_sym_347 (π.aux_sym_81 s, π.aux_sym_81 q)).step a)
      ((A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1))) := by
    rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hy.aux_sym_7862.low a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hx.2.2 a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [AuxNs6798.finset_sum_eq_lem_166 _ fun a => AuxStruct315.rel ((E'.aux_sym_347 (π.aux_sym_81 s, π.aux_sym_81 q)).step a)
      ((A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [AuxStruct6.aux_sym_4084, AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 hp, ← h_step_10213, AuxNs6798.aux_eq_lem_7220 E' hs']
    exact aux_le_lem_2621 E h s q _
  have law := (aux_sym_6440.integral_dist_le_lem_3 hx.aux_sym_7862 hy.aux_sym_7862).1
  rw [aux_sym_6440.integral_eq_lem_40 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.aux_sym_5734.cast_nonneg (α := ℝ))]

private theorem aux_eq_lem_6979 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.aux_sym_10349 p) : D.aux_sym_10349 (c • p) ∧ D.aux_sym_347 (c • p) = D.aux_sym_347 p := by
  have off : D.aux_sym_10349 (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.aux_eq_lem_13012 off, ← D.aux_eq_lem_13012 hp]
  exact aux_sym_6440.ext (funext fun a => (D.aux_sym_7152 (D.aux_sym_204 a)).aux_eq_lem_6979 p hc)

end AuxNs2838
open AuxNs2838

theorem aux_lem_22951 : AuxNs2838 := by
  intro A k R H N z C
  have rr : (C.E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast AuxNs5800.aux_eq_lem_14167 C
  refine ⟨AuxNs5800.aux_sym_5624 C.E, AuxNs5800.aux_decl_660 C.E,
    ⟨AuxNs5800.aux_le_lem_6842 AuxNs3802.aux_lem_7774 C.E, AuxNs5800.sum_le_of_ring_hom_finset_lem AuxNs3802.aux_lem_7774 C.E⟩,
    ⟨AuxNs5800.aux_le_lem_5955 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (AuxNs5800.log_sum_le_of_finset_lem_2 AuxNs3802.aux_lem_25956 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.aux_sym_5829
    simp only [hz, C.aux_sym_7207, rr, aux_sym_10964]
    have aux_sym_6806 : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := AuxNs3802.aux_lem_31022 A C P hP
  have hE := hex.choose_spec
  have h_step_48868 : P.aux_sym_81 (Q : A.AuxStruct4) = (Q : aux_sym_7243 P.1) := by simp [Pair.aux_sym_81]
  have hc : (Q : aux_sym_7243 P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have h_step_46977 : P.aux_sym_81 s = (Q : aux_sym_7243 P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have h_step_37807 : (Q : aux_sym_7243 P.1) ^ ((P.1 : ℕ) - 2) * (Q : aux_sym_7243 P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (aux_sym_7243 P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (aux_sym_7243 P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.AuxStruct4 := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.AuxStruct4) * s with h_step_47902
  have h_step_11355 : P.aux_sym_81 s' = σ.coeff 0 := by
    rw [h_step_47902, map_mul, map_natCast, h_step_46977, Nat.cast_pow, ← mul_assoc, h_step_37807, one_mul]
  have h_step_51668 : hex.choose.aux_sym_10349 (P.aux_sym_81 s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378, hE.1 v, C.aux_sym_9587 v, AuxNs2799.aux_sym_118, h_step_11355, sub_eq_add_neg] using hu
  have aux_sym_2202 : (P.aux_sym_81 s, P.aux_sym_81 (Q : A.AuxStruct4)) = (Q : aux_sym_7243 P.1) • (P.aux_sym_81 s', (1 : aux_sym_7243 P.1)) := by
    rw [h_step_11355, h_step_46977, h_step_48868]
    simp [Prod.smul_mk]
  obtain ⟨h_step_16646, aux_sym_2389⟩ := aux_eq_lem_6979 hex.choose (P.aux_sym_81 s', 1) hc h_step_51668
  rw [← aux_sym_2202] at h_step_16646 aux_sym_2389
  have d := aux_lem_11009 C.E P hex.choose s (Q : A.AuxStruct4) hE h_step_16646
  have hres : auxDef_5373 σ = auxDef_5373 (P.2 s') := by
    simp only [auxDef_5373]
    rw [← h_step_11355]
    rfl
  have aux_sym_9212 := AuxNs3802.aux_lem_17805 A C P hex.choose s' hE inj h_step_51668
  rw [hres, aux_sym_9212, ← aux_sym_2389, AuxNs5800.finset_sum_eq_lem_13 C.E hex, ← rr]
  simpa [aux_decl_476] using d

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
