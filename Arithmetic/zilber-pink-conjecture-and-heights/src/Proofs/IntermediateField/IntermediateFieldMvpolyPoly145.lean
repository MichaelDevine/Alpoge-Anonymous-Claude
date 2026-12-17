import Proofs.MvPolynomial.MvpolyPolyMatrixLe32
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.E
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 Filter Topology
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 aux_sym_4240 aux_sym_4958 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxNs32 mvpolyComplexDef_27 aux_sym_7026 aux_sym_4323 mvpolyOptionDef aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 aux_sym_907 aux_sym_81 aux_sym_68 eq_of_complex_lem_1012)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.R (aux_le_lem_2790 aux_sym_2988 aux_sym_8601)

theorem aux_sym_4329 (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (h3 : aux_sym_9078.aux_sym_3096.aux_sym_5587) (f2 : aux_sym_2859.aux_sym_4354) (aux_sym_2765 : aux_sym_9774) : auxDef_12049 := by
  rintro D C ζ aux_sym_9820 m n ⟨ce, aux_sym_6827⟩
  obtain ⟨c, hC⟩ := aux_sym_2765 D C
  obtain ⟨e, he⟩ := aux_le_lem_2790 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ aux_sym_5412 hX hY aux_sym_8690 W hW p hp ⟨q, a, q0, aux_sym_1323, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, h_step_10618⟩ := aux_sym_8690.aux_sym_8060 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, eq_of_complex_lem_1012]
  have aux_sym_6589 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [aux_sym_9078.aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (aux_sym_8690.bas.2 i), aux_sym_9078.aux_sym_3096.aux_eq_lem_4, h_step_10618]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, aux_sym_6438⟩ := h3 _ L T aux_sym_5412.basis _ (aux_sym_5412.hs i).1
      have aux_sym_6135 := aux_sym_8601 φ (aux_sym_5412.hs i).aux_sym_6480 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, aux_sym_6589] at aux_sym_6135
      have := aux_sym_9078.AuxNs6879.poly_complex_le_of_mvpoly_lem a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (aux_sym_6438 _ _ (one_le_pow₀ one_le_two) (aux_sym_5412.hs i) k)).1) _ aux_sym_6135
      exact ⟨this.1, this.2.trans (a2 ▸ aux_sym_2988 aux_sym_5412 i)⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_9078.AuxNs6879.finrank_lem_8 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast aux_sym_5412.pos.ne')
  have aux_sym_9236 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (aux_sym_3657 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have aux_sym_7472 : C.AuxStruct101 k x := ⟨hτ, aux_sym_5336, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ aux_sym_9236 _) aux_sym_9820.2, fun c c₁ => by
    have := div_mem (aux_sym_9236 (I.u false c)) (aux_sym_9236 (I.u false c₁))
    rwa [hr c, hr c₁, aux_sym_138, aux_sym_138, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.AuxNs211 k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← aux_sym_138, ← hr c, mul_assoc]
    refine ⟨aux_sym_3657 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have aux_sym_8367 : ∀ x ∈ aux_sym_4464 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [aux_sym_9078.aux_sym_3096.aux_lem_9595 _ hx, aux_sym_9078.aux_sym_3096.aux_lem_9595 _ hx]; rfl
    have aux_sym_8407 := (aux_sym_5412.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [aux_sym_8367 _ (aux_sym_9078.aux_sym_3096.aux_sym_1568 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [aux_sym_8367 _ (aux_sym_5412.hs _).aux_sym_6480, aux_sym_6589] at aux_sym_8407
    have aux_sym_6691 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (aux_sym_8407.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, aux_sym_6544⟩ := he X Y _ W hX hY hW (by simpa using aux_sym_5555)
  refine ⟨(aux_sym_6827 _ k _ aux_sym_7472 ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨aux_sym_5940, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (aux_sym_151 C).model.aux_sym_4076 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (norm_prod_le_of_complex_lem_14 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (aux_sym_6544.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) aux_sym_5940 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((aux_sym_151 C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end aux_sym_6671.H.E
