import Proofs.ArtinGalois.ArtinGaloisNs1388CoreArithmeticNs4008
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura.ComplexAnalyticNs108.ArtinGaloisNs1388
open IntermediateField IsUltrametricDist
noncomputable section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {K : Subfield C} {p : ℕ} [hp : Fact p.Prime] [IsAlgClosed C] [CharZero C]

open Classical in
theorem matrix_linear_eq_of_mvpoly_poly_lem (lt : ‖(p : C)‖ < 1) (hK : ∀ a ∈ K, (‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) ∧ (‖a‖ ≤ 1 → ∃ c ∈ K, ‖a - c ^ p‖ < 1))
    (iso : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ‖σ a‖ = ‖a‖) {N : Subgroup (CoreArithmeticNs4008 K)} (h : N ∈ CoreArithmeticNs112 K) :
    ∃ (n : ℕ) (x y : Fin n → C) (α : C), (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) →
      w ∈ algebraicClosure K C ∧ (∀ g ∈ N ⊓ (complex_analytic_eq_lem_4 K p).ker, g.1 w = w) ∧ ‖w‖ ≤ p) ∧
      (∀ h ∈ (complex_analytic_eq_lem_4 K p).ker, ∑ i, x i * h.1 (y i) = if h ∈ N then 1 else 0) ∧
      ∑ᶠ c : (complex_analytic_eq_lem_4 K p).ker ⧸ N.subgroupOf (complex_analytic_eq_lem_4 K p).ker, c.out.1.1 α = 1 := by
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := artin_galois_exists_lem_142 h
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h
  have ker := artin_galois_iff_lem_420 (K := K) (p := p)
  have combinatoricsGraphDef_234 : (complex_analytic_eq_lem_4 K p).ker.Normal := inferInstance
  generalize (complex_analytic_eq_lem_4 K p).ker = H at *
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card (H ⧸ N.subgroupOf H) = d + 1 := Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ d := by
    have a := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1) (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)⁻¹)
    exact ⟨_, by positivity, a, (Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero).symm.trans_le
      (pow_le_pow_of_le_one (by positivity) a.le d.le_succ)⟩
  obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694, y2⟩ := abelian_heights_lt_lem_46 (NormedField.toAbsoluteValue C) K b r hp.1 norm_add_le_max lt hK iso mvpoly_poly_eq_lem_1986 r1
  obtain ⟨F, hF⟩ : ∃ F : Subfield C, ∀ w, w ∈ F ↔ w ∈ algebraicClosure K C ∧ ∀ g ∈ N ⊓ H, g.1 w = w :=
    ⟨(algebraicClosure K C).toSubfield ⊓ ⨅ g ∈ N ⊓ H, RingHom.eqLocusField (g.1 : C →+* C) (RingHom.id C), fun w => by
      simp only [Subfield.mem_inf, Subfield.mem_iInf]; rfl⟩
  have artinGaloisDef_1050 : y ∈ F := Subfield.closure_le.2 (by
    rintro a ((e | e) | ⟨j, e⟩)
    exacts [(hF a).2 ⟨IntermediateField.algebraMap_mem _ (⟨a, e⟩ : K), fun g _ => g.2.2 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (mvpoly_poly_eq_lem_1986 a e), fun g hg => (polynomial_rings_eq_lem_3516 g).1 hg.1 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (polynomial_rings_eq_lem_6962 e), fun g hg => (ker g).1 hg.2 a j e⟩]) sumDef_200
  obtain ⟨Y, hY⟩ : ∃ Y : H ⧸ N.subgroupOf H → C, ∀ h : H, Y h = h.1.1 y := ⟨fun c => c.out.1.1 y, fun h => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) h
    beta_reduce
    rw [e]
    exact congrArg h.1.1 (((hF y).1 artinGaloisDef_1050).2 n.1.1 ⟨n.2, n.1.2⟩)⟩
  have MatrixLinearNs1718 : Y 1 = y := hY 1
  have act : ∀ (h : H) c, h.1.1 (Y c) = Y (h * c) := fun h c => QuotientGroup.induction_on c fun g => by
    rw [← QuotientGroup.mk_mul, hY, hY]; rfl
  have matrix_linear_eq_zero_lem_114 : ∀ c c' : H ⧸ N.subgroupOf H, c.out.1.1 (Y c') = Y (c * c') := fun c c' => by rw [act, QuotientGroup.out_eq']
  have sep : ∀ c, c ≠ 1 → r < ‖y - Y c‖ := fun c => QuotientGroup.induction_on c fun g c => by
    rw [hY, norm_sub_rev]
    refine y2 g.1.1 g.1.2.2 ((ker _).1 g.2) (by_contra fun e => c ((QuotientGroup.eq_one_iff g).2 ((polynomial_rings_eq_lem_3516 _).2 fun a ha => ?_)))
    exact by_contra fun n => e ⟨a, ha, n⟩
  have inj : Function.Injective Y := fun c c' e => inv_mul_eq_one.1 (by_contra fun n => (sep _ n).not_ge (by
    rw [← matrix_linear_eq_zero_lem_114, ← e, matrix_linear_eq_zero_lem_114, inv_mul_cancel, MatrixLinearNs1718, sub_self, norm_zero]; exact abelianHeightsDef_526))
  let T := F.toSubring ⊓ CoreArithmeticNs16 C
  have YT : ∀ c, Y c ∈ T := fun c => QuotientGroup.induction_on c fun g => by
    rw [hY]
    exact ⟨(hF _).2 ⟨mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 ((hF y).1 artinGaloisDef_1050).1).algHom (CoreArithmeticNs4008.mvpoly_poly_exists_of_ideal_prime_lem g.1).toAlgHom),
      fun n hn => g.1.1.symm_apply_eq.1 (((hF y).1 artinGaloisDef_1050).2 (g.1⁻¹ * n * g.1) ⟨n1.conj_mem' _ hn.1 _, combinatoricsGraphDef_234.conj_mem' _ hn.2 _⟩)⟩,
      (g.1.2.1 y).trans_le core_arithmetic_le_lem_1694⟩
  have cd : (Finset.univ.erase (1 : H ⧸ N.subgroupOf H)).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ c ∈ Finset.univ.erase 1, (y - Y c) := ⟨_, rfl⟩
  have D1 : (p : ℝ)⁻¹ ≤ ‖D‖ := r2.trans (by
    rw [hD, norm_prod, ← cd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abelianHeightsDef_526) fun c hc => (sep c (Finset.ne_of_mem_erase hc)).le)
  have CoreArithmeticNs646 : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) D1
  have val_iff_lem_160 : ∀ w ∈ T, w / D ∈ F ∧ ‖w / D‖ ≤ p := fun w hw => ⟨div_mem hw.1 (hD ▸ prod_mem fun c _ => sub_mem artinGaloisDef_1050 (YT c).1), by
    rw [norm_div, div_le_iff₀ CoreArithmeticNs646]
    exact le_trans hw.2 ((inv_le_iff_one_le_mul₀' (by positivity)).1 D1)⟩
  have sqrtDef_16 : y ∈ T := ⟨artinGaloisDef_1050, core_arithmetic_le_lem_1694⟩
  refine ⟨d + 1, fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i / D, fun i => y ^ i.1, y ^ d / D, fun w hw => ?_,
    fun h hh => ?_, ?_⟩
  · rw [← and_assoc, ← hF]
    obtain rfl | ⟨i, rfl | rfl⟩ := hw
    · exact val_iff_lem_160 _ (pow_mem sqrtDef_16 d)
    · refine val_iff_lem_160 _ ?_
      rw [show Lagrange.nodal (Finset.univ.erase 1) Y = (Lagrange.nodal (Finset.univ.erase 1) fun c => (⟨Y c, YT c⟩ : T)).map
        T.subtype by simp [Lagrange.nodal, Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · exact ⟨pow_mem artinGaloisDef_1050 _, (artin_galois_le_of_nat_deg_lem core_arithmetic_le_lem_1694 _).trans p1.le⟩
  · simp only [map_pow, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i * h.1 y ^ i,
      ← Polynomial.eval_eq_sum_range' (by rw [Lagrange.natDegree_nodal, cd]; exact d.lt_succ_self)]
    split_ifs with c
    · rw [((hF y).1 artinGaloisDef_1050).2 h ⟨c, hh⟩, Lagrange.eval_nodal, ← hD, div_self (norm_pos_iff.1 CoreArithmeticNs646)]
    · rw [← hY ⟨h, hh⟩, Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨mt (QuotientGroup.eq_one_iff (N := N.subgroupOf H) ⟨h, hh⟩).1 c,
        Finset.mem_univ _⟩), zero_div]
  · have := Lagrange.coeff_eq_sum (s := Finset.univ) inj.injOn (P := Polynomial.X ^ d) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, hd]; exact_mod_cast d.lt_succ_self)
    rw [Finset.card_univ, hd, Nat.add_sub_cancel, Polynomial.coeff_X_pow_self] at this
    rw [finsum_eq_sum_of_fintype, this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD, ← MatrixLinearNs1718, map_div₀, map_pow, map_prod, matrix_linear_eq_zero_lem_114, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg _ (Finset.prod_equiv (Equiv.mulLeft c) (fun i => by simp) fun i _ => by rw [map_sub, matrix_linear_eq_zero_lem_114, matrix_linear_eq_zero_lem_114, mul_one]; rfl)

end
end PureShimura.ComplexAnalyticNs108.ArtinGaloisNs1388
