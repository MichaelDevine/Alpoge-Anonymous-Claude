import Proofs.ArtinGalois.ArtinGaloisNs2942ArtinGaloisEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
open ArtinGaloisNs1868.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

theorem artin_galois_eq_lem_10474 {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem artin_galois_exists_lem_228 {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem submoduleDef_200 (h : CoreArithmeticStruct40) {t : L} (ht : Transcendental K t) (S : Finset (CoreArithmeticNs226 K L)) (a : CoreArithmeticNs226 K L → K) :
    ∃ y : L, ∀ P : CoreArithmeticNs226 K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := separable_exists_lem_6 ht
  have hj := (h.IsAbsExistsPred204 K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * genus K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (val_iff_lem_160 K t)⁻.degree := by
    rw [finrank_deg_eq_lem_2 ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, IsConvexMeasureExistsPred2 R : CoreArithmeticNs1746 K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (val_iff_lem_160 K t)⁻) (n • (val_iff_lem_160 K t)⁻ - ∑ R ∈ S, IsConvexMeasureExistsPred2 R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * genus K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (abs_le_lem_1042 P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, artin_galois_exists_lem_228]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (val_iff_lem_160 K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, artin_galois_exists_lem_228, supp_eq_lem_4, max_eq_right (neg_nonpos.2 ((P.val_eq_zero_lem_16 t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using artin_galois_iff_lem_392.1 hx P, fun h_step_hyp_36616 => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (val_iff_lem_160 K t)⁻ - ∑ R ∈ S, IsConvexMeasureExistsPred2 R : CoreArithmeticNs1746 K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left h_step_hyp_36616, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem finrank_card_iff_of_abs_lem {t : L} (ht : Transcendental K t) (h1 : ∀ P : CoreArithmeticNs226 K L, |P.nat_deg_exists_lem t| ≤ 1) :
    (val_iff_lem_160 K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (val_iff_lem_160 K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (val_iff_lem_160 K t)⁺.support ↔ 0 < P.nat_deg_exists_lem t := fun P => by
    rw [Finsupp.mem_support_iff, artin_galois_eq_lem_10474, supp_eq_lem_4]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.val_lt_lem_2 t0)⟩
  have e := finrank_deg_eq_lem_6 ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [artin_galois_eq_lem_10474, supp_eq_lem_4]
    omega] at e
  simpa using e

theorem finrank_card_val_exists_lem (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W g Q) (hν : ν.ConvexMeasureAlgebraNs) :
    ∃ z ∈ tendsto_eq_lem_112 W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), WittSubspaceWeightNs2 W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have h_eq_hyp_3754 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have h_step_hyp_40382 := hb.2.2.1
  have h_ne_zero_hyp_1932 := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.combinatorics_graph_eq_lem_462 K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := fun V => (h_step_hyp_40382 V).1
  have matrix_linear_mem_lem_1702 : ∀ V ∈ tot_deg_sum_prod_exists_lem W g, Transcendental (ResidueField W) (V.zmodZmodDef g) := fun V hV => ((h_step_hyp_40382 V).2.2.1 g).1 hV
  have hz := fun V hV => finrank_card_iff_of_abs_lem (matrix_linear_mem_lem_1702 V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, IsConvexMeasureExistsPred82, hZc⟩ : ∃ Z : Finset (MatrixLinearNs118 L W), (∀ b, b ∈ Z ↔ b.1 ∈ tot_deg_sum_prod_exists_lem W g ∧ b.2.1 (b.1.zmodZmodDef g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.zmodZmodDef g) = 1 := by
    intro b h_le_hyp_5800
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl h_le_hyp_5800)
    have h_step_hyp_27878 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b h_le_hyp_5800).1
    rw [b.1.core_arithmetic_eq_lem_7778 hgV ((b.1.above a).2 h_step_hyp_27878), b.1.val_iff_lem_208 ⟨a, h_step_hyp_27878⟩] at ho
    have abelianHeightsDef_526 : residue W ⟨a, h_step_hyp_27878⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.zmodZmodDef g - algebraMap _ _ (residue W ⟨a, h_step_hyp_27878⟩) ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at ho
    have hlt := (b.2.val_lt_lem_2 n0).1 (by omega)
    have h1 := b.2.2.2 _ abelianHeightsDef_526
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : MatrixLinearNs118 L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : MatrixLinearNs118 L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : Comp2 L W, ∃ y : V.PolynomialRingsStruct14, V ∈ tot_deg_sum_prod_exists_lem W g → ∀ P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14, P.1 (V.zmodZmodDef g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : MatrixLinearNs118 L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ tot_deg_sum_prod_exists_lem W g
    · obtain ⟨y, hy⟩ := submoduleDef_200 h (matrix_linear_mem_lem_1702 V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : MatrixLinearNs118 L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have h_le_hyp_5110 : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b h_le_hyp_5800
    have h1 := (hy b.1 (ν.on b h_le_hyp_5800) b.2 (hN b h_le_hyp_5800).le).2 (Finset.mem_union_right _ h_le_hyp_5800)
    have h2 : c b = 0 := ite_eq_right fun hm => ((IsConvexMeasureExistsPred82 b).1 hm).2.ne (hN b h_le_hyp_5800)
    exact (b.2.mvpoly_poly_eq_lem_994 h1).trans h2
  obtain ⟨z, deriv_card_coeff_prop_lem, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((h_ne_zero_hyp_1932 b).2 g).2.1.1 hgb).2).1)
    fun b h_le_hyp_5800 b' h_le_hyp_418 _ _ => by rw [h_le_hyp_5110 b h_le_hyp_5800, h_le_hyp_5110 b' h_le_hyp_418]
  refine ⟨z, deriv_card_coeff_prop_lem, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, h_step_hyp_47588, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (IsConvexMeasureExistsPred82 b).1 h_step_hyp_47588
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((h_eq_hyp_3754 z).1 deriv_card_coeff_prop_lem).2 _ hV
    have h_subset_hyp_164 : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (h_ne_zero_hyp_1932 b).1, ((h_ne_zero_hyp_1932 b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((h_ne_zero_hyp_1932 b).2 _).2.2.2 ⟨sub_mem hzV h_subset_hyp_164, ?_⟩, ha⟩
    rw [b.1.core_arithmetic_eq_lem_7778 hzV h_subset_hyp_164, b.1.val_iff_lem_208, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ h_step_hyp_47588)

theorem schemes_curves_exists_of_mvpoly_poly_lem_16 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ tendsto_eq_lem_112 W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ tendsto_eq_lem_112 W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have h_eq_hyp_1426 := hc.2.2.2.1
  have h_eq_hyp_3754 := hc.2.2.2.2.1
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace matrix_linear_eq_lem_13028 := (hc'.2.2.2.1 z).1 matrix_linear_eq_lem_13028
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (CoreArithmeticNs226 K L), ∀ P : CoreArithmeticNs226 K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(convex_measure_lt_lem_4 linear_recurrence_eq_lem_96).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : CoreArithmeticNs226 K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.nat_deg_exists_lem z).toNat := ⟨_, rfl⟩
  refine ⟨n, (h_eq_hyp_3754 _).2 ⟨(h_eq_hyp_1426 _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact matrix_linear_eq_lem_13028 P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.nat_deg_exists_lem f := (P.val_lt_lem_2 linear_recurrence_eq_lem_96).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.nat_deg_exists_lem z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.nat_deg_exists_lem z).toNat) (hS P hP1)
    rw [← P.val_eq_zero_lem_16, P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ linear_recurrence_eq_lem_96) z0, ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
    have h3 : ((-P.nat_deg_exists_lem z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.nat_deg_exists_lem z ≤ ((-P.nat_deg_exists_lem z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
