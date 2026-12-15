import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430
import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs84GeneratorArtinGaloisDvd
import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart4
import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart6

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D
open ArtinGaloisNs1868.V ExplicitBounds.ArtinGaloisNs84

private theorem sum_mem_lem_1014 {K Ω : Type} [Field K] [Algebra AlgebraicNumbers K] [CoreArithmeticNs2252 AlgebraicNumbers K] [Field Ω] [Algebra AlgebraicNumbers Ω]
    [CoreArithmeticNs2252 AlgebraicNumbers Ω] (m : ArtinGaloisNs82 AlgebraicNumbers K AlgebraicNumbers Ω) (D : CoreArithmeticNs1746 AlgebraicNumbers Ω) (P : CoreArithmeticNs226 AlgebraicNumbers K) :
    m.push D P = ∑ Q ∈ (m.abs_eq_lem_744 P).toFinset, D Q := by
  classical
  rw [ArtinGaloisNs82.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem nat_deg_sum_le_lem_14 (S : Finset AlgebraicNumbers) (k : AlgebraicNumbers → ℕ) {p : AlgebraicNumbers[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ coeff_ne_zero_of_val_lem =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id coeff_ne_zero_of_val_lem).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem mvpolyPolyDerivDef_4 : CardNatDegStruct := by
  intro Ω _ _ matrix_linear_eq_lem_2250 g s S hg hgen h_step_hyp_59630 h_step_hyp_35612 hS
  have : CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨matrix_linear_eq_lem_2250.t, matrix_linear_eq_lem_2250.transcendental, matrix_linear_eq_lem_2250.finite⟩⟩
  have := matrix_linear_eq_lem_2250.finite
  set t := matrix_linear_eq_lem_2250.t with h_step_hyp_29808
  have hsep : IsDerivCoeffExistsPred2 AlgebraicNumbers t := ⟨matrix_linear_eq_lem_2250.transcendental, inferInstance⟩
  have htne : ∀ b : AlgebraicNumbers, t - algebraMap AlgebraicNumbers Ω b ≠ 0 := fun b h => matrix_linear_eq_lem_2250.transcendental (by
    rw [show matrix_linear_eq_lem_2250.t = algebraMap AlgebraicNumbers Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = genus AlgebraicNumbers Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine Genus.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule AlgebraicNumbers Ω => finrank AlgebraicNumbers M) (Submodule.span_eq (matrixDef_200 D)).symm
  have hn2 : 2 ≤ matrix_linear_eq_lem_2250.degree_2 := by
    have hpos : 0 < matrix_linear_eq_lem_2250.degree_2 := Module.finrank_pos
    by_contra hlt
    have htop : AlgebraicNumbers⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField AlgebraicNumbers⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change matrix_linear_eq_lem_2250.degree_2 = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField AlgebraicNumbers⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := matrix_linear_eq_zero_lem_586 htop
    omega
  set R : CoreArithmeticNs1746 AlgebraicNumbers Ω := submoduleSuppDef AlgebraicNumbers t + (2 : ℤ) • (val_iff_lem_160 AlgebraicNumbers t)⁻ with hR
  have h_step_hyp_24434 : ∀ Q : CoreArithmeticNs226 AlgebraicNumbers Ω, Q.nat_deg_exists_lem t < 0 → R Q = 0 := by
    intro Q hQ
    have h1 : 1 < Q.1 t := not_le.1 fun h => (not_le.2 hQ) ((Q.val_eq_zero_lem_16 t).2 h)
    have h2 : Q.nat_deg_exists_lem t = -1 := by
      rw [CoreArithmeticNs226.nat_deg_exists_lem, h_step_hyp_59630 Q h1, WithZero.log_exp]
    have matrix_linear_exists_lem_1318 : t ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at h2
    obtain ⟨-, h3⟩ := artin_galois_ne_zero_lem_544 Q matrix_linear_exists_lem_1318 (by rw [h2]; norm_num)
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, artin_galois_ne_zero_lem_34 hsep, artinGaloisDef_216, h3,
      show (val_iff_lem_160 AlgebraicNumbers t)⁻ Q = (val_iff_lem_160 AlgebraicNumbers t Q)⁻ from rfl, supp_eq_lem_4, h2]
    simp
  have h_step_hyp_23378 : ∀ (Q : CoreArithmeticNs226 AlgebraicNumbers Ω) (b : AlgebraicNumbers), 0 < Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) →
      R Q = Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) - 1 := by
    intro Q b hQ
    have core_arithmetic_eq_lem_1284 : 0 ≤ Q.nat_deg_exists_lem t := by
      rw [CoreArithmeticNs226.val_eq_zero_lem_16]
      have := ((Q.val_lt_lem_2 (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap AlgebraicNumbers Ω b)]
      exact Q.1.map_add_le this (abs_le_lem_1042 Q b)
    obtain ⟨-, h3⟩ := artin_galois_ne_zero_lem_544 Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : matrixLinearDef_196 AlgebraicNumbers Q.u (t - algebraMap AlgebraicNumbers Ω b) = matrixLinearDef_196 AlgebraicNumbers Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.smul_apply, artin_galois_ne_zero_lem_34 hsep, artinGaloisDef_216, ← hd, h3,
      show (val_iff_lem_160 AlgebraicNumbers t)⁻ Q = (val_iff_lem_160 AlgebraicNumbers t Q)⁻ from rfl, supp_eq_lem_4, negPart_eq_zero.2 core_arithmetic_eq_lem_1284]
    simp
  have h_deg_hyp_20 : R.degree = 2 * (g : ℤ) - 2 + 2 * matrix_linear_eq_lem_2250.degree_2 := by
    rw [hR, map_add, map_zsmul, (deg_eq_lem_46 hsep).1, finrank_deg_eq_lem_2 matrix_linear_eq_lem_2250.transcendental, hgg,
      smul_eq_mul]
    rfl
  have hfin : ∀ Q : CoreArithmeticNs226 AlgebraicNumbers Ω, 0 ≤ Q.nat_deg_exists_lem t → 0 < Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω (Q.ev t)) := fun Q hQ =>
    (Q.val_lt_lem_2 (htne _)).2 (Q.schemes_curves_le_lem_178 ((Q.val_eq_zero_lem_16 t).1 hQ))
  have h_sum_eq_zero_hyp : ∀ (Q : CoreArithmeticNs226 AlgebraicNumbers Ω) (b : AlgebraicNumbers), 2 ≤ Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) →
      b ∈ S ∧ Q.1 (matrix_linear_eq_lem_2250.d s) = exp (Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) - 1) := by
    intro Q b hQ
    have val_fld_1804 : matrix_linear_eq_lem_2250.Over Q b (Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.sum_eq_zero_lem_206 (htne b)]
    have h2 : 2 ≤ (Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b)).toNat := by omega
    refine ⟨hS Q b _ val_fld_1804 h2, ?_⟩
    have core_arithmetic_eq_lem_15176 := h_step_hyp_35612.2.2 Q b _ val_fld_1804 h2
    rwa [Int.toNat_of_nonneg (by omega)] at core_arithmetic_eq_lem_15176
  classical
  let T : AlgebraicNumbers → Finset (CoreArithmeticNs226 AlgebraicNumbers Ω) := fun b => (val_iff_lem_160 AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : CoreArithmeticNs1746 AlgebraicNumbers Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, supp_eq_lem_4]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ matrix_linear_eq_lem_2250.degree_2 := by
    intro b
    have val_prod_le_lem_4 : Transcendental AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b) := fun h =>
      matrix_linear_eq_lem_2250.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := AlgebraicNumbers) (A := Ω) b))
    have hadj : AlgebraicNumbers⟮t - algebraMap AlgebraicNumbers Ω b⟯ = AlgebraicNumbers⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))
          (IntermediateField.algebraMap_mem AlgebraicNumbers⟮t - algebraMap AlgebraicNumbers Ω b⟯ b)))
    have IsPolyCoeffNatDegLePred6 := finrank_deg_eq_lem_6 val_prod_le_lem_4
    rw [hadj, Finsupp.degree_apply] at IsPolyCoeffNatDegLePred6
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (val_iff_lem_160 AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (val_iff_lem_160 AlgebraicNumbers (t - algebraMap AlgebraicNumbers Ω b))⁺ Q := posPart_nonneg (val_iff_lem_160 AlgebraicNumbers _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank AlgebraicNumbers⟮t⟯ Ω := by
      simpa using h1.trans IsPolyCoeffNatDegLePred6.le
    exact_mod_cast h2
  let schemes_curves_prop_lem_1272 : Finset AlgebraicNumbers := S.biUnion fun b => (T b).image fun Q => -Q.ev (matrix_linear_eq_lem_2250.d s)
  have h_step_hyp_23802 : schemes_curves_prop_lem_1272.card ≤ S.card * matrix_linear_eq_lem_2250.degree_2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ matrix_linear_eq_lem_2250.degree_2 fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', h_step_hyp_24136, h_step_hyp_54864⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := schemes_curves_prop_lem_1272) (t := (Finset.range (S.card * matrix_linear_eq_lem_2250.degree_2 + 1)).image (Nat.cast : ℕ → AlgebraicNumbers)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_step_hyp_24136
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + matrix_linear_eq_lem_2250.d s with hx
  have h_step_hyp_58940 : ∀ b ∈ S, ∀ Q : CoreArithmeticNs226 AlgebraicNumbers Ω, 0 < Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply h_step_hyp_54864
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (matrix_linear_eq_lem_2250.d s) = -(l : AlgebraicNumbers) := CoreArithmeticNs226.mvpoly_poly_eq_lem_994 Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have h_step_hyp_41080 : ∀ (Q : CoreArithmeticNs226 AlgebraicNumbers Ω) (b : AlgebraicNumbers), 2 ≤ Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.nat_deg_exists_lem x = -(Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, core_arithmetic_eq_lem_15176⟩ := h_sum_eq_zero_hyp Q b hQ
    have hv1 : 1 < Q.1 (matrix_linear_eq_lem_2250.d s) := by
      rw [core_arithmetic_eq_lem_15176, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using abs_le_lem_1042 Q (l : AlgebraicNumbers)
    have hxv : Q.1 x = Q.1 (matrix_linear_eq_lem_2250.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [CoreArithmeticNs226.nat_deg_exists_lem, hxv, core_arithmetic_eq_lem_15176, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := artin_galois_prop_lem_1954 hsep
  set m := artinGaloisDef_588 (k := AlgebraicNumbers) t with hm
  set y := AdjoinSimple.gen AlgebraicNumbers t with hy
  have hex : ∀ b : AlgebraicNumbers, ∃ P : CoreArithmeticNs226 AlgebraicNumbers AlgebraicNumbers⟮t⟯, P.nat_deg_exists_lem (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := artin_galois_prop_lem_890 hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have h_ne_zero_hyp_1830 : ∀ b, y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).sum_eq_zero_lem_206 (h_ne_zero_hyp_1830 b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b) < 1 := fun b =>
    ((P' b).val_lt_lem_2 (h_ne_zero_hyp_1830 b)).1 (by rw [hP' b]; norm_num)
  have h_step_hyp_26934 : ∀ b (Q : CoreArithmeticNs226 AlgebraicNumbers Ω), Q ∈ (m.abs_eq_lem_744 (P' b)).toFinset ↔
      0 < Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (artin_galois_iff_lem_360 hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have core_arithmetic_exists_lem_758 : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [sum_mem_lem_1014]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (h_step_hyp_26934 b Q).1 hQ
    rw [h_step_hyp_23378 Q b this]
    omega
  have h_step_hyp_42514 : ∀ b ∈ S, (P' b).nat_deg_exists_lem (m.val_iff_lem_8 x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [sum_mem_lem_380, sum_mem_lem_1014, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (h_step_hyp_26934 b Q).1 hQ
    rw [h_step_hyp_23378 Q b hQ']
    rcases lt_or_ge 1 (Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω b)) with h | h
    · exact ((h_step_hyp_41080 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => h_step_hyp_58940 b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.nat_deg_exists_lem x := fun hpos => h_step_hyp_58940 b hb Q hQ' ((Q.val_lt_lem_2 hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [h_deg_hyp_20]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have matrix_linear_exists_lem_1318 : 0 ≤ Q.nat_deg_exists_lem t := by
      by_contra h
      rw [h_step_hyp_24434 Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := h_step_hyp_23378 Q (Q.ev t) (hfin Q matrix_linear_exists_lem_1318)
    exact (h_step_hyp_41080 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.val_iff_lem_8 x * aeval y B = aeval y A := by
    apply (algebraMap AlgebraicNumbers⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have val_fld_4070 : m.val_iff_lem_8 x ≠ 0 := artin_galois_ne_zero_lem_284 m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (artin_galois_mem_lem_46 hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine artin_galois_dvd_lem_10 (hyv b) hB ?_
    have h_step_hyp_37882 : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap AlgebraicNumbers AlgebraicNumbers⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (abs_le_lem_1042 _ b)
    have hA : 0 ≤ (P' b).nat_deg_exists_lem (aeval y A) := ((P' b).val_eq_zero_lem_16 _).2 (artin_galois_exists_lem_860 _ h_step_hyp_37882 A)
    have h_ne_zero_hyp_1368 : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero val_fld_4070 hB0
    have hmul := (P' b).artin_galois_ne_zero_lem_4 val_fld_4070 hB0
    rw [hAB'] at hmul
    have := h_step_hyp_42514 b hb
    rw [(P' b).sum_eq_zero_lem_206 hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (core_arithmetic_exists_lem_758 b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := CoreArithmeticNs226.mvpoly_poly_eq_lem_994 _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := CoreArithmeticNs226.mvpoly_poly_eq_lem_994 _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, sum_mem_lem_1014] at hP
    obtain ⟨Q, hQ, val_fld_3994⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have matrix_linear_exists_lem_1318 : 0 ≤ Q.nat_deg_exists_lem t := by
      by_contra h
      exact val_fld_3994 (h_step_hyp_24434 Q (not_le.1 h))
    have h1 := hfin Q matrix_linear_exists_lem_1318
    have h2 := h_step_hyp_23378 Q _ h1
    have h3 : 2 ≤ Q.nat_deg_exists_lem (t - algebraMap AlgebraicNumbers Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (h_step_hyp_41080 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((artin_galois_iff_lem_360 hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := nat_deg_sum_le_lem_14 S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (core_arithmetic_exists_lem_758 b), ← hsum, ArtinGaloisNs82.deg_lt_lem_16,
    h_deg_hyp_20] at hcast
  omega

end ExplicitBounds.ArtinGaloisNs1930
