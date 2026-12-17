import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly123
import Proofs.IntermediateField.IntermediateFieldFinrank
import Proofs.IntermediateField.IntermediateFieldValuationDerivation29
import Proofs.IntermediateField.IntermediateFieldAlgHomFinsuppEq
import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq3

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial IntermediateField Module WithZero D
open AuxNs5932 (aux_sym_4014 aux_sym_9762 AuxNs3968 AuxStruct209)
open aux_sym_6463.V AuxNs4718

private theorem aux_eq_lem_8260 {K Ω : Type} [Field K] [Algebra aux_sym_4014 K] [aux_sym_6047 aux_sym_4014 K] [Field Ω] [Algebra aux_sym_4014 Ω]
    [aux_sym_6047 aux_sym_4014 Ω] (m : aux_sym_328 aux_sym_4014 K aux_sym_4014 Ω) (D : aux_sym_4569 aux_sym_4014 Ω) (P : aux_sym_360 aux_sym_4014 K) :
    m.push D P = ∑ Q ∈ (m.aux_lem_16053 P).toFinset, D Q := by
  classical
  rw [aux_sym_328.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem poly_sum_le_of_finset_lem_5 (S : Finset aux_sym_4014) (k : aux_sym_4014 → ℕ) {p : aux_sym_4014[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ aux_sym_8036 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id aux_sym_8036).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem AuxNs5172 : auxDef_85 := by
  intro Ω _ _ aux_sym_1945 g n s S hgen h_step_52772 hg h_step_31414 hS
  classical
  have : aux_sym_6047 aux_sym_4014 Ω := ⟨⟨aux_sym_1945.t, aux_sym_1945.transcendental, aux_sym_1945.finite⟩⟩
  have := aux_sym_1945.finite
  set t := aux_sym_1945.t with h_step_26333
  have hsep : auxDef_12956 aux_sym_4014 t := ⟨aux_sym_1945.transcendental, inferInstance⟩
  have htne : ∀ b : aux_sym_4014, t - algebraMap aux_sym_4014 Ω b ≠ 0 := fun b h => aux_sym_1945.transcendental (by
    rw [show aux_sym_1945.t = algebraMap aux_sym_4014 Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = aux_sym_2928 aux_sym_4014 Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine aux_sym_6463.V.AuxNs3968.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule aux_sym_4014 Ω => finrank aux_sym_4014 M) (Submodule.span_eq (aux_sym_6463.V.aux_sym_2217 D)).symm
  have hmem : ∀ Q : aux_sym_360 aux_sym_4014 Ω, Q ∈ (aux_sym_3308 aux_sym_4014 t)⁻.support ↔ Q.aux_sym_61 t < 0 := fun Q => by
    rw [Finsupp.mem_support_iff, show (aux_sym_3308 aux_sym_4014 t)⁻ Q = (aux_sym_3308 aux_sym_4014 t Q)⁻ from rfl, aux_eq_lem_1001, Ne, negPart_eq_zero, not_le]
  have hcard : (aux_sym_3308 aux_sym_4014 t)⁻.support.card = n := by
    have h : {v : aux_sym_360 aux_sym_4014 Ω | 1 < v.1 t} = ((aux_sym_3308 aux_sym_4014 t)⁻.support : Set (aux_sym_360 aux_sym_4014 Ω)) := Set.ext fun Q => by
      rw [Finset.mem_coe, hmem, ← not_le, Q.aux_lem_29087, not_le]; rfl
    have h' : {v : aux_sym_360 aux_sym_4014 Ω | 1 < v.1 t}.encard = n := h_step_52772
    rw [h, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hnN : (n : ℤ) ≤ aux_sym_1945.aux_sym_327 := by
    have aux_sym_8921 := finrank_eq_lem_58 aux_sym_1945.transcendental
    rw [Finsupp.degree_apply] at aux_sym_8921
    have h1 : (aux_sym_3308 aux_sym_4014 t)⁻.support.card • (1 : ℤ) ≤ ∑ Q ∈ (aux_sym_3308 aux_sym_4014 t)⁻.support, (aux_sym_3308 aux_sym_4014 t)⁻ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (aux_sym_3308 aux_sym_4014 t)⁻ Q := negPart_nonneg (aux_sym_3308 aux_sym_4014 _ Q)
        omega
    rw [hcard, nsmul_eq_mul, mul_one] at h1
    exact h1.trans aux_sym_8921.le
  set I : aux_sym_4569 aux_sym_4014 Ω := ∑ Q ∈ (aux_sym_3308 aux_sym_4014 t)⁻.support, Finsupp.single Q 1 with hI
  have h_step_39728 : ∀ Q : aux_sym_360 aux_sym_4014 Ω, I Q = if Q.aux_sym_61 t < 0 then 1 else 0 := fun Q => by
    rw [hI, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hmem]
  have hId : I.degree = n := by
    rw [hI, map_sum]
    simp [hcard]
  have hn2 : 2 ≤ aux_sym_1945.aux_sym_327 := by
    have hpos : 0 < aux_sym_1945.aux_sym_327 := Module.finrank_pos
    by_contra hlt
    have htop : aux_sym_4014⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField aux_sym_4014⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change aux_sym_1945.aux_sym_327 = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField aux_sym_4014⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := aux_eq_zero_lem_772 htop
    omega
  set R : aux_sym_4569 aux_sym_4014 Ω := aux_sym_10661 aux_sym_4014 t + (aux_sym_3308 aux_sym_4014 t)⁻ + I with hR
  have h_step_21647 : ∀ Q : aux_sym_360 aux_sym_4014 Ω, Q.aux_sym_61 t < 0 → R Q = 0 := by
    intro Q hQ
    have aux_sym_9449 : t ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at hQ
    obtain ⟨-, h3⟩ := aux_ne_zero_lem_743 Q aux_sym_9449 (Int.cast_ne_zero.2 hQ.ne)
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, aux_eq_lem_946 hsep, auxDef_1521, h3,
      show (aux_sym_3308 aux_sym_4014 t)⁻ Q = (aux_sym_3308 aux_sym_4014 t Q)⁻ from rfl, aux_eq_lem_1001, negPart_eq_neg.2 hQ.le, h_step_39728, if_pos hQ]
    ring
  have h_step_20697 : ∀ (Q : aux_sym_360 aux_sym_4014 Ω) (b : aux_sym_4014), 0 < Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) →
      R Q = Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) - 1 := by
    intro Q b hQ
    have aux_sym_799 : 0 ≤ Q.aux_sym_61 t := by
      rw [aux_sym_360.aux_lem_29087]
      have := ((Q.aux_lem_281 (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap aux_sym_4014 Ω b)]
      exact Q.1.map_add_le this (alg_hom_le_lem_19 Q b)
    obtain ⟨-, h3⟩ := aux_ne_zero_lem_743 Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : aux_sym_1376 aux_sym_4014 Q.u (t - algebraMap aux_sym_4014 Ω b) = aux_sym_1376 aux_sym_4014 Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, aux_eq_lem_946 hsep, auxDef_1521, ← hd, h3,
      show (aux_sym_3308 aux_sym_4014 t)⁻ Q = (aux_sym_3308 aux_sym_4014 t Q)⁻ from rfl, aux_eq_lem_1001, negPart_eq_zero.2 aux_sym_799, h_step_39728, if_neg (not_lt.2 aux_sym_799)]
    ring
  have h_step_51560 : R.degree = 2 * (g : ℤ) - 2 + aux_sym_1945.aux_sym_327 + n := by
    rw [hR, map_add, map_add, (aux_eq_lem_6994 hsep).1, finrank_eq_lem_58 aux_sym_1945.transcendental, hgg, hId]
    rfl
  have hfin : ∀ Q : aux_sym_360 aux_sym_4014 Ω, 0 ≤ Q.aux_sym_61 t → 0 < Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω (Q.ev t)) := fun Q hQ =>
    (Q.aux_lem_281 (htne _)).2 (Q.aux_lem_12156 ((Q.aux_lem_29087 t).1 hQ))
  have h_step_5122 : ∀ (Q : aux_sym_360 aux_sym_4014 Ω) (b : aux_sym_4014), 2 ≤ Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) →
      b ∈ S ∧ Q.1 (aux_sym_1945.d s) = exp (Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) - 1) := by
    intro Q b hQ
    have aux_sym_3171 : aux_sym_1945.Over Q b (Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.aux_eq_lem_12141 (htne b)]
    have h2 : 2 ≤ (Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b)).toNat := by omega
    refine ⟨hS Q b _ aux_sym_3171 h2, ?_⟩
    have aux_sym_6589 := h_step_31414.2.2 Q b _ aux_sym_3171 h2
    rwa [Int.toNat_of_nonneg (by omega)] at aux_sym_6589
  let T : aux_sym_4014 → Finset (aux_sym_360 aux_sym_4014 Ω) := fun b => (aux_sym_3308 aux_sym_4014 (t - algebraMap aux_sym_4014 Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : aux_sym_4569 aux_sym_4014 Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, aux_eq_lem_1001]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ aux_sym_1945.aux_sym_327 := by
    intro b
    have aux_sym_8993 : Transcendental aux_sym_4014 (t - algebraMap aux_sym_4014 Ω b) := fun h =>
      aux_sym_1945.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := aux_sym_4014) (A := Ω) b))
    have hadj : aux_sym_4014⟮t - algebraMap aux_sym_4014 Ω b⟯ = aux_sym_4014⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self aux_sym_4014 (t - algebraMap aux_sym_4014 Ω b))
          (IntermediateField.algebraMap_mem aux_sym_4014⟮t - algebraMap aux_sym_4014 Ω b⟯ b)))
    have aux_sym_8921 := finrank_eq_lem_89 aux_sym_8993
    rw [hadj, Finsupp.degree_apply] at aux_sym_8921
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (aux_sym_3308 aux_sym_4014 (t - algebraMap aux_sym_4014 Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (aux_sym_3308 aux_sym_4014 (t - algebraMap aux_sym_4014 Ω b))⁺ Q := posPart_nonneg (aux_sym_3308 aux_sym_4014 _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank aux_sym_4014⟮t⟯ Ω := by
      simpa using h1.trans aux_sym_8921.le
    exact_mod_cast h2
  let aux_sym_8494 : Finset aux_sym_4014 := S.biUnion fun b => (T b).image fun Q => -Q.ev (aux_sym_1945.d s)
  have h_step_21078 : aux_sym_8494.card ≤ S.card * aux_sym_1945.aux_sym_327 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ aux_sym_1945.aux_sym_327 fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', h_step_21383, h_step_48575⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := aux_sym_8494) (t := (Finset.range (S.card * aux_sym_1945.aux_sym_327 + 1)).image (Nat.cast : ℕ → aux_sym_4014)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_step_21383
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + aux_sym_1945.d s with hx
  have h_step_52168 : ∀ b ∈ S, ∀ Q : aux_sym_360 aux_sym_4014 Ω, 0 < Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply h_step_48575
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (aux_sym_1945.d s) = -(l : aux_sym_4014) := aux_sym_360.aux_sym_4299 Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have h_step_36268 : ∀ (Q : aux_sym_360 aux_sym_4014 Ω) (b : aux_sym_4014), 2 ≤ Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.aux_sym_61 x = -(Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, aux_sym_6589⟩ := h_step_5122 Q b hQ
    have hv1 : 1 < Q.1 (aux_sym_1945.d s) := by
      rw [aux_sym_6589, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using alg_hom_le_lem_19 Q (l : aux_sym_4014)
    have hxv : Q.1 x = Q.1 (aux_sym_1945.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [aux_sym_360.aux_sym_61, hxv, aux_sym_6589, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := aux_lem_20822 hsep
  set m := intermediateFieldDef_25 (k := aux_sym_4014) t with hm
  set y := AdjoinSimple.gen aux_sym_4014 t with hy
  have hex : ∀ b : aux_sym_4014, ∃ P : aux_sym_360 aux_sym_4014 aux_sym_4014⟮t⟯, P.aux_sym_61 (y - algebraMap aux_sym_4014 aux_sym_4014⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := aux_lem_8958 hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have h_step_48803 : ∀ b, y - algebraMap aux_sym_4014 aux_sym_4014⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [aux_sym_360.aux_sym_61] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap aux_sym_4014 aux_sym_4014⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).aux_eq_lem_12141 (h_step_48803 b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap aux_sym_4014 aux_sym_4014⟮t⟯ b) < 1 := fun b =>
    ((P' b).aux_lem_281 (h_step_48803 b)).1 (by rw [hP' b]; norm_num)
  have h_step_23817 : ∀ b (Q : aux_sym_360 aux_sym_4014 Ω), Q ∈ (m.aux_lem_16053 (P' b)).toFinset ↔
      0 < Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (aux_lem_14199 hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have aux_sym_6142 : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [aux_eq_lem_8260]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (h_step_23817 b Q).1 hQ
    rw [h_step_20697 Q b this]
    omega
  have h_step_37533 : ∀ b ∈ S, (P' b).aux_sym_61 (m.aux_sym_225 x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [sum_eq_lem_151, aux_eq_lem_8260, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (h_step_23817 b Q).1 hQ
    rw [h_step_20697 Q b hQ']
    rcases lt_or_ge 1 (Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω b)) with h | h
    · exact ((h_step_36268 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => h_step_52168 b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.aux_sym_61 x := fun hpos => h_step_52168 b hb Q hQ' ((Q.aux_lem_281 hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [h_step_51560]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have aux_sym_9449 : 0 ≤ Q.aux_sym_61 t := by
      by_contra h
      rw [h_step_21647 Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := h_step_20697 Q (Q.ev t) (hfin Q aux_sym_9449)
    exact (h_step_36268 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.aux_sym_225 x * aeval y B = aeval y A := by
    apply (algebraMap aux_sym_4014⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have aux_sym_6804 : m.aux_sym_225 x ≠ 0 := aux_ne_zero_lem_395 m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (intermediate_field_lem_6 hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine of_poly_alg_hom_lem_16 (hyv b) hB ?_
    have h_step_33460 : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap aux_sym_4014 aux_sym_4014⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (alg_hom_le_lem_19 _ b)
    have hA : 0 ≤ (P' b).aux_sym_61 (aeval y A) := ((P' b).aux_lem_29087 _).2 (aeval_le_of_poly_lem_7 _ h_step_33460 A)
    have h_step_37854 : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero aux_sym_6804 hB0
    have hmul := (P' b).aux_lem_136 aux_sym_6804 hB0
    rw [hAB'] at hmul
    have := h_step_37533 b hb
    rw [(P' b).aux_eq_lem_12141 hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (aux_sym_6142 b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := aux_sym_360.aux_sym_4299 _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := aux_sym_360.aux_sym_4299 _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, aux_eq_lem_8260] at hP
    obtain ⟨Q, hQ, aux_sym_6679⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have aux_sym_9449 : 0 ≤ Q.aux_sym_61 t := by
      by_contra h
      exact aux_sym_6679 (h_step_21647 Q (not_le.1 h))
    have h1 := hfin Q aux_sym_9449
    have h2 := h_step_20697 Q _ h1
    have h3 : 2 ≤ Q.aux_sym_61 (t - algebraMap aux_sym_4014 Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (h_step_36268 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((aux_lem_14199 hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := poly_sum_le_of_finset_lem_5 S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (aux_sym_6142 b), ← hsum, aux_sym_328.aux_eq_lem_5889,
    h_step_51560] at hcast
  omega

end aux_sym_5167.AuxNs4750
