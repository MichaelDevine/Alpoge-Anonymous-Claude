module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq3
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K]

structure AuxNs538 (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  aux_sym_5899 : 2 ≤ aux_sym_2928 k K
  aux_sym_4098 : auxDef_12956 k ξ
  ne_zero : s ≠ 0
  aux_sym_8112 : (aux_sym_3308 k ξ)⁻ = aux_sym_3308 k s + ((4 : ℕ) : ℤ) • aux_sym_10661 k ξ
  aux_sym_6812 : ∀ P : aux_sym_360 k K, -1 ≤ P.aux_sym_61 ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : aux_sym_360 k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.aux_sym_61 (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem sum_prod_ne_zero_of_finset_lem (P : aux_sym_360 k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.aux_sym_61 (∏ i ∈ u, f i) = ∑ i ∈ u, P.aux_sym_61 (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [aux_sym_360.aux_sym_61]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.aux_lem_136 hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem aux_eq_lem_1765 (f : K) (P : aux_sym_360 k K) : (aux_sym_3308 k f)⁻ P = max (-P.aux_sym_61 f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, aux_eq_lem_1001]

private theorem aux_eq_lem_2403 (f : K) (P : aux_sym_360 k K) : (aux_sym_3308 k f)⁺ P = max (P.aux_sym_61 f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, aux_eq_lem_1001]

omit [aux_sym_6047 k K] in
private theorem alg_hom_lem_146 {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [alg_hom_iff_lem_7] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem poly_alg_hom_eq_lem_61 {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : aux_sym_360 k K) (hP : P.aux_sym_61 x = -1) (b : k) :
    P.aux_sym_61 (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : aux_sym_4569 k K => D P) (poly_aeval_eq_lem_24 (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [aux_eq_lem_1765, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem AuxNs538.aux_ne_zero_lem_14 (h : AuxNs538 ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.aux_sym_4098.1 ⟨_, hd, e⟩

theorem AuxNs538.alg_hom_aeval_ne_zero_of_prod_lem (h : AuxNs538 ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ submoduleDef_147 k ξ w ∧ ∀ (P : aux_sym_360 k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.aux_sym_61 η + w * aux_sym_10661 k ξ P = 1 := by
  have hξ := h.aux_sym_4098
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with h_step_26333
  have aux_sym_6778 : Transcendental k t := (poly_finrank_eq_lem_3 hξ.1 hπ).1
  have hdt : aux_sym_1376 k ξ t = aeval ξ (derivative π) := by
    rw [h_step_26333, Derivation.map_aeval, aux_eq_lem_14274 hξ, smul_eq_mul, mul_one]
  have aux_sym_1270 : auxDef_12956 k t := (aux_iff_lem_1412 hξ).2 (hdt ▸ h.aux_ne_zero_lem_14)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    alg_hom_iff_lem_7.1 aux_sym_6778 ⟨c, (sub_eq_zero.1 e).symm⟩
  have aux_sym_8200 : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have h_step_25833 : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero aux_sym_8200 (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : aux_sym_360 k K, P.aux_sym_61 η + w * aux_sym_10661 k ξ P =
      ∑ i, P.aux_sym_61 (t - algebraMap k K (a i)) + m * max (-P.aux_sym_61 ξ) 0 - auxDef_1521 k t P := by
    intro P
    have e1 := congrArg P.aux_sym_61 hη
    rw [P.aux_lem_136 h_step_25833 h.aux_ne_zero_lem_14, P.aux_lem_136 aux_sym_8200 (pow_ne_zero _ h.ne_zero),
      sum_prod_ne_zero_of_finset_lem P _ _ fun i _ => hsub _, ← zpow_natCast, P.aux_eq_lem_11419] at e1
    have e2 := congrArg (fun D : aux_sym_4569 k K => D P) (aux_eq_lem_2051 hξ aux_sym_1270)
    simp only [Finsupp.add_apply, aux_eq_lem_1001, aux_eq_lem_946 aux_sym_1270, hdt] at e2
    have aux_sym_7858 := congrArg (fun D : aux_sym_4569 k K => D P) h.aux_sym_8112
    simp only [aux_eq_lem_1765, Finsupp.add_apply, Finsupp.smul_apply, aux_eq_lem_1001, smul_eq_mul] at aux_sym_7858
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * aux_sym_7858 + aux_sym_10661 k ξ P * hw'
  have main : ∀ P : aux_sym_360 k K, 0 ≤ P.aux_sym_61 η + w * aux_sym_10661 k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.aux_sym_61 η + w * aux_sym_10661 k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.aux_sym_61 ξ) 0 = 0 := by
        have := (P.aux_lem_29087 ξ).2 hx1
        omega
      have aux_sym_799 : P.1 t ≤ 1 := aeval_le_of_poly_lem_7 P hx1 π
      set c := P.ev t with h_step_12036
      have hc := P.aux_lem_12156 aux_sym_799
      have he := (P.aux_lem_281 (hsub c)).2 hc
      have hD : auxDef_1521 k t P = P.aux_sym_61 (t - algebraMap k K c) - 1 := by
        have := (aux_ne_zero_lem_743 P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.aux_sym_61 (t - algebraMap k K (a i)) := fun i =>
        (P.aux_lem_29087 _).2 ((P.1.map_sub _ _).trans (max_le aux_sym_799 (alg_hom_le_lem_19 P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.aux_sym_61 (t - algebraMap k K (a i)) = P.aux_sym_61 (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have aux_sym_8036 : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have aux_sym_6589 : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ aux_sym_8036]; exact hc), P.2.2 _ aux_sym_8036]
          simp [aux_sym_360.aux_sym_61, aux_sym_6589]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.aux_sym_4299 hi), hN, hD]
        omega
    · have hneg : P.aux_sym_61 ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.aux_lem_29087 ξ).1 (not_lt.1 hc))
      have hx := h.aux_sym_6812 P
      have hxe : P.aux_sym_61 ξ = -1 := by omega
      have hp : ∀ b : k, P.aux_sym_61 (t - algebraMap k K b) = -d := fun b => by
        rw [poly_alg_hom_eq_lem_61 hπ P hxe b, h.natDegree_eq]
      have hD : auxDef_1521 k t P = -d - 1 := by
        have aux_sym_9449 : t ≠ 0 := by simpa using hsub 0
        have h_step_44133 : P.aux_sym_61 t = -d := by simpa using hp 0
        have := (aux_ne_zero_lem_743 P aux_sym_9449 (by rw [h_step_44133]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [auxDef_1521, this, h_step_44133]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.aux_lem_281 (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨h_step_25833, ?_, fun P i hi => (main P).2 i hi⟩
  rw [submoduleDef_147, aux_iff_lem_1910 h_step_25833]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem AuxNs538.aux_sym_124 (h : AuxNs538 ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (aux_sym_3308 k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * aux_sym_2928 k K - 8) * d : ℕ) ∧
      (∀ P : aux_sym_360 k K, P.aux_sym_61 (aeval ξ π - algebraMap k K b) ≤ ((8 * aux_sym_2928 k K - 8) * d : ℕ)) ∧
      Finite {P : aux_sym_360 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : aux_sym_360 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * aux_sym_2928 k K - 8) * d := by
  have hξ := h.aux_sym_4098
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨aux_sym_6778, hfin⟩ := poly_finrank_eq_lem_3 hξ.1 hπ
  have hs := alg_hom_lem_146 aux_sym_6778 b
  have aux_sym_706 : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have aux_sym_8921 : (finrank k⟮ξ⟯ K : ℤ) = 8 * aux_sym_2928 k K - 8 := by
    rw [← finrank_eq_lem_58 hξ.1, h.aux_sym_8112, map_add, aux_lem_19154, zero_add, map_zsmul, (aux_eq_lem_6994 hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.aux_sym_5899
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * aux_sym_2928 k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * aux_sym_2928 k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have h_step_48461 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * aux_sym_2928 k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with h_step_3303
  have hsupp : {P : aux_sym_360 k K | P.1 f < 1} ⊆ ((aux_sym_3308 k f)⁺.support : Set (aux_sym_360 k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, aux_eq_lem_2403]
    have := (P.aux_lem_281 aux_sym_706).2 hP
    omega
  have hcard : ((aux_sym_3308 k f)⁺.support.card : ℤ) ≤ (aux_sym_3308 k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [aux_eq_lem_2403] at this ⊢
    push_cast
    omega
  refine ⟨aux_sym_706, by rw [finrank_eq_lem_89 hs, h_step_48461], fun P => hrank ▸ finrank_alg_hom_le_lem_2 aux_sym_6778 P b,
    ((aux_sym_3308 k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : aux_sym_360 k K // P.1 f < 1} ≤ (aux_sym_3308 k f)⁺.support.card := by
    have := Nat.card_mono (aux_sym_3308 k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((aux_sym_3308 k f)⁺.support : Set (aux_sym_360 k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (aux_sym_3308 k f)⁺.degree = (((8 * aux_sym_2928 k K - 8) * d : ℕ) : ℤ) := by rw [finrank_eq_lem_89 hs, h_step_48461]
  have : ((aux_sym_3308 k f)⁺.support.card : ℤ) ≤ (((8 * aux_sym_2928 k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end aux_sym_5167.aux_sym_3096
