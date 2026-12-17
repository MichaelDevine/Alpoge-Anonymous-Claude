import Proofs.IntermediateField.IntermediateFieldPolyAlgHomEq3

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped Classical

namespace AuxNs4404

theorem trace_linear_map_eq_lem_12 {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end AuxNs4404

open AuxNs4404 in
theorem aux_lem_29257 : auxDef_4859 := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := AuxNs699.fld_78 (k := k) (F := K)
  have : CharZero k := AuxNs699.fld_2218 (k := k) (F := K)
  have h_step_25535 : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨aux_sym_10160, -⟩ := hC.fld_1821 k K k⟮X.x⟯ h_step_25535
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with h_step_45057
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have aux_sym_5060 : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have aux_sym_8786 : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← aux_sym_5060, h, map_zero]
  have : AuxNs699 k (RatFunc k) := (hC.fld_2544 k).1
  obtain ⟨-, hex, -⟩ := hC.aux_sym_675 k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : AuxNs1877 k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : aux_sym_9762 k L := P₀.aux_sym_166 ψ with h_step_45036
  have hPc : P.aux_sym_61 (g - algebraMap k L c) = 1 := by
    have h := (hC.fld_2163 k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have h_step_56094 : ∀ P' : aux_sym_9762 k L, P'.aux_sym_61 (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.fld_2163 k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, h_step_45057, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.aux_sym_166 ψ.symm).aux_sym_166 ψ := (aux_sym_9762.aux_eq_lem_7345 ψ P').symm
      _ = P := by rw [huniq _ h]
  have h_step_7145 : ∀ Q : aux_sym_9762 k K, Q.aux_decl_218 1 (X.x - algebraMap k K c) → Q.aux_sym_277 L = P ∧ Q.aux_sym_5212 L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.aux_sym_61 (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.fld_1711 k L K Q _ aux_sym_8786
    rw [aux_sym_5060, h1] at h2
    have hr : ((Q.aux_sym_5212 L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.aux_sym_277 L).aux_sym_61 (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨h_step_56094 _ ho, by exact_mod_cast hr⟩
  have aux_sym_10764 : ∀ Q : aux_sym_9762 k K, Q.aux_sym_277 L = P → Q.aux_decl_218 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.fld_1711 k L K Q _ aux_sym_8786
    rw [aux_sym_5060, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.aux_sym_5212 L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.aux_decl_218 0 (X.x - algebraMap k K c)⁻¹ := Q.aux_lem_32867 hC (hxc c) h2
      have h_step_51390 : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.aux_sym_1768 k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, aux_sym_5060]
        exact h_step_51390
      have aux_sym_1561 := (hC.aux_sym_1768 k L P _).1 hPR
      rw [P.aux_iff_lem_967 (inv_ne_zero aux_sym_8786), P.aux_eq_lem_15486 hC.aux_sym_7194 aux_sym_8786, hPc] at aux_sym_1561
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : aux_sym_9762 k K, Q.aux_sym_277 L = P → Q.aux_decl_218 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (aux_sym_10764 Q hQ)).1
  obtain ⟨S, hS, h_step_36023, aux_sym_8159⟩ := hC.fld_1410 k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.fld_2777 k L K P
  have aux_sym_10652 : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have h_step_5122 : ∀ Q ∈ S, Q.aux_sym_5212 L = 1 := fun Q hQ => (h_step_7145 Q (aux_sym_10764 Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, aux_sym_10652, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (h_step_5122 Q hQ).symm
  have aux_sym_8921 : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have aux_sym_8200 : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.aux_sym_5212 L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [h_step_5122 Q hQ, pow_one]
  rw [aux_sym_8200, aux_sym_8921] at aux_sym_8159
  have aux_sym_8282 := congrArg (fun p => p.coeff (finrank L K - 1)) aux_sym_8159
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at aux_sym_8282
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at aux_sym_8282
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have aux_sym_6778 := trace_linear_map_eq_lem_12 (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), aux_sym_8921] at aux_sym_6778
  have hIs : aeval g (aux_sym_79 X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (aux_sym_79 X φ).eval c = P.val (aeval g (aux_sym_79 X φ)) := (aux_sym_10227 hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, aux_sym_6778]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.aux_eq_lem_77 hC (h_step_36023 _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [aux_sym_8282, hnc, neg_neg]
    _ = ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (h_step_7145 Q h).1, fun h => aux_sym_10764 Q ((hS Q).2 h)⟩).symm

end aux_sym_5167.AuxNs6225.Val
