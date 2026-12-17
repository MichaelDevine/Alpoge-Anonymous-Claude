import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.MvPolynomial.MvpolyFinsetCardEq5
import Proofs.MvPolynomial.MvpolyExpLogEq
import Proofs.NumberField.NumberFieldDerivationMvpolyEq3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18)
open Fintype (card)

namespace AuxNs714

theorem mvpoly_eq_zero_lem_74 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem eq_of_mvpoly_lem_23 {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem aux_sym_6714 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem of_mvpoly_poly_lem_7 {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : AuxNs4315 g P)
    (hg : g ≤ g') : AuxNs4315 g' P :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

theorem aux_ne_zero_lem_14 {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_16576 : W.Monic) (h_step_30850 : mvpolyPolyEvalDef_14 c T ϑ W = 0)
    (aux_sym_2099 : aux_sym_5167.V.AuxNs6735.mvpolyPolyCoeffDef c T ϑ W) : mvpolyPolyEvalDef_14 c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have aux_sym_6200 : W = 1 := h_step_16576.natDegree_eq_zero.1 (by omega)
    subst aux_sym_6200
    simp [mvpolyPolyEvalDef_14] at h_step_30850
  have := aux_sym_2099 _ (Polynomial.degree_derivative_lt h_step_16576.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_step_16576.coeff_natDegree, one_mul] at this
  simp only [aux_sym_636, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem card_le_of_mvpoly_lem_15 {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (h_step_11217 : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (AuxNs5085.auxDef_256 φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (AuxNs5085.aux_le_lem_8643 _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem coeff_le_lem_3 {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : mvpolyCoeffSumDef_18 P ≤ X ^ D) (m : τ →₀ ℕ) :
    aux_sym_4157.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := MvpolyExpNs.aux_le_lem_4174 _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem aux_le_lem_7777 (h_step_19720 : auxDef_8382) (a L D g : ℕ) (hD : D = size (L + aux_sym_4185 a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (aux_sym_6031 a)^[729] g * (g * D + 2) ≤ size (L + 2 * aux_sym_4185 a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + 1) := AuxNs5085.aux_lem_29836 hD0 Nat.one_le_two_pow
  have h_step_47264 : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + 1 + (a + 1)) :=
    AuxNs5085.aux_le_lem_607 hD1 Nat.lt_two_pow_self.le
  have h_step_30231 : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (AuxNs5085.aux_lem_28060 (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1) := by
    rw [hg]; exact AuxNs5085.aux_lem_718 (h_step_47264.trans (AuxNs5085.aux_lem_28060 (by omega))) h_step_30231
  have h_step_5815 : D ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1) := hD0.trans (AuxNs5085.aux_lem_28060 (by omega))
  have h_step_234 : g * D ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1 + 1) := AuxNs5085.aux_lem_718 hg1 h_step_5815
  have h2 : 2 ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1 + 1) :=
    (AuxNs5085.aux_le_lem_8039 2).trans (AuxNs5085.aux_lem_28060 (by omega))
  have h_step_55525 : g * D + 2 ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1 + 1 + 1) := AuxNs5085.aux_lem_29836 h_step_234 h2
  have ha : a ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1) :=
    (AuxNs5085.aux_le_lem_8039 a).trans (AuxNs5085.aux_lem_28060 (by omega))
  have h_step_30175 : a + g ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1 + 1) := AuxNs5085.aux_lem_29836 ha hg1
  have h_step_25649 : a + g + 2 ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1 + 1 + 1) := AuxNs5085.aux_lem_29836 h_step_30175 h2
  have aux_sym_4200 : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have aux_sym_6565 : (aux_sym_6031 a)^[729] g ≤ 2 ^ 2 ^ (L + aux_sym_4185 a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((h_step_19720 a).2.1 729 g).trans (AuxNs5085.aux_le_lem_607 h_step_25649 aux_sym_4200)
  have hfin := AuxNs5085.aux_lem_718 aux_sym_6565 (h_step_55525.trans (AuxNs5085.aux_lem_28060 (by omega)))
  refine hfin.trans (AuxNs5085.aux_lem_28060 ?_)
  have hc : aux_sym_4185 a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ aux_sym_4185 a 2 := by rw [hc]; nlinarith
  omega

end AuxNs714

open AuxNs714 in
theorem aux_lem_15155 : AuxNs714 := by
  classical
  intro h_step_19720 hgen hreg h_step_32633 aux_sym_5649 F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have h_step_4123 : a ≤ L := hR.2.1
  obtain ⟨-, h_step_32330, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have h_step_17897 : ∀ b, 𝒢.aux_sym_8954 X L (y b) := fun b => (h_step_32330 hX).2 _
  have aux_sym_2511 : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 h_step_28935 using fun l : σ ⊕ Fin r =>
    (h_step_32633 F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind h_step_17897 (hU.2 l).1 (aux_sym_2511 (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have h_step_2303 : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have h_step_23809 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have h_step_7558 : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, h_step_2303 l]; exact hP0 l
  have h_step_26886 : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (h_step_23809 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, h_step_2303 l] at h0
    apply h_step_28935 l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (aux_sym_10227 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, aux_sym_290] at this
    exact this.symm
  have h_step_47190 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine mvpoly_eq_zero_lem_74 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have h_step_31211 : mvpolyFinsetAevalDef_14 T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact h_step_7558 i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (h_step_26886 l hl)
        · intro l' _ hl'
          by_cases h_step_20080 : l' ∈ T
          · rw [hw l' h_step_20080, zero_mul]
          · rw [pderiv_map, hcast, h_step_47190 l hl l' hl' h_step_20080, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + aux_sym_4185 a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have h_step_11217 : a ≤ D := h_step_4123.trans ((aux_le_lem_131 L).trans (by rw [hD]; exact aux_sym_7553 (by omega)))
  have aux_sym_8921 : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, mvpolyCoeffSumDef_18 (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, mvpolyCoeffSumDef_18]
    · rw [hφ o ho, eq_of_mvpoly_lem_23 (h_step_23809 o ho), hD]; exact (hPs o).2
  have hcard : card (AuxNs5085.auxDef_256 φ) ≤ g :=
    (card_le_of_mvpoly_lem_15 φ hι h_step_11217 aux_sym_8921).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have h_step_10146 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have aux_sym_7917 : ∀ o, aux_sym_388 g (AuxNs5085.aux_sym_7162 φ o) := fun o =>
    aux_sym_6714 (AuxNs5085.of_mvpoly_lem_147 φ a D h_step_10146 o (aux_sym_8921 o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have h_step_44498 : mvpolyFinsetAevalDef_14 (Finset.univ.map e')
      (fun i => subst (fun k => (AuxNs5085.aux_decl_325 φ k : ℚ)) (AuxNs5085.aux_sym_7162 φ i)) ξ := by
    simp only [AuxNs5085.aux_eq_lem_14365]; exact h_step_31211
  have h_step_10523 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', aux_sym_4775, θ, W, B, A, h_step_51578, hθ, h_step_39649, h_step_16121, h_step_51502, h_step_16576, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (AuxNs5085.auxDef_256 φ) (σ ⊕ Fin r) (fun k => (AuxNs5085.aux_decl_325 φ k : ℚ)) e'
      (fun l => AuxNs5085.aux_sym_7162 φ l) ξ hι hcard aux_sym_7917 h_step_44498 h_step_10523
  obtain ⟨h_step_30850, aux_sym_2099, hB0, hAx⟩ := hlast
  generalize hG : (aux_sym_6031 a)^[729] g = G at h_step_51578 hθ h_step_39649 h_step_16121 h_step_51502
  have h_step_47766 := aux_le_lem_7777 h_step_19720 a L D g hD hg
  rw [hG] at h_step_47766
  have hN : G ≤ size (L + 2 * aux_sym_4185 a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_47766
  have h_step_2591 : mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact h_step_30850
  have h_step_48220 : aux_sym_5167.V.AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact aux_sym_2099
  have h_step_35633 : mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have h_step_2736 : ∀ l, mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have h_step_19400 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have h_step_46413 : 0 ≤ Real.log X := by linarith
  have h_step_38792 : ∑ k, aux_sym_4157.ht ((AuxNs5085.aux_decl_325 φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, aux_sym_4157.ht ((AuxNs5085.aux_decl_325 φ k : ℤ) : ℚ) ≤ ∑ _k : AuxNs5085.auxDef_256 φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => coeff_le_lem_3 (by omega) (hnorm k.1) k.2
      _ = card (AuxNs5085.auxDef_256 φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) h_step_46413)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, aux_sym_4157.ht ((AuxNs5085.aux_decl_325 φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * aux_sym_4185 a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_47766) h_step_46413
  have h_step_43670 : ∀ k, aux_sym_4157.ht (c' k) ≤ (size (L + 2 * aux_sym_4185 a 2) : ℝ) * Real.log X := fun k =>
    (h_step_51578.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have h_step_29855 : 𝒢.aux_sym_8954 X (L + 3 * aux_sym_4185 a 2) (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := aux_sym_5649 F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * aux_sym_4185 a 2) c' ξ θ hsa (by omega) hX (by omega)
      (h_step_51578.2.1.trans hN) h_step_43670 (fun l => 𝒢.aux_sym_8761 (by omega) le_rfl (by omega) (hU.2 l).1) (aux_sym_6714 hθ hN)
    rwa [show L + 2 * aux_sym_4185 a 2 + aux_sym_4185 a 2 = L + 3 * aux_sym_4185 a 2 by ring] at h
  have h_step_12211 : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact aux_sym_290 𝒢.z)
  have h_step_40667 : ∀ l, AuxNs1544.aux_sym_271 (⟨W, B, A, h_step_16576⟩ : AuxNs1544 γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show mvpolyPolyEvalDef_14 _ _ _ (A l) / mvpolyPolyEvalDef_14 _ _ _ B = ξ l
    rw [← h_step_2736 l, mul_div_cancel_left₀ _ h_step_35633]
  refine ⟨γ', hγ', ⟨W, B, A, h_step_16576⟩, c', aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨h_step_51578.2.1.trans hN, of_mvpoly_poly_lem_7 h_step_39649 hN, of_mvpoly_poly_lem_7 h_step_16121 hN, fun l => of_mvpoly_poly_lem_7 (h_step_51502 l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, h_step_43670, h_step_29855,
    ⟨hind, h_step_48220, ⟨h_step_2591, aux_ne_zero_lem_14 _ _ _ h_step_16576 h_step_2591 h_step_48220, fun l => by rw [h_step_40667 l]; exact h_step_12211 l⟩,
      funext h_step_40667⟩, fun ρ hρ => NumberFieldDerivationNs2.of_mvpoly_alg_hom_lem_7 _ ρ c' e ξ _ h_step_10523 aux_sym_2099 h_step_30850 hB0 hAx hρ⟩

end aux_sym_5167.V.AuxNs1303
