import Proofs.WittVector.WittMvpolyMatrix64
import Proofs.WittVector.WittMvpolyFinrankLt
import Foundations.WittVector.WittMvpolyPoly2

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_of_mvpoly_lem_73 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def mvpolyDef_134 (w : σ → ℤ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem iff_of_mvpoly_lem_23 {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvpolyDef_134 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def auxDef_11608 (p : ℕ) {ι : Type} {dep : ι → ℕ} : aux_sym_384 dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem eq_of_witt_matrix_lem_4 (m N : ℕ) (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittMatrixRingHomDef_4 p K m N aux_sym_2554 = aux_sym_6310.aux_sym_47 aux_sym_2554 (aux_sym_3790 p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittMatrixRingHomDef_4, aux_sym_6310.aux_sym_47, Matrix.mulVec, dotProduct, Matrix.map_apply, aux_sym_6310.aux_sym_2745, algebraMap_eq]

private theorem aux_lem_9889 (m N : ℕ) (l : Fin N) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_134 K (auxDef_11608 p (dep := fun _ : Fin N => m + 1))) 1 m
        (aux_sym_3790 p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), iff_of_mvpoly_lem_23, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem coeff_of_witt_matrix_lem (m N : ℕ)
    (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : aux_sym_384 fun _ : Fin N => m + 1) :
    ((wittMatrixRingHomDef_4 p K m N aux_sym_2554 v.1.1).coeff v.1.2).IsWeightedHomogeneous (auxDef_11608 p) (auxDef_11608 p v) := by
  have h := aux_sym_6310.aux_sym_3264.aux_sym_47 (Φ := mvpolyDef_134 K (auxDef_11608 p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) aux_sym_2554
    (fun l => aux_lem_9889 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [iff_of_mvpoly_lem_23, one_mul] at h
  rw [eq_of_witt_matrix_lem_4]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def auxDef_3810 : Fin N × Fin (m + 1) ≃ aux_sym_384 (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem aux_eq_lem_6711 (x : Fin N × Fin (m + 1)) : auxDef_3810 x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def finsuppDef_8 : aux_sym_87 (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (auxDef_3810 (k, j))
      invFun := fun α v => α (auxDef_3810.symm v).1 (auxDef_3810.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem sum_lem_8 {R : Type} [AddCommMonoid R] (w : aux_sym_384 (fun _ : Fin N => m + 1) → R)
    (a : aux_sym_87 fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), finsuppDef_8 a k j • w (auxDef_3810 (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), finsuppDef_8 a x.1 x.2 • w (auxDef_3810 (x.1, x.2)) :=
        (Fintype.sum_equiv auxDef_3810 _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => finsuppDef_8 a k j • w (auxDef_3810 (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem finsupp_sum_eq_lem_30 (a : aux_sym_87 fun _ : Fin N => m + 1) :
    Finsupp.weight (auxDef_11608 p) a = ((∑ k, auxDef_5342 p (finsuppDef_8 a k) : ℕ) : ℤ) := by
  rw [sum_lem_8]
  simp only [auxDef_5342, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [auxDef_11608, aux_eq_lem_6711, mul_comm]

private theorem sum_eq_lem_928 (ω : Fin N → ℝ) (a : aux_sym_87 fun _ : Fin N => m + 1) :
    aux_sym_377 p ω a = (∑ k, ω k * (auxDef_5342 p (finsuppDef_8 a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, sum_lem_8, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [auxDef_5342, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [aux_sym_3308, aux_eq_lem_6711, nsmul_eq_mul, pow_succ]
  field_simp

private theorem aux_eq_lem_15053 (i : Fin N) (a : aux_sym_87 fun _ : Fin N => m + 1) :
    aux_sym_377 p (aux_sym_5845 {i}) a = (auxDef_5342 p (finsuppDef_8 a i) : ℝ) / (p : ℝ) ^ m := by
  rw [sum_eq_lem_928]
  congr 1
  simp [aux_sym_5845]
end Count

theorem aux_lem_5223 : auxDef_12890 := by
  classical
  intro h_step_45528 p _ K _ _ N q b X m θ aux_sym_2554 hN hb hX hm hθ
  obtain ⟨S, hS, h_step_40890⟩ := h_step_45528 p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, auxDef_5342 p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) h_step_40890)
  have aux_sym_6822 : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, auxDef_5342 p (a k) = S ∧
      (auxDef_5342 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨aux_sym_1872, aux_sym_6184, h_step_11045⟩ : ∃ aux_sym_1872 : Finset (aux_sym_87 fun _ : Fin N => m + 1),
      (∀ a, a ∈ aux_sym_1872 ↔ ∑ k, auxDef_5342 p (finsuppDef_8 a k) = S) ∧
      aux_sym_1872.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, auxDef_5342 p (a k) = S} :=
    ⟨hfin.toFinset.map finsuppDef_8.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨aux_sym_10453, h_step_50624, h_step_17010⟩ : ∃ aux_sym_10453 : Fin N → Finset (aux_sym_87 fun _ : Fin N => m + 1),
      (∀ i a, a ∈ aux_sym_10453 i ↔ ∑ k, auxDef_5342 p (finsuppDef_8 a k) = S ∧
        (auxDef_5342 p (finsuppDef_8 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (aux_sym_10453 i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, auxDef_5342 p (a k) = S ∧
        (auxDef_5342 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (aux_sym_6822 i).toFinset.map finsuppDef_8.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (aux_sym_6822 i)]⟩
  have hlt : q * ∑ i, (aux_sym_10453 i).card < aux_sym_1872.card := by
    rw [h_step_11045]
    simp only [h_step_17010]
    exact h_step_40890
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ aux_sym_1872} → K) →ₗ[K] AuxStruct4 K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : aux_sym_87 fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : aux_sym_87 fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ aux_sym_1872} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ aux_sym_10453 x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N (aux_sym_2554 j.1.1)) (Φ c)).coeff
        (j.2 : aux_sym_87 fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : aux_sym_87 fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N (aux_sym_2554 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have aux_sym_5952 : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ aux_sym_10453 x.2}) = q * ∑ i, (aux_sym_10453 i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ aux_sym_10453 x.2}) → K) <
      Module.finrank K ({a // a ∈ aux_sym_1872} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, aux_sym_5952,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ aux_sym_1872 then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ aux_sym_1872 := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (auxDef_11608 p) (S : ℤ) := fun a ha => by
    rw [finsupp_sum_eq_lem_30, (aux_sym_6184 a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine aux_iff_lem_956.2 fun a ha => ?_
    rw [sum_eq_lem_928]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (aux_sym_6184 a).1 (hsupp a ha)]
  · refine aux_iff_lem_1923.2 fun a ha => ?_
    have hQ := aeval_of_mvpoly_lem_73 (coeff_of_witt_matrix_lem m N (aux_sym_2554 f)) hhom
    have hw : Finsupp.weight (auxDef_11608 p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [finsupp_sum_eq_lem_30, Nat.cast_inj] at hw
    by_contra aux_sym_4595
    have hlt' : (auxDef_5342 p (finsuppDef_8 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← aux_eq_lem_15053 i a]
      exact not_le.1 aux_sym_4595
    have h0 := congrFun hc ⟨(f, i), ⟨a, (h_step_50624 i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end aux_sym_4781.AuxNs4098.AuxNs2724
