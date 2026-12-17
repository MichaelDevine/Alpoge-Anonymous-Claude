module
public import Proofs.MvPolynomial.MvpolyMatrixFinset6
public import Proofs.Matrix.MatrixDetRingHom15
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix Fintype
open scoped Nat

theorem mvpoly_le_lem_270 {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (aux_sym_1546 Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem aux_le_lem_8917 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.aux_sym_582 1 g
  have h_step_39726 : β ≤ G^[1] g := by simpa using hβ
  have aux_sym_3211 : 1 ≤ G^[1] g := by have := hG.aux_sym_117 g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.aux_sym_266 h_step_39726 g1
  have h_step_6302 : β + 1 ≤ G^[2] g := hG.aux_sym_266 h_step_39726 aux_sym_3211
  have aux_sym_7098 : β + g + 1 ≤ G^[3] g := hG.aux_sym_266 s2 (hG.up aux_sym_3211 (by norm_num))
  have aux_sym_2364 : (β + g + 1) ^ n ≤ G^[4] g := hG.aux_sym_32 aux_sym_7098 (hG.up (hn.trans g1) (by norm_num))
  have aux_sym_9620 : (β + 1) ^ n ≤ G^[4] g := hG.aux_sym_32 (hG.up h_step_6302 (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have aux_sym_1902 : a * (β + g + 1) ^ n ≤ G^[5] g := hG.aux_sym_351 (hG.up (ha.trans g1) (by norm_num)) aux_sym_2364
  have aux_sym_11020 : b * (β + 1) ^ n ≤ G^[5] g := hG.aux_sym_351 (hG.up (hb.trans g1) (by norm_num)) aux_sym_9620
  have t2 : 2 ^ g ≤ G^[2] g := hG.aux_sym_1341 g1
  have aux_sym_9222 : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.aux_sym_351 t2 t2
  have aux_sym_5882 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.aux_sym_351 aux_sym_1902 (hG.up aux_sym_9222 (by norm_num))
  have aux_sym_3315 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.aux_sym_266 aux_sym_5882 (hG.up aux_sym_3211 (by
      norm_num))
  have aux_sym_10324 : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.aux_sym_266 aux_sym_11020 (hG.up aux_sym_3211 (by norm_num))
  have aux_sym_8298 : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.aux_le_lem_55 aux_sym_10324
  have aux_sym_10220 := hG.aux_sym_32 aux_sym_3315 (hG.up aux_sym_10324 (by norm_num : 6 ≤ 7))
  have aux_sym_3537 := hG.aux_sym_351 (hG.up aux_sym_8298 (by norm_num : 7 ≤ 8)) aux_sym_10220
  have nβ : n * β ≤ G^[2] g := hG.aux_sym_351 (hn.trans g1) h_step_39726
  have aux_sym_1689 := hG.aux_sym_266 aux_sym_3537 (hG.up nβ (by norm_num : 2 ≤ 9))
  have h_step_1330 := hG.aux_sym_266 aux_sym_1689 (hG.up aux_sym_9620 (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.aux_sym_266 (hn.trans g1) (hb.trans g1)
  exact ⟨hG.aux_sym_266 (hG.up N2 (by norm_num)) aux_sym_11020, aux_sym_3537, h_step_1330⟩

theorem aux_sym_10655 : auxDef_5267 := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, h_step_51502⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := auxDef_8252 n g with h_step_28129
  have hβ : β ≤ G g := hD n g (by omega)
  have aux_sym_8921 : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (h_step_51502 m i).1
  obtain ⟨d, v, aux_sym_6653, h_step_27260, h_step_11949, h_step_52567, h_step_26873⟩ :=
    MatrixDetNs4.sum_ne_zero_of_matrix_lem (AuxNs310.auxDef_48 A β (β + g)) (H := 2 ^ g)
      (fun p q => AuxNs310.le_of_mvpoly_matrix_lem h_step_51502 p q)
  obtain ⟨hS1, hS2, aux_sym_6639⟩ := aux_le_lem_8917 hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : MatrixDetNs4.bound (μ × AuxNs310.finsetFinsuppDef σ (β + g)) (ι × AuxNs310.finsetFinsuppDef σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [MatrixDetNs4.bound, Fintype.card_prod, Fintype.card_coe, AuxNs310.card_eq_lem_48, hK]
    push_cast
    ring
  rw [hbound] at h_step_27260 h_step_11949
  have h_step_6579 : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_step_11949 j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × AuxNs310.finsetFinsuppDef σ β)
  refine ⟨card (ι × AuxNs310.finsetFinsuppDef σ β), Matrix.of fun i k => AuxNs310.aux_sym_131 β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, AuxNs310.card_eq_lem_48]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (aux_lem_31905 σ σ _ _ _ 0).1 (hL.le aux_sym_6639 (by norm_num)) (AuxNs310.card_lem_49 _ (h_step_6579 _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (AuxNs310.eq_zero_of_mvpoly_matrix_lem_8 aux_sym_8921 (h_step_52567 (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have h_step_21523 : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_step_27260
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have h_step_51241 : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr aux_sym_6653) h_step_21523)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have h_step_2799 := hH g Λ σ μ ι (A.map (aux_sym_1546 Λ)) (by omega)
      (fun m i => (mvpoly_le_lem_270 (A m i)).trans (aux_sym_8921 m i))
    have hx' := h_step_2799.1 x hx
    set B : Matrix ι (Fin (card (ι × AuxNs310.finsetFinsuppDef σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => AuxNs310.aux_sym_131 β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (aux_sym_1546 Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ auxDef_8252 (card σ) g} ≤
        LinearMap.range (B.map (aux_sym_1546 Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, h_step_33282⟩
      obtain ⟨a, ha⟩ := h_step_26873 Λ h_step_51241 (AuxNs310.coeffDef_3 β y)
        (by simpa using AuxNs310.eq_zero_of_mvpoly_matrix_lem_5 h_step_33282 hy0 (β + g))
      have h_step_42552 : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • AuxNs310.aux_sym_131 β (fun q => (v j q : Λ)) :=
          by
        rw [← AuxNs310.mvpoly_sum_eq_lem_16, ← ha, AuxNs310.eq_of_mvpoly_lem_51 h_step_33282]
      rw [SetLike.mem_coe, h_step_42552]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, AuxNs310.aux_eq_lem_749]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end aux_sym_5167.AuxNs2876
