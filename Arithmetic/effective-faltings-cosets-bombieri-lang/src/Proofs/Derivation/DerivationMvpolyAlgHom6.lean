module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_14019 {S : AuxNs1802} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.AuxStruct13 S.E)} (hAB : A ⊆ B) {δ : S.G.AuxStruct13 K} (h : S.mvpolyAevalDef_87 A δ) :
    S.mvpolyAevalDef_87 B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem sum_eq_zero_of_derivation_mvpoly_lem (h_step_38211 : AuxNs4208) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_23698 : AuxNs4747 G)
    (aux_sym_3059 : AuxNs1276 G) (S : AuxNs1802) (g : ℕ) (θ : S.k) (hS : S.AuxNs3915 g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.AuxNs1184 g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (aux_sym_7894 : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, aux_sym_9536 m (fun t : T' => W t) (W i))
    (hspec : AuxNs2546 S.E W aux_sym_7894)
    (h_step_7366 : ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G^[50] m) h → aeval W h ≠ 0 → aeval aux_sym_7894 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (aux_sym_3628 : Fin (N + 1) → S.G.AuxStruct13 Ω₁)
    (pt : Fin (N + 1) → S.G.AuxStruct13 S.E) (aux_sym_2944 : Fin (N + 1) → Fin (S.r + 1) → ι)
    (h_step_26073 : ∀ i, (aux_sym_3628 i).AuxNs346 fun l => W (aux_sym_2944 i l)) (aux_sym_2202 : ∀ i, (pt i).AuxNs346 fun l => aux_sym_7894 (aux_sym_2944 i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (h_step_20265 : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.derivationDef_128 D (aux_sym_3628 i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) W aux_sym_7894 hspec
  obtain ⟨J, aux_sym_5952, -⟩ := S.aux_lem_8981 (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have h_step_7002 : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) = aeval aux_sym_7894 q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval aux_sym_7894 := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (aux_sym_3628 i, pt i) ∈ J := by
    intro i
    refine (aux_sym_5952 _ _).2 ⟨fun l => ⟨W (aux_sym_2944 i l), X (aux_sym_2944 i l), aeval_X W _⟩, h_step_26073 i, ?_⟩
    convert aux_sym_2202 i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • aux_sym_3628 i with hδ
  set y := ∑ i, c i • pt i with hy
  have h_step_26994 : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (aux_sym_3628 i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, h_step_42960, hzy⟩ := (aux_sym_5952 δ y).1 h_step_26994
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have h_step_35685 : δ.AuxNs346 fun l => aeval W (q l) := by
    convert h_step_42960 using 2 with l
    exact hq l
  have h_step_44705 : y.AuxNs346 fun l => aeval aux_sym_7894 (q l) := by
    convert hzy using 2 with l
    rw [← h_step_7002]
    congr 1
    exact Subtype.ext (by simp [hq])
  have aux_sym_3668 : m ≤ 2 * m := by omega
  have h_step_13241 : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, h_step_896, hb₁⟩ := aux_sym_3059 S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N aux_sym_3628
    (fun i l => W (aux_sym_2944 i l)) c h_step_13241 hind fun i =>
      ⟨h_step_26073 i, (hc i).trans aux_sym_3668, fun l => (hsize (aux_sym_2944 i l)).mono aux_sym_3668⟩
  have h_step_15217 : 2 * m ≤ G^[1] m := hG.aux_sym_266 (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.aux_le_lem_6 h_step_15217
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.aux_le_lem_6 hg₁) (by norm_num)
  have aux_sym_6613 : 2 * m ≤ G (2 * m) := (hG.aux_sym_117 _).le
  obtain ⟨o', b', T'', aux_sym_2965⟩ := Ψ.aux_sym_8302
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : AuxNs1889 (G (G (2 * m))) W T' aux_sym_7894 :=
    of_mvpoly_finset_lem_15 hspec hind fun h hb h0 =>
      h_step_7366 h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have h_step_21396 : y ∈ S.aux_sym_2671 (P - Ψ.Q) := by
    rw [Ψ.fld_1642]
    exact h_step_20265
  have h_step_11894 : (P - Ψ.Q).AuxNs3351 S.E δ :=
    h_step_23698 S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (aux_sym_2965.mono (by omega)) ι W T' aux_sym_7894 (hcard.trans (by omega)) hind
      hgen δ y q b₁ h_step_35685 h_step_44705 h_step_896 hb₁ h_step_21396
  have aux_sym_446 : S.mvpolyAevalDef_87 (S.aux_sym_9847 P : Set (S.G.AuxStruct13 S.E)) δ := by
    have h := (S.aux_iff_lem_537 _ _).2 h_step_11894
    rw [Ψ.fld_1642] at h
    exact aux_lem_14019 (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, h_step_46349, hP₀⟩ := S.aux_lem_2460 P
  have hloc : S.aux_sym_2671 P = S.aux_sym_2671 P₀ := by rw [← hP₀, S.eq_of_alg_hom_lem_17]
  have hstab : S.aux_sym_9847 P = S.aux_sym_9847 P₀ := by
    unfold AuxNs1802.aux_sym_9847
    rw [hloc]
  have aux_sym_8854 : S.AuxNs5559 P₀ δ := h_step_38211 S K₀ Ω₁ P₀ δ h_step_46349 (hstab ▸ aux_sym_446)
  have hsum := aux_sym_8854 (Ψ.lam b) (fun v aux_sym_6589 => by
    have h1 := (S.derivation_alg_hom_iff_lem_2 K₀.val P₀ v).2 aux_sym_6589
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have aux_sym_6589 : ∀ a, S.derivationDef_128 D δ a = ∑ i, (c i : Ω₁) * S.derivationDef_128 D (aux_sym_3628 i) a := by
    intro a
    simp only [δ, AuxNs1802.derivationDef_128, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [aux_sym_6589, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end AuxNs3019.AuxNs3294.AuxNs4625
