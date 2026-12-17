import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

private theorem aux_eq_lem_5996 (cl : AuxNs2638) (hD : AuxNs2012) {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (Y : Frame k F) (R : aux_sym_9762 k F) {t : F} (ht : Y.D t = 1) (h : R.aux_sym_61 t ≠ 0) : Y.K R = R.aux_sym_61 t - 1 := by
  have hz := R.aux_eq_lem_12895 cl.fld_1474
  obtain ⟨h0, hK⟩ := Y.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 R hz
  have := (((hD k F Y R _ hz).1 0 _ (derivation_lem_2 ((Y.D R.aux_sym_350)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.aux_lem_603 cl.aux_sym_7194]) t h).2
  rw [hK, ← R.aux_eq_lem_15486 cl.aux_sym_7194 h0, ← this]
  simp [ht]

open IntermediateField in
theorem aux_lem_5309 : auxDef_730 := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.fld_2218
  obtain ⟨E, hE⟩ : ∃ E : AuxNs84 k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.aux_sym_377 = 2 := by rw [hE, aux_lem_25787, finsupp_eq_lem_38, finsupp_eq_lem_38]; rfl
  have aux_sym_2418 : E P = 1 := by simp [hE, hPQ]
  have aux_sym_1855 : E Q = 1 := by simp [hE, hPQ]
  have aux_sym_3783 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, aux_sym_706, aux_sym_6520⟩ := hex (by rw [hg, deg]; norm_num) P
  replace aux_sym_6520 : P.aux_sym_61 f = -1 := by omega
  have low : ∀ R, -E R ≤ R.aux_sym_61 f := fun R => (R.aux_iff_lem_967 aux_sym_706).1 ((cl.aux_sym_3971 k F E f).1 hf R)
  have aux_sym_6833 : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.fld_124 k F P c (by rintro rfl; exact aux_sym_706 (by simpa using h))
    rw [← h] at this
    omega
  have aux_sym_3294 : Q.aux_sym_61 f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ aux_sym_2217 k (Finsupp.single P 1 : AuxNs84 k F) := (cl.aux_sym_3971 k F _ _).2 fun R => Or.inr (by
      rw [R.aux_lem_603 cl.aux_sym_7194, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ aux_sym_2217 k (Finsupp.single P 1 : AuxNs84 k F) := (cl.aux_sym_3971 k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, aux_sym_6520]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [aux_sym_3783 R hR hR'] at this)
    have h3 := cl.fld_1690 k F (Finsupp.single P 1) (by rw [hg, finsupp_eq_lem_38]; norm_num)
    rw [hg, finsupp_eq_lem_38] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : aux_sym_2217 k (Finsupp.single P 1 : AuxNs84 k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact aux_sym_6833 c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, aux_sym_8921⟩ := cl.aux_sym_5160 k F f aux_sym_6833
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.aux_sym_61 f = -1 → R ∈ (aux_decl_448 k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, aux_sym_171 cl.fld_2726 aux_sym_706]
      omega
    rw [AuxNs84.aux_sym_5160, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P aux_sym_6520) (mem Q aux_sym_3294) hPQ fun R _ h => by
      have := low R
      rw [aux_sym_3783 R h.1 h.2] at this
      rw [aux_sym_171 cl.fld_2726 aux_sym_706]
      omega, aux_sym_171 cl.fld_2726 aux_sym_706, aux_sym_171 cl.fld_2726 aux_sym_706, aux_sym_6520, aux_sym_3294] at aux_sym_8921
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.fld_1821 k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact aux_sym_6833 c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have h_step_21984 : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : aux_sym_9762 k F) g, (R.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ)).aux_sym_61 (σ g) = R.aux_sym_61 g := fun R g =>
    (cl.fld_2163 k F F (AuxNs1877.ringHomAlgHomDef σ) R g).1
  have hQ : Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = P := by
    by_contra h
    by_cases h' : Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.aux_eq_lem_15486 cl.aux_sym_7194 aux_sym_706, aux_sym_3294]; rfl)).2 σ 1 h'
        (aux_eq_lem_1796 (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ))
      have h2 := tr Q f
      rw [aux_sym_3783 _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.aux_sym_4124 k F f aux_sym_6833
  let Y : Frame k F := ⟨f, D, hD1⟩
  have aux_sym_1615 := aux_eq_lem_5996 cl hD Y P hD1 (by omega)
  have h_step_35739 := aux_eq_lem_5996 cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ aux_sym_2217 k E := fun c => Submodule.sub_mem _ hf
    ((cl.aux_sym_3971 k F _ _).2 fun R => R.aux_lem_27824 (by have := e0 R; omega) (R.aux_sym_1816 cl.fld_124 c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.aux_sym_61 (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [aux_sym_3783 R hR.2.1 hR.1] at h0
    have h1 := (R.aux_iff_lem_967 (sub_ne_zero.2 (aux_sym_6833 _))).1 (R.alg_hom_lem_99 cl (Or.inr h0))
    have h2 := aux_eq_lem_5996 cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (aux_sym_6833 _)) {R}
    rw [Finset.sum_singleton, aux_sym_3783 R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.fld_1093 k F Y
    rw [hg, AuxNs84.aux_sym_377, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (aux_sym_6833 _)) {R.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ), R}
      rw [map_sub, σf, h_step_21984] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ))
      omega
    have h := tr R g
    rwa [this] at h

end aux_sym_5167.AuxNs6291.AuxNs417
