import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_15036 : auxDef_8566 := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  choose p hp using hinv
  have h_step_17482 : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, aux_sym_9255, h_step_18509, hlen, hbij, h_step_26621⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp h_step_17482)) hp
  have aux_sym_6589 : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 aux_sym_9255
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, aux_sym_6589 i⟩, fun β => ⟨rfl, aux_sym_9255 β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * aux_sym_6360 (b.1 c) = M.aux_sym_272 (I.aux_sym_1028 β) at hc
  change AuxNs4021 b.1 m' (M.par (I.aux_sym_1028 β) / _) at hg
  change ∀ a ∈ M.AuxStruct4 (I.aux_sym_1028 β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.aux_sym_1028 γ).1 (j.σ f) = M.v γ.1 f := fun γ => aux_sym_6589 γ.1
  have tr : ∀ x', M.Over x' (I.aux_sym_1028 β) → ∃ x, M.Over x β ∧ ∀ a, x'.aux_sym_61 (j.σ a) = x.aux_sym_61 a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (aux_sym_9762.aux_bijective_lem_27 j).2 x'
    exact ⟨x, (h_step_18509 x β).mp h, fun a => (hC.fld_2163 _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.AuxStruct4 β, j.σ a ∈ M.AuxStruct4 (I.aux_sym_1028 β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← aux_sym_9255, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.aux_sym_1028 β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have aux_sym_9368 := (hv' β _).trans x0
  have aux_sym_9616 := (h_step_26621 β _ x0.le).trans (hM.par β).2.1
  have aux_sym_647 : ∀ x', M.Over x' (I.aux_sym_1028 β) → x'.aux_sym_61 (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.aux_sym_1028 β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, aux_sym_9368, div_one]
  have aux_sym_10939 : γ.2.aux_sym_61 (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.aux_eq_lem_15086 aux_sym_9368.le x1, γ.2.aux_eq_lem_10546 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 aux_sym_9368.le).mp aux_sym_9368) ((hV.aux_iff_lem_2068 x1.le).mp x1),
      aux_sym_9616, (hM.par γ).2.1, sub_self]
  have aux_sym_7933 := (γ.2.aux_iff_lem_31 hC ((hV.aux_iff_lem_2068 u1.le).mp u1) (.inr aux_sym_10939.ge)).mpr aux_sym_10939
  have l1 := γ.2.alg_hom_lem_99 hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr aux_sym_10939.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at aux_sym_7933 l1
  have lb := b.aux_eq_lem_84 (inv_ne_zero aux_sym_7933)
  have aux_sym_7392 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero aux_sym_7933)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 aux_sym_7392, x.aux_eq_lem_10546 hC.aux_sym_7194 (nz aux_sym_9368) (nz x1), aux_sym_647 x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.aux_eq_lem_1998, lb, u1, one_mul]) (by
      have := γ.2.aux_sym_1014 hC.aux_sym_7194 (γ.2.aux_sym_1816 hC.fld_124 l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ aux_sym_7933, map_one, ← hV.alg_hom_eq_lem_362 lb.le u1.le] at this)
  have aux_sym_3679 := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.aux_lem_8092
  rw [γ.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at aux_sym_3679
  have g1 := (hg.aux_lem_546 (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.aux_eq_lem_16600, mul_one]
    exact aux_sym_3679)).aux_lem_71 (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ aux_sym_7392, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end aux_sym_5167.AuxNs6291.AuxNs2339
