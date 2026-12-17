import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_11744 : auxDef_8219 := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.aux_sym_5632
  have hR := G.fld_761.mean L Ω t hB
  have hV := hM.toAuxStruct159
  have hW := hc.verts
  have aux_sym_9042 := (K.fld_2024 L Ω F t hB X b).2
  have g1 := fun i => (aux_sym_9042 S M.toAuxStruct285 hV i).2.1
  have g2 := (aux_sym_9042 _ _ hW ()).2.1
  obtain ⟨aux_sym_7160, aux_sym_7853, h_step_27447, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨aux_sym_7200, aux_sym_5657, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.aux_sym_6549.2 hβ
  have h_step_39290 : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at h_step_27447
  obtain ⟨h_step_30374, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, h_step_34625, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.aux_sym_2786 β)).2.2.1
  have hy0 : M.par (S.aux_sym_2786 β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : AuxNs4021 b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : aux_sym_9762 L (C.auxDef_223.K ()) := C.pt l
  let φ : F → ℤ := fun a => aux_decl_108 (fun x => M.Over x β ∧ C.τ x = l) a - (C.aux_decl_222.o Ω () P a +
    (if l = none then M.toAuxStruct285.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.toAuxStruct285.o Ω (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.aux_decl_222.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.alg_hom_le_lem r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have aux_sym_7858 : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.aux_eq_lem_5028 (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.aux_eq_lem_16600.le ((hz.alg_hom_eq_lem_94 _).le.trans hb)
      have h2 := hW.alg_hom_eq_lem_282 (i := ()) (b.alg_hom_le_lem r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have aux_sym_755 := hW.aux_sym_1826 hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at aux_sym_755
    have aux_sym_6595 : C.aux_decl_222.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).aux_sym_61 (C.X.x - algebraMap L C.K r) :=
      aux_sym_755.trans (congrArg _ aux_sym_7858)
    rw [aux_sym_6595]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := alg_hom_prod_eq_zero_lem φ ?_ he0 hx0 hu.aux_sym_356 k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.aux_sym_1826 hC hR _ he₁, ← hV.aux_sym_1826 hC hR _ he₂]
    have := hW.aux_sym_1826 hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, aux_eq_lem_11526 hC _ ha ha', hV.aux_eq_lem_10451 hC hR (g1 _) _ ha ha', hW.aux_eq_lem_10451 hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.alg_hom_eq_zero_lem_26 hC hR _ he0, hW.alg_hom_eq_zero_lem_26 hC hR P he0,
      aux_eq_zero_lem_1620 fun x _ => hC.fld_124 _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.aux_eq_lem_10451 hC hR (g1 _) (S.aux_sym_2786 β).2 hx0 hy0
    rw [hxy, hV.alg_hom_eq_zero_lem_26 hC hR _ h_step_34625, hV.aux_eq_lem_6448 hC hR _ hy1, (hM.par (S.aux_sym_2786 β)).2.1] at h2
    have aux_sym_7014 := aux_eq_zero_lem_1620 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => aux_sym_5657 hβ x hx.1
    simp only [φ, h1, hV.aux_eq_lem_6448 hC hR _ h_step_27447, hx1, aux_sym_7014]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have aux_sym_8753 := hu.2 (S.aux_sym_2786 β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.aux_sym_6549 hc.mid).1 u hu.aux_lem_8092
    rw [β.2.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.aux_eq_lem_10180 hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [AuxNs200.aux_decl_222] using h1)
    rw [hW.alg_hom_eq_zero_lem_26 hC hR P one_ne_zero] at h2
    have aux_sym_7014 := aux_eq_zero_lem_1620 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.aux_eq_lem_6448 hC hR _ u1.1, hV.aux_eq_lem_6448 hC hR _ aux_sym_8753.1, β.2.aux_eq_zero_lem_2154 hC u1.2,
      (S.aux_sym_2786 β).2.aux_eq_zero_lem_2154 hC aux_sym_8753.2, aux_sym_7014]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := aux_sym_7200 ξ hmid
    have aux_sym_8036 : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have h_step_12211 : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨aux_sym_8036, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, h_step_241⟩ := aux_sym_7853 ξ hmid
    have aux_sym_7014 : aux_decl_108 (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [sum_eq_of_finset_lem_54 _ _ {y}, Finset.sum_singleton]
      · have := (aux_sym_7160 y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (h_step_241 x ⟨hx.1, ?_⟩)
        have r1 := h_step_30374.1 x hx.1
        have r2 := x.aux_sym_1816 hC.fld_124 ξ
        have aux_sym_1252 := (x.aux_iff_lem_31 hC aux_sym_8036 (x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 r1 r2)).not.mpr h0
        rw [not_not, x.aux_lem_432 hC r1 r2, x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at aux_sym_1252
        exact sub_eq_zero.mp aux_sym_1252
    have aux_sym_8197 : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have aux_sym_6212 := hV.aux_eq_lem_10180 hC hR (g1 _) (S.aux_sym_2786 β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [aux_sym_8197, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.alg_hom_eq_zero_lem_26 hC hR _ (neg_ne_zero.mpr h_step_12211)] at aux_sym_6212
    simp only [φ, aux_sym_7014, aux_sym_6212, hV.aux_eq_lem_6448 hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have h_step_54988 := hc.mid.1.alg_hom_eq_lem_238 hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_step_54988
      have aux_sym_2337 := hW.aux_eq_lem_10180 hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [aux_sym_8197, hW.ext, Valuation.map_neg]; exact h_step_54988.le.trans_lt hlt)
      rw [hW.alg_hom_eq_zero_lem_26 hC hR _ (neg_ne_zero.mpr h_step_12211)] at aux_sym_2337
      rw [aux_sym_2337]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end aux_sym_5167.AuxNs6291.AuxNs2339
