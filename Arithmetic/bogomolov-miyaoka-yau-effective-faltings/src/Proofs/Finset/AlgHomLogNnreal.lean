import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_5371 : auxDef_1455 := by
  intro cl aux_sym_2765 co lo aux_sym_1168 rc aux_sym_3555 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.aux_sym_1508 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have aux_sym_1508 := fun i => (aux_sym_3555 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.aux_decl_218 0 h → y.aux_decl_218 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.aux_eq_lem_12895 cl.fld_1474)).2.1 (hI.aux_sym_889.2 y hy) h).1
  have aux_sym_3044 := fun β : S.aux_sym_10325 => co L _ (S.X _) β.2 (auxDef_12100 M β) (hM.par β).2.1
  have aux_sym_6215 : ∀ x ∈ D, ∀ j, aux_sym_7087 b.1 (x.aux_decl_4 (aux_sym_5619 M x) j (a (aux_sym_5619 M x))) ((M.sp x).2.aux_decl_4 (auxDef_12100 M (M.sp x)) j
      (derivationDef_133 M a (M.sp x).1 * (S.X _).D (auxDef_12100 M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun h_step_27721 => hy (hI.marks.1 h_step_27721 hx e)) _
      (y.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 ((hM.par _).1.1 y (Or.inl e)) (y.aux_sym_1816 cl.fld_124 _))) j
    rwa [aux_sym_1508 _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.aux_decl_114, a (M.par β) / M.par β ∈ M.AuxStruct4 β ∧
      M.red β.1 (a (M.par β) / M.par β) = auxDef_12100 M β ^ (-1 : ℤ) * (derivationDef_133 M a β.1 * (S.X _).D (auxDef_12100 M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_step_50053⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have h_step_27721 : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.aux_sym_1375.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.aux_iff_lem_967 h_step_50053).1 ((hM.par (S.aux_sym_2786 β)).1.1 y (M.aux_sym_5876.2 hy))
      have h3 := cl.aux_sym_7194 Ω F y _ _ p0 h_step_50053
      rw [hc, cl.fld_124 Ω F y c c0] at h3
      have h4 := (y.aux_iff_lem_967 p0).1 h1
      simpa [div_eq_mul_inv] using y.aux_sym_1014 cl.aux_sym_7194 (reg y h_step_27721 _ h1) (y.aux_lem_32867 cl p0 (by omega))
    · rw [hM.toAuxStruct159.aux_eq_lem_15086 ((le _ _).trans (hM.par β).1.2.1) (aux_sym_2765.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        aux_sym_1508 _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, auxDef_12100]
  have val : ∀ β ∈ S.aux_decl_114, ∀ y, M.Over y β →
      aux_sym_7087 b.1 (y.val (a (M.par β) / M.par β)) (aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(aux_sym_3044 β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (aux_sym_3044 β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => aux_sym_6215 x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((aux_sym_3044 _).2.2.2.2.1 _ _).2 fun l hl => (aux_sym_6215 x hx l).aux_lem_392 ?_
      rw [((co Ω F X x _ (hI.aux_sym_889.1 x hx).1).2.2.2.2.1 _ _).1 (hI.aux_sym_889.1 x hx).2 l hl]
      simp [aux_sym_7087]
    · refine ((aux_sym_3044 _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((aux_sym_3044 _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (aux_sym_3044 β).2.2.1] at this
      simpa using this
    · rw [auxDef_12100, ← aux_sym_1508 _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.aux_iff_lem_272.1 c2)
  · obtain ⟨y, hy⟩ := hM.aux_sym_6565 β
    have hβ' := S.aux_sym_1375.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.aux_sym_5876.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_step_50053⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.aux_sym_2786 β)) / M.par (S.aux_sym_2786 β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.aux_lem_530 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.aux_sym_5876.2 hy)), e, y.alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926] at this

end aux_sym_5167.AuxNs6291.AuxNs253
