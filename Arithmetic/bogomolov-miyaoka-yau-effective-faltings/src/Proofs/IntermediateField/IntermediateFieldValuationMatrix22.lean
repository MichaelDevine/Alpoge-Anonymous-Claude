import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs897

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L}

def aux_decl_323 (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325) (ω : F) (β : S.aux_sym_10325) : F :=
  if β ∈ P ∨ S.aux_sym_2786 β ∈ P then M.par β + ω * M.par (S.aux_sym_2786 β) else 1

def aux_sym_259 {ρ : ℕ} (g : aux_sym_5458 F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : AuxNs5020 Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem aux_lem_23645 {b : Valuation Ω ℝ≥0} {M : AuxStruct121 Ω F S} {β : S.aux_sym_10325}
    (hR : ∀ a, a ∈ M.AuxStruct4 β ↔ ∀ V : ValuationSubring F, AuxNs1608 b V → (∀ a' ∈ M.AuxStruct4 β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.AuxStruct4 β, a' ∈ V) → a ∈ V) : a ∈ M.AuxStruct4 β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem aux_iff_lem_1779 {L : Type} [Field L] {S : AuxNs5357 L} (β : S.aux_sym_10325) : β ∈ S.aux_decl_114 ↔ S.aux_sym_2786 β ≠ β := by
  simp [AuxNs5357.aux_decl_114]

theorem aux_sym_1375 {L : Type} [Field L] {S : AuxNs5357 L} (β : S.aux_sym_10325) : S.aux_sym_2786 β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114 := by
  rw [aux_iff_lem_1779, aux_iff_lem_1779, S.aux_sym_5386]
  exact ne_comm

theorem aux_eq_lem_7428 {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : aux_sym_5458 F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end AuxNs897

open AuxNs897 in
theorem aux_sym_4683 : auxDef_5963 := by
  intro k aux_sym_3262 h_step_33833 hSp hId aux_sym_9614 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have aux_sym_7519 : AuxNs4937 b.1 M := hP.model.pre
  have aux_sym_6653 : ∀ i, 0 ≤ S.d i := (h_step_33833 L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.AuxStruct4 β ↔ ∀ V : ValuationSubring F, AuxNs1608 b.1 V → (∀ a' ∈ M.AuxStruct4 β, a' ∈ V) → a ∈ V :=
    fun β => ((aux_sym_3262.rings L Ω F t hB E.X b S M aux_sym_7519).2 β).2.2.1
  have hgen : ∀ β ∈ S.aux_decl_114, M.gen E.X (S.aux_sym_2786 β) = -M.gen E.X β :=
    fun β hβ => (k.loc.fld_450 L Ω F t hB E.X b S M aux_sym_7519 β hβ).1
  have aux_sym_10060 := (aux_sym_3262.aux_sym_10060 L Ω F t hB E.X b S M aux_sym_7519).1
  have h_step_42222 : ∀ β, G β ≠ 0 := hG.aux_sym_1281.ne
  obtain ⟨s₀, hs₀, h_step_55897⟩ := hSp L Ω F t hB E.X b S M aux_sym_7519 G hG.aux_sym_1281 (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹) ∈ M.AuxStruct4 β ∧
        (if β ∈ P ∨ S.aux_sym_2786 β ∈ P then -ω * (σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.AuxStruct4 β) ∧
      (∀ σ ∈ s, ∀ β, AuxNs445 E.X M P lam G β (W σ, σ) (σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.aux_sym_2786 β ∈ P then -ω * (σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.AuxStruct4 β := by
    intro ω hω
    obtain ⟨h_step_21268, hqv⟩ := hId L Ω F t hB E.X b S M aux_sym_7519 P hP.sub ω hω (aux_decl_323 M P ω) (fun β => rfl)
    have mG := ((aux_sym_3262.mul L Ω F t hB E.X b S M aux_sym_7519).2 G hG.aux_sym_1281).2.1 _ h_step_21268
    have h_step_5341 := ((aux_sym_3262.mul L Ω F t hB E.X b S M aux_sym_7519).2 _ mG.1).2.1 _ aux_sym_10060.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M aux_sym_7519 _ h_step_5341.1 (fun i => by
      have h1 := (h_step_5341.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (aux_sym_10060.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := aux_sym_6653 i
      omega)
    have aux_sym_8036 : ∀ β, G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => h_step_5341.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹) ∈ M.AuxStruct4 β ∧
        (if β ∈ P ∨ S.aux_sym_2786 β ∈ P then -ω * (σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.AuxStruct4 β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine aux_lem_23645 (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact aux_lem_23645 (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, AuxNs445 E.X M P lam G β (W, σ)
        (σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.aux_sym_2786 β ∈ P then -ω * (σ / (G β * aux_decl_323 M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine aux_sym_9614 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := aux_sym_8036 β
        by_cases hβ : β ∈ P ∨ S.aux_sym_2786 β ∈ P
        · have hn : β ∈ S.aux_decl_114 := hβ.elim (fun h => hP.sub h) fun h => (aux_sym_1375 β).1 (hP.sub h)
          have ho : S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P := by rw [S.aux_sym_5386]; exact hβ.symm
          simp only [aux_decl_323, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [aux_sym_4166, aux_decl_323, hβ, ho, ↓reduceIte, hgen β hn]
          have h_step_54981 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P) := by rw [S.aux_sym_5386]; exact fun h => hβ h.symm
          simp only [aux_decl_323, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have h_step_54981 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [aux_sym_4166, aux_decl_323, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨aux_sym_8036 β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_sym_9427⟩ : ∃ d : Finset (AuxNs5020 Ω F ρ),
      (∀ i ∈ d, (∃ j, i = aux_sym_259 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = aux_sym_259 0 0 0 φ) ∨ (∃ a ∈ s₀, i = aux_sym_259 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = aux_sym_259 (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = aux_sym_259 (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = aux_sym_259 (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, aux_sym_259 0 0 (Pi.single j 1) 0 ∈ d) ∧ aux_sym_259 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.aux_decl_114, aux_sym_259 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, aux_sym_259 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, aux_sym_259 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, aux_sym_259 (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, aux_sym_259 (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, aux_sym_259 (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => aux_sym_259 0 0 (Pi.single j 1) 0) ∪ {aux_sym_259 0 0 0 (algebraMap Ω F τ)} ∪
      S.aux_decl_114.image (fun β => aux_sym_259 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => aux_sym_259 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => aux_sym_259 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => aux_sym_259 (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => aux_sym_259 (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => aux_sym_259 (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h_step_799 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 h_step_799
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.AuxStruct4 β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have h_step_1798 : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ aux_sym_5846 (aux_sym_7356 d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have h_step_13455 : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, aux_sym_1112, rfl⟩, fun β hβ => ⟨_, aux_sym_9946 β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [aux_sym_4847, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, aux_sym_1112, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, h_step_16401, -⟩ := h_step_55897 β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((aux_lem_474 V ha0).2 (hV _ h_step_16401)) (Finset.le_sup (f := fun i => V.valuation i.s) (aux_sym_8362 a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [aux_sym_259]
    · simp [aux_sym_259]
    · exact (aux_lem_474 V (h_step_42222 β)).2 (hV _ (hs₀ a' ha' β))
    · simp [aux_sym_259]
    · simp [aux_sym_259]
    · simp [aux_sym_259]
  ·
    have h_step_11423 : ∀ (g : aux_sym_5458 F ρ) (a a' : F), a ∈ M.AuxStruct4 β → a' ∈ M.AuxStruct4 β → AuxNs445 E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {aux_sym_10943 E.X M P lam β, aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', aux_eq_lem_7428]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact aux_lem_24988 (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact aux_lem_24988 (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact aux_lem_24988 (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [h_step_13455 j a (G β) (h_step_42222 β)]
        exact aux_lem_24988 (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact h_step_11423 _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact h_step_11423 _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ aux_sym_5846 (aux_sym_7356 d) V := by
        intro j
        obtain ⟨a, ha, ha0, h_step_16401, -⟩ := h_step_55897 β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [h_step_13455 j a (G β) (h_step_42222 β), smul_smul, div_mul_div_cancel₀ ha0, div_self (h_step_42222 β), one_smul]
        rw [this]
        exact aux_lem_24988 (hV _ h_step_16401) (h_step_1798 V _ (aux_sym_4723 j a ha))
      have step : ∀ (g : aux_sym_5458 F ρ) (o : Fin ρ → F) (u a' : F), g ∈ aux_sym_5846 (aux_sym_7356 d) V → (∀ j, o j ∈ M.AuxStruct4 β) → u ≠ 0 →
          u⁻¹ ∈ M.AuxStruct4 β → g = G β • ((o, 0) + u • aux_sym_10943 E.X M P lam β + a' • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)) →
          G β • aux_sym_10943 E.X M P lam β + (a' / u) • (G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)) ∈ aux_sym_5846 (aux_sym_7356 d) V := by
        intro g o u a' hg ho hu hu' aux_sym_7719
        have h_step_31796 : G β • ((o, 0) : aux_sym_5458 F ρ) ∈ aux_sym_5846 (aux_sym_7356 d) V := by
          rw [aux_eq_lem_7428]
          exact Submodule.sum_mem _ fun j _ => aux_lem_24988 (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : aux_sym_5458 F ρ) =
            u • (G β • aux_sym_10943 E.X M P lam β + (a' / u) • (G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β))) := by
          rw [aux_sym_7719]
          match_scalars <;> field_simp
          ring
        have h2 : G β • aux_sym_10943 E.X M P lam β + (a' / u) • (G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)) =
            u⁻¹ • (g - G β • ((o, 0) : aux_sym_5458 F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact aux_lem_24988 (hV _ hu') (sub_mem hg h_step_31796)
      obtain ⟨h_step_34968, σ₁, h_step_13932, h_step_45118, hu₁⟩ := hs₁ β
      obtain ⟨h_step_51539, σ₂, h_step_49230, h_step_34024, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ h_step_13932 β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ h_step_49230 β
      have X₁ := step _ o₁ _ _ (h_step_1798 V _ (aux_sym_6905 σ₁ h_step_13932)) ho₁ (div_ne_zero h_step_45118 h_step_34968) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (h_step_1798 V _ (aux_sym_9427 σ₂ h_step_49230)) ho₂ (div_ne_zero h_step_34024 h_step_51539) (by rwa [inv_div]) he₂
      have h_step_13826 : G β • aux_sym_10943 E.X M P lam β ∈ aux_sym_5846 (aux_sym_7356 d) V ∧ G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β) ∈ aux_sym_5846 (aux_sym_7356 d) V := by
        by_cases hc : β ∈ P ∨ S.aux_sym_2786 β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero h_step_45118 h_step_34968), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero h_step_34024 h_step_51539), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • aux_sym_10943 E.X M P lam β = (2 : F)⁻¹ • ((G β • aux_sym_10943 E.X M P lam β - G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)) +
                (G β • aux_sym_10943 E.X M P lam β + G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β))) := by
              rw [show ∀ x y : aux_sym_5458 F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_step_15702, one_smul]
            rw [this]
            exact aux_lem_24988 h2 (add_mem X₁ X₂)
          · have : G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β) = (2 : F)⁻¹ • ((G β • aux_sym_10943 E.X M P lam β + G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)) -
                (G β • aux_sym_10943 E.X M P lam β - G β • aux_sym_10943 E.X M P lam (S.aux_sym_2786 β))) := by
              rw [show ∀ x y : aux_sym_5458 F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_step_15702, one_smul]
            rw [this]
            exact aux_lem_24988 h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.aux_decl_114
          · have ho : ¬(S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P) := by rw [S.aux_sym_5386]; exact fun h => hc h.symm
            have hl : lam (S.aux_sym_2786 β) = lam β := funext fun j => by         simpa [hc] using hF.aux_sym_1727 β j
            have : aux_sym_10943 E.X M P lam (S.aux_sym_2786 β) = -aux_sym_10943 E.X M P lam β := by
              simp only [aux_sym_10943, aux_sym_4166, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.aux_sym_2786 β = β := not_not.1 fun h => hn ((aux_iff_lem_1779 β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact h_step_13826.1
      · exact h_step_13826.2
  ·
    obtain ⟨a, ha, ha0, h_step_16401, aux_sym_4595⟩ := h_step_55897 β
    obtain ⟨a', ha', h1, h2, h3⟩ := aux_sym_4595 hβ
    refine ⟨_, aux_sym_3185 a ha a' ha', ?_, h1, h2, h3⟩
    refine aux_lem_23645 (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ h_step_16401)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [h_step_42222 β]
    simpa [aux_sym_259, e] using this

end aux_sym_5167.AuxNs6225.AuxNs18
