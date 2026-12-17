import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs2870
open AuxNs6291
set_option linter.unusedSectionVars false

theorem aux_lem_33012 {P : Type} [AuxNs32 P] {g : P → ℕ} (tg : AuxNs5212 g) : AuxNs5212 fun π => 2 * g π + 1 :=
  ((AuxNs5212.const 2).mul tg).add (.const 1)

theorem exists_of_complex_lem_37 (pb : ComplexStruct3) {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
    {R : ∀ π x, aux_sym_9762 ℂ (C π x).K → Prop} (hc : AuxNs4528 Γ C)
    (hR : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q, AuxNs3765 Γ' (ρ.aux_decl_235 C) Q →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : AuxNs111 Γ fun π x => ∃ Q, R π x Q := by
  refine AuxNs111.congr (pb.ex (W := fun _ => Unit) (R := fun π x Q => R π x (Q ())) hc (AuxNs1384.const Unit)
    fun Γ' ρ Q hQ => hR Γ' ρ _ (hQ.aux_lem_373 (Hom.aux_sym_169 Γ') fun _ => ())) fun π x => ?_
  exact ⟨fun ⟨Q, h⟩ => ⟨fun _ => Q, h⟩, fun ⟨Q, h⟩ => ⟨_, h⟩⟩

theorem of_complex_lem_26 (dl : MvpolyComplexAevalStruct) (pb : ComplexStruct3) {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
    {R : ∀ π x, aux_sym_9762 ℂ (C π x).K → Prop} (hc : AuxNs4528 Γ C)
    (hR : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q, AuxNs3765 Γ' (ρ.aux_decl_235 C) Q →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) : AuxNs111 Γ fun π x => ∀ Q, R π x Q :=
  AuxNs111.congr (dl.not (exists_of_complex_lem_37 pb (R := fun π x Q => ¬R π x Q) hc fun Γ' ρ Q hQ => dl.not (hR Γ' ρ Q hQ)))
    fun _ _ => not_exists_not.symm

theorem aux_sym_2078 (fd : auxDef_1008) (dl : MvpolyComplexAevalStruct) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) {Γ : AuxStruct121}
    {C : ∀ π, Γ.X π → AuxNs3853} {Q Q' : ∀ π x, aux_sym_9762 ℂ (C π x).K} (hc : AuxNs4528 Γ C) (hQ : AuxNs3765 Γ C Q)
    (hQ' : AuxNs3765 Γ C Q') : AuxNs111 Γ fun π x => Q π x = Q' π x := by
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  refine AuxNs111.congr (kl.fld_2540 (R := fun π x f => (Q π x).aux_decl_218 1 f → (Q' π x).aux_decl_218 1 f) (fun π => g π + 1) hc
    (tg.add (.const 1)) ?_ fun Γ' ρ f hf => dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (pb.zero (hc.pull ρ) (hQ'.pull ρ) hf)) fun π x => ?_
  · intro π x h
    obtain ⟨aux_sym_1305, h_step_45432, aux_sym_706⟩ := (fd ℂ (C π x).K).single (Q π x)
    have e : Q' π x = Q π x :=
      (aux_sym_706 _).1 (h aux_sym_1305 (h_step_45432.trans (Nat.add_le_add_right (hg π x) 1)) ((aux_sym_706 _).2 rfl))
    exact fun f hf => e ▸ hf
  · constructor
    · intro e f hf
      exact e ▸ hf
    · intro h
      obtain ⟨aux_sym_1305, -, aux_sym_706⟩ := (fd ℂ (C π x).K).single (Q π x)
      exact ((aux_sym_706 _).1 (h aux_sym_1305 ((aux_sym_706 _).2 rfl))).symm

section
variable {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K]

theorem alg_hom_complex_iff_lem_5 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) (f : K) :
    P.aux_decl_218 0 f ↔ ∃ c : ℂ, P.aux_decl_218 1 (f - algebraMap ℂ K c) := by
  constructor
  · intro h
    exact ⟨_, L.aux_sym_7926 ℂ K P f h⟩
  · rintro ⟨c, hc⟩
    have h1 : P.aux_decl_218 0 (algebraMap ℂ K c) := by
      by_cases c0 : c = 0
      · left
        simp [c0]
      · exact Or.inr (alg_hom_eq_zero_lem_20 L P c0).ge
    have := aux_lem_26278 L P (aux_lem_27824 P (by norm_num) hc) h1
    rwa [sub_add_cancel] at this

theorem aux_iff_lem_1769 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) (f : K) (a : ℂ) :
    a = P.val f ↔ P.aux_decl_218 1 (f - algebraMap ℂ K a) ∨ (¬P.aux_decl_218 0 f ∧ a = 0) := by
  constructor
  · rintro rfl
    by_cases h : P.aux_decl_218 0 f
    · exact Or.inl (L.aux_sym_7926 ℂ K P f h)
    · refine Or.inr ⟨h, ?_⟩
      unfold aux_sym_9762.val
      rw [dif_neg]
      exact fun hc => h ((alg_hom_complex_iff_lem_5 L P f).2 hc)
  · rintro (h | ⟨h, rfl⟩)
    · have h0 : P.aux_decl_218 0 f := (alg_hom_complex_iff_lem_5 L P f).2 ⟨a, h⟩
      have aux_sym_6589 := L.aux_sym_7926 ℂ K P f h0
      have := aux_sym_3675 L P aux_sym_6589 h
      rw [sub_sub_sub_cancel_left, ← map_sub] at this
      by_contra aux_sym_8036
      exact alg_hom_lem_170 L P (sub_ne_zero.2 aux_sym_8036) this
    · unfold aux_sym_9762.val
      rw [dif_neg]
      exact fun hc => h ((alg_hom_complex_iff_lem_5 L P f).2 hc)

theorem le_of_complex_lem_24 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {u t : K} (hu : u ≠ 0) (ht : P.aux_sym_61 t = 1)
    (h : P.aux_decl_218 1 t → P.aux_decl_218 0 (t / u)) : P.aux_sym_61 u ≤ 1 := by
  have aux_sym_9449 := ne_zero_of_complex_lem_85 P ht
  have h1 := h (Or.inr ht.ge)
  rw [aux_iff_lem_29 P (div_ne_zero aux_sym_9449 hu), aux_eq_lem_10546 L P aux_sym_9449 hu, ht] at h1
  omega

theorem of_complex_lem_354 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {u : K} (hu : u ≠ 0) (h : P.aux_sym_61 u ≤ 1) (f : K)
    (hf : P.aux_decl_218 1 f) : P.aux_decl_218 0 (f / u) := by
  by_cases aux_sym_1305 : f = 0
  · left
    simp [aux_sym_1305]
  · rw [aux_iff_lem_29 P aux_sym_1305] at hf
    rw [aux_iff_lem_29 P (div_ne_zero aux_sym_1305 hu), aux_eq_lem_10546 L P aux_sym_1305 hu]
    omega

theorem iff_of_complex_lem_13 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) (u : K) :
    P.aux_sym_61 u = 1 ↔ u ≠ 0 ∧ P.aux_decl_218 1 u ∧ ∀ f, P.aux_decl_218 1 f → P.aux_decl_218 0 (f / u) := by
  constructor
  · intro h
    have hu := ne_zero_of_complex_lem_85 P h
    exact ⟨hu, Or.inr h.ge, of_complex_lem_354 L P hu h.le⟩
  · rintro ⟨hu, h1, h2⟩
    obtain ⟨t, ht⟩ := L.fld_1474 ℂ K P
    have := le_of_complex_lem_24 L P hu ht (h2 t)
    rw [aux_iff_lem_29 P hu] at h1
    omega

theorem iff_of_complex_lem_91 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) {t : K} (ht : P.aux_sym_61 t = 1) (n : ℤ) (f : K) :
    P.aux_decl_218 n f ↔ P.aux_decl_218 0 (f / t ^ n) := by
  have aux_sym_9449 := ne_zero_of_complex_lem_85 P ht
  by_cases aux_sym_1305 : f = 0
  · simp [aux_sym_1305, aux_sym_9762.aux_decl_218]
  · have hp : t ^ n ≠ 0 := zpow_ne_zero _ aux_sym_9449
    rw [aux_iff_lem_29 P aux_sym_1305, aux_iff_lem_29 P (div_ne_zero aux_sym_1305 hp), aux_eq_lem_10546 L P aux_sym_1305 hp, aux_eq_lem_11419 L P aux_sym_9449, ht]
    omega

theorem aux_sym_6017 (L : AuxNs2638) (P : aux_sym_9762 ℂ K) (n : ℤ) (f : K) :
    P.aux_decl_218 n f ↔ ∃ t, P.aux_sym_61 t = 1 ∧ P.aux_decl_218 0 (f / t ^ n) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := L.fld_1474 ℂ K P
    exact ⟨t, ht, (iff_of_complex_lem_91 L P ht n f).1 h⟩
  · rintro ⟨t, ht, h⟩
    exact (iff_of_complex_lem_91 L P ht n f).2 h

theorem iff_of_complex_lem_120 (P : aux_sym_9762 ℂ K) (f : K) : P.aux_sym_61 f = 0 ↔ f = 0 ∨ (P.aux_decl_218 0 f ∧ ¬P.aux_decl_218 1 f) := by
  by_cases aux_sym_1305 : f = 0
  · simp [aux_sym_1305, aux_sym_210]
  · rw [aux_iff_lem_29 P aux_sym_1305, aux_iff_lem_29 P aux_sym_1305]
    simp only [aux_sym_1305, false_or]
    constructor <;> intro h <;> omega

theorem aux_iff_lem_605 (L : AuxNs2638) (X : Frame ℂ K) (P : aux_sym_9762 ℂ K) :
    X.K P = 0 ↔ ∃ u, P.aux_sym_61 u = 1 ∧ P.aux_sym_61 (X.D u) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := L.fld_1474 ℂ K P
    have := L.fld_1197 ℂ K X P u hu
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, h⟩
    rw [L.fld_1197 ℂ K X P u hu, h, neg_zero]

end

variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {Q : ∀ π x, aux_sym_9762 ℂ (C π x).K} {φ : ∀ π x, (C π x).K}

theorem aux_lem_17490 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) (hc : AuxNs4528 Γ C) (hQ : AuxNs3765 Γ C Q) (hφ : AuxNs3672 Γ C φ) :
    AuxNs111 Γ fun π x => (Q π x).aux_decl_218 0 (φ π x) := by
  refine AuxNs111.congr ?_ fun π x => alg_hom_complex_iff_lem_5 L (Q π x) (φ π x)
  exact dl.fld_628 fun Γ' ρ a ha => pb.zero (hc.pull ρ) (hQ.pull ρ)
    (kl.sub (hc.pull ρ) (hφ.pull ρ) (kl.const (hc.pull ρ) ha))

theorem aux_lem_33023 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (aux_sym_4070 : MvpolyMatrixDetStruct2) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) (hc : AuxNs4528 Γ C) (hQ : AuxNs3765 Γ C Q) (hφ : AuxNs3672 Γ C φ) :
    AuxNs3931 Γ fun π x => (Q π x).val (φ π x) := by
  refine aux_sym_4070.graph fun Γ' ρ a ha => ?_
  have hc' := hc.pull ρ
  refine AuxNs111.congr ?_ fun π x => aux_iff_lem_1769 L _ _ _
  exact dl.or (pb.zero hc' (hQ.pull ρ) (kl.sub hc' (hφ.pull ρ) (kl.const hc' ha)))
    (dl.and (dl.not (aux_lem_17490 L dl kl pb hc' (hQ.pull ρ) (hφ.pull ρ))) (aux_sym_4070.eq ha aux_sym_4070.zero))

theorem aux_eq_lem_13504 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) (hc : AuxNs4528 Γ C) (hQ : AuxNs3765 Γ C Q) (hφ : AuxNs3672 Γ C φ) :
    AuxNs111 Γ fun π x => (Q π x).aux_sym_61 (φ π x) = 1 := by
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  refine AuxNs111.congr ?_ fun π x => iff_of_complex_lem_13 L (Q π x) (φ π x)
  refine dl.and (dl.not (kl.eq hc hφ (kl.zero hc))) (dl.and (pb.zero hc hQ hφ) ?_)
  refine kl.fld_2540 (fun π => 2 * g π + 1) hc (aux_lem_33012 tg) ?_ fun Γ' ρ f hf =>
    dl.imp (pb.zero (hc.pull ρ) (hQ.pull ρ) hf)
      (aux_lem_17490 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.div (hc.pull ρ) hf (hφ.pull ρ)))
  intro π x h
  by_cases hu : φ π x = 0
  · intro f _
    rw [hu, div_zero]
    exact aux_sym_9741 _ _
  · obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
    exact of_complex_lem_354 L _ hu (le_of_complex_lem_24 L _ hu ht (h t (htd.trans (by have := hg π x; omega))))

theorem aux_lem_22649 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) {n : Γ.P → ℤ} (hc : AuxNs4528 Γ C) (aux_sym_5630 : AuxNs5212 n) (hQ : AuxNs3765 Γ C Q) (hφ : AuxNs3672 Γ C φ) :
    AuxNs111 Γ fun π x => (Q π x).aux_decl_218 (n π) (φ π x) := by
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  refine AuxNs111.congr ?_ fun π x => aux_sym_6017 L (Q π x) (n π) (φ π x)
  refine kl.fld_628 (fun π => 2 * g π + 1) hc (aux_lem_33012 tg) ?_ fun Γ' ρ t ht =>
    dl.and (aux_eq_lem_13504 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) ht)
      (aux_lem_17490 L dl kl pb (hc.pull ρ) (hQ.pull ρ)
        (kl.div (hc.pull ρ) (hφ.pull ρ) (kl.zpow (hc.pull ρ) ht (aux_sym_5630.comp ρ.aux_sym_939))))
  rintro π x t ⟨ht, h⟩
  obtain ⟨t', htd, ht'⟩ := (fd ℂ (C π x).K).param (Q π x)
  exact ⟨t', htd.trans (by have := hg π x; omega), ht', (iff_of_complex_lem_91 L _ ht' _ _).1 ((iff_of_complex_lem_91 L _ ht _ _).2 h)⟩

theorem aux_eq_zero_lem_1841 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) (hc : AuxNs4528 Γ C) (hQ : AuxNs3765 Γ C Q) (hφ : AuxNs3672 Γ C φ) :
    AuxNs111 Γ fun π x => (Q π x).aux_sym_61 (φ π x) = 0 := by
  refine AuxNs111.congr ?_ fun π x => iff_of_complex_lem_120 (Q π x) (φ π x)
  exact dl.or (kl.eq hc hφ (kl.zero hc))
    (dl.and (aux_lem_17490 L dl kl pb hc hQ hφ) (dl.not (pb.zero hc hQ hφ)))

theorem eq_zero_of_complex_lem_50 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3) {X : ∀ π x, Frame ℂ (C π x).K} (hc : AuxNs4528 Γ C) (hX : AuxNs3672 Γ C fun π x => (X π x).x)
    (hQ : AuxNs3765 Γ C Q) : AuxNs111 Γ fun π x => (X π x).K (Q π x) = 0 := by
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  refine AuxNs111.congr ?_ fun π x => aux_iff_lem_605 L (X π x) (Q π x)
  refine kl.fld_628 (fun π => 2 * g π + 1) hc (aux_lem_33012 tg) ?_ fun Γ' ρ u hu =>
    dl.and (aux_eq_lem_13504 L dl fd kl pb (hc.pull ρ) (hQ.pull ρ) hu)
      (aux_eq_zero_lem_1841 L dl kl pb (hc.pull ρ) (hQ.pull ρ) (kl.aux_sym_1508 (hc.pull ρ) (hX.pull ρ) hu))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ (C π x).K).param (Q π x)
  have e1 := L.fld_1197 ℂ _ (X π x) (Q π x) u hu
  have e2 := L.fld_1197 ℂ _ (X π x) (Q π x) t ht
  exact ⟨t, htd.trans (by have := hg π x; omega), ht, by omega⟩

end aux_sym_5167.aux_sym_7037.AuxNs2870
