import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs6907

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem aux_le_lem {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem aux_lem_29337 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) : M.AuxStruct4 (S.aux_sym_2786 β) = M.AuxStruct4 β := by
  ext a
  simp only [AuxStruct121.AuxStruct4, AuxStruct121.Over, S.aux_sym_5386]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem aux_iff_lem_1779 {S : AuxNs5357 L} {β : S.aux_sym_10325} : β ∈ S.aux_decl_114 ↔ S.aux_sym_2786 β ≠ β := by
  simp [AuxNs5357.aux_decl_114]

theorem aux_sym_1375 {S : AuxNs5357 L} {β : S.aux_sym_10325} : S.aux_sym_2786 β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114 := by
  rw [aux_iff_lem_1779, aux_iff_lem_1779, S.aux_sym_5386, ne_comm]

theorem alg_hom_eq_lem_71 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, aux_lem_474 V h0, one_div, ← map_inv₀]
  exact hV _

theorem aux_lem_17129 [AuxNs699 Ω F] (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) {t : Ω} (hB : AuxNs311 L t) {X : Frame Ω F} {b : aux_sym_3292 L t}
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (pre : AuxNs4937 b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.AuxStruct4 β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : aux_sym_9762 Ω F, y.R = V ∧ M.sp y = β) := by
  rcases aux_sym_9623 (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.aux_sym_5632.fld_2430 Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((aux_sym_3262.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem aux_eq_lem_955 [AuxNs699 Ω F] (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) {t : Ω} (hB : AuxNs311 L t) {X : Frame Ω F} {b : aux_sym_3292 L t}
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (pre : AuxNs4937 b.1 M) {n : ℕ} {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G)
    (aux_sym_6598 : aux_sym_2075 M G = n • X.K) {V : ValuationSubring F} {β : S.aux_sym_10325}
    (hc : V = ⊤ ∨ ∃ y : aux_sym_9762 Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, h_step_13652, -⟩ := (aux_sym_3262.aux_sym_10060 L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have aux_sym_8036 : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((aux_lem_474 _ aux_sym_8036).2 (ValuationSubring.mem_top _)) ((aux_lem_474 _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have aux_sym_5406 := ((aux_sym_3262.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (aux_sym_3262.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (aux_sym_3262.one L Ω F t hB X b S M pre _ aux_sym_5406.1).1 y (M.sp y) (.inl rfl)
    rw [aux_sym_6598] at h1
    rw [aux_sym_5406.2.1, h_step_13652] at h2
    have e : y.aux_sym_61 (G (M.sp y)) = y.aux_sym_61 ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((aux_iff_lem_1184 k.aux_sym_5632 y aux_sym_8036).2 (.inr e.ge)) ((aux_iff_lem_1184 k.aux_sym_5632 y (hG.ne _)).2 (.inr e.le))

theorem mem_of_valuation_nnreal_lem_2 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {P : Finset S.aux_sym_10325}
    (hP : AuxStruct266 X b M P) {V : ValuationSubring F} {β : S.aux_sym_10325} (hO : ∀ a ∈ M.AuxStruct4 β, a ∈ V) (β' : S.aux_sym_10325)
    (hβ' : β' = β ∨ β' = S.aux_sym_2786 β) : aux_sym_4166 M P β' ∈ V := by
  unfold aux_sym_4166
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← aux_lem_29337]; exact (hP.model.par _).1
  · exact V.one_mem

theorem eq_of_valuation_alg_hom_lem_8 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {P : Finset S.aux_sym_10325}
    (hP : AuxStruct266 X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.aux_sym_10325}
    (hO : ∀ a ∈ M.AuxStruct4 β, a ∈ V) : V.valuation (aux_sym_4166 M P β) = 1 := by
  unfold aux_sym_4166
  split_ifs with h
  · have hn : β ∈ S.aux_decl_114 := by
      rcases h with h | h
      · exact hP.sub h
      · exact aux_sym_1375.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.aux_sym_2786 β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← aux_lem_29337]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.aux_sym_2786 β)) := by rw [e, alg_hom_eq_lem_71 hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem aux_eq_lem_1633 [AuxNs699 Ω F] (k : AuxStruct41) {t : Ω} (hB : AuxNs311 L t) {X : Frame Ω F} {b : aux_sym_3292 L t} {S : AuxNs5357 L}
    {M : AuxStruct121 Ω F S} (pre : AuxNs4937 b.1 M) (V : ValuationSubring F) (β : S.aux_sym_10325) :
    V.valuation (M.gen X (S.aux_sym_2786 β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.aux_decl_114
  · rw [(k.model.fld_450 L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [aux_iff_lem_1779, not_not] at hn
    rw [hn]

theorem aux_lem_11306 [AuxNs699 Ω F] (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) {t : Ω} (hB : AuxNs311 L t) {E : Ext Ω F ρ r} {b : aux_sym_3292 L t}
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {P : Finset S.aux_sym_10325} (hP : AuxStruct266 E.X b.1 M P) {io : S.aux_sym_10325 → Fin ρ}
    {f : Fin ρ → F} {lam : S.aux_sym_10325 → Fin ρ → F} (hF : AuxNs100 E M P io f lam) {V : ValuationSubring F} {β : S.aux_sym_10325}
    (hc : V = ⊤ ∨ ∃ y : aux_sym_9762 Ω F, y.R = V ∧ M.sp y = β) (β' : S.aux_sym_10325) (hβ' : β' = β ∨ β' = S.aux_sym_2786 β)
    (j : Fin ρ) : aux_sym_4166 M P β' / M.gen E.X β' * (lam β' j - E.aux_sym_260 V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.aux_sym_5386 _).symm
    have h1 : (E.aux_sym_260 y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.aux_sym_5632.aux_sym_1768 Ω F y _).2 (hF.reg β' y hO j)
    have h2 : aux_sym_4166 M P β' ∈ y.R := by
      unfold aux_sym_4166
      split_ifs
      · exact (((aux_sym_3262.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : aux_sym_4166 M P β' / M.gen E.X β' * (lam β' j - E.aux_sym_260 y.R j) =
        aux_sym_4166 M P β' * -((E.aux_sym_260 y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem aux_decl_282 [AuxNs699 Ω F] (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) (h_step_51528 : AuxNs2266) {t : Ω} (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F)
    {E : Ext Ω F ρ r} (hcan : AuxNs5102 L t E.X E.l E.k) {b : aux_sym_3292 L t} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}
    {P : Finset S.aux_sym_10325} (hP : AuxStruct266 E.X b.1 M P) {io : S.aux_sym_10325 → Fin ρ} {f : Fin ρ → F} {lam : S.aux_sym_10325 → Fin ρ → F}
    {n : ℕ} {G : S.aux_sym_10325 → F} {τ : Ω} {d : Finset (AuxNs5020 Ω F ρ)} (hF : AuxNs100 E M P io f lam)
    (hG : aux_sym_6058 E.X M n G) (h_step_53770 : AuxNs6888 E.X M P τ lam G d) : aux_sym_7570 E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (aux_sym_4847 d : Set (Fin ρ → Ω)) := by rw [h_step_53770.aux_sym_8325.2]; exact Set.mem_insert _ _
      simpa [aux_sym_4847] using this
    exact ⟨i, hi, by rw [h_step_53770.aux_sym_8325.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, h_step_53770.aux_sym_8325.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := aux_lem_17129 (X := E.X) k aux_sym_3262 hB pre V hV
  have aux_sym_10045 : aux_sym_6786 d V = V.valuation (G β) := h_step_53770.size β V hO
  have h_step_8070 := h_step_51528 L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_step_8070
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left h_step_8070
  have h_step_22868 : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact aux_eq_lem_955 k aux_sym_3262 hB pre hG.aux_sym_1281 hG.aux_sym_6598 hc
  have h_step_26873 := h_step_53770.span β V hO
  have h_step_6662 : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {aux_sym_10943 E.X M P lam β, aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)})) := fun i hi => by
    rw [← h_step_26873]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := eq_of_valuation_alg_hom_lem_8 hP hV hO
  have hxo : V.valuation (aux_sym_4166 M P (S.aux_sym_2786 β)) ≤ 1 := (V.valuation_le_one_iff _).2 (mem_of_valuation_nnreal_lem_2 hP hO _ (.inr rfl))
  have h_step_46016 := aux_eq_lem_1633 (X := E.X) k hB pre V β
  have hsg : aux_sym_178 d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine aux_le_lem (LinearMap.snd F _ F) _ ?_ (h_step_6662 i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [aux_sym_10943, hx1]
        · simp only [aux_sym_10943, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [h_step_46016, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • aux_sym_10943 E.X M P lam β ∈ aux_sym_5846 (aux_sym_7356 d) V := by
        rw [h_step_26873]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := aux_le_lem (LinearMap.snd F _ F) (aux_sym_178 d V) ?_ hu
      · simpa [aux_sym_10943, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_10045, h_step_22868, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, h_step_22868, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [aux_sym_10045]
    let φ : aux_sym_5458 F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.aux_sym_260 V j • LinearMap.snd F _ F
    have hφ : ∀ g : aux_sym_5458 F ρ, φ g = g.1 j - g.2 * E.aux_sym_260 V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine aux_le_lem φ _ ?_ (h_step_6662 i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.aux_sym_2786 β) → V.valuation ((G β • aux_sym_10943 E.X M P lam β').1 j -
          (G β • aux_sym_10943 E.X M P lam β').2 * E.aux_sym_260 V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • aux_sym_10943 E.X M P lam β').1 j - (G β • aux_sym_10943 E.X M P lam β').2 * E.aux_sym_260 V j =
            G β * (aux_sym_4166 M P β' / M.gen E.X β' * (lam β' j - E.aux_sym_260 V j)) := by
          simp only [aux_sym_10943, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (aux_lem_11306 k aux_sym_3262 hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end AuxNs6907

theorem aux_sym_5759 : auxDef_8741 := by
  intro k aux_sym_3262 h_step_51528 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL h_step_53770
  exact AuxNs6907.aux_decl_282 k aux_sym_3262 h_step_51528 hB hg hE.can hP hF hG h_step_53770

end aux_sym_5167.AuxNs6225.AuxNs18
