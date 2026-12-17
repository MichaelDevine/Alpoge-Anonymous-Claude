import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_3728

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
  {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}

theorem aux_sym_7738 (k : AuxStruct41) (i : S.ι) : Nonempty (aux_sym_9762 L (S.K i)) := by
  have := k.aux_sym_5632.fld_2430 L (S.K i)
  infer_instance

theorem aux_eq_lem_5464 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have aux_sym_8036 : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ aux_sym_8036).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem aux_eq_zero_lem_1437 (k : AuxStruct41) {β : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.AuxStruct4 β)
    (h2 : a⁻¹ ∈ M.AuxStruct4 β) (x : aux_sym_9762 Ω F) (hx : M.Over x β) : x.aux_sym_61 a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.aux_iff_lem_967 ha] at e1
  rw [x.aux_iff_lem_967 (inv_ne_zero ha), x.aux_eq_lem_15486 k.aux_sym_5632.aux_sym_7194 ha] at e2
  omega

theorem aux_mem_lem_20 (k : AuxStruct41) {β : S.aux_sym_10325} {a a' : F} (ha : a ∈ M.AuxStruct4 β) (ha' : a' ∈ M.AuxStruct4 β) :
    a * a' ∈ M.AuxStruct4 β :=
  (M.ring k.aux_sym_5632 β).mul_mem ha ha'

theorem aux_mem_lem_2540 {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (β : S.aux_sym_10325) :
    G β / G (S.aux_sym_2786 β) ∈ M.AuxStruct4 β := by
  have h := hG.aux_sym_2786 (S.aux_sym_2786 β)
  rwa [S.aux_sym_5386, M.aux_lem_29337] at h

theorem aux_mem_lem_25 (k : AuxStruct41) {β : S.aux_sym_10325} {a : F} (h1 : a ∈ M.AuxStruct4 β) (h2 : a⁻¹ ∈ M.AuxStruct4 β)
    (n : ℤ) : a ^ n ∈ M.AuxStruct4 β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.aux_mem_lem_1924 k.aux_sym_5632 β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.aux_mem_lem_1924 k.aux_sym_5632 β h2 m

theorem aux_lem_10484 (k : AuxStruct41) {t : Ω} (ht : AuxNs311 L t) {b : aux_sym_3292 L t} (X : Frame Ω F)
    (hM : AuxNs4937 b.1 M) (hR : AuxNs934) {γ : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.AuxStruct4 γ)
    (h2 : a⁻¹ ∈ M.AuxStruct4 γ) : M.aux_sym_120 Ω γ a = 0 := by
  have hV := k.aux_decl_222 ht hM
  have aux_sym_6589 : M.v γ.1 a = 1 := aux_eq_lem_5464 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have h_step_23599 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.aux_sym_2057 γ.1 a h1.2.1).mp h0
    rw [aux_sym_6589] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a aux_sym_6589] at g2
  rw [hV.aux_sym_7887 γ a 1 (by rw [one_smul]; exact aux_sym_6589), one_smul]
  rw [γ.2.aux_iff_lem_967 h_step_23599] at g1
  rw [γ.2.aux_iff_lem_967 (inv_ne_zero h_step_23599), γ.2.aux_eq_lem_15486 k.aux_sym_5632.aux_sym_7194 h_step_23599] at g2
  omega

theorem aux_eq_lem_5214 (k : AuxStruct41) {t : Ω} (ht : AuxNs311 L t) {b : aux_sym_3292 L t} (hM : AuxNs4937 b.1 M)
    (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) (n : ℤ) : M.aux_sym_120 Ω β (a ^ n) = n * M.aux_sym_120 Ω β a := by
  have hV := k.aux_decl_222 ht hM
  have h1 : M.aux_sym_120 Ω β (1 : F) = 0 := by simpa using hV.aux_sym_5399 β 1 one_ne_zero
  have aux_sym_5406 : ∀ m : ℕ, M.aux_sym_120 Ω β (a ^ m) = m * M.aux_sym_120 Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.aux_sym_7718 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, aux_sym_5406]
  · have h := hV.aux_sym_7718 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, aux_sym_5406] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end aux_sym_3728

theorem aux_sym_3728 : auxDef_1483 := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.aux_decl_222 ht hM
  have hC := k.aux_sym_5632
  have hd : ∀ G, AuxStruct59 M G → ∀ x, aux_sym_2075 M G x = -x.aux_sym_61 (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.aux_sym_9276 x)
  have aux_sym_6589 : ∀ G, AuxStruct59 M G → ∀ i (P : aux_sym_9762 L (S.K i)),
      auxDef_3210 M G i P = -M.aux_sym_120 Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, AuxStruct59 M G → ∀ i (P : aux_sym_9762 L (S.K i)), nnrealISupDef M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : AuxStruct59 M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.fld_2726 Ω F f hf⟩
      show f / f ∈ M.AuxStruct4 β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, aux_sym_171 hC.fld_2726 hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.aux_sym_2057 i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : auxDef_3210 M (fun _ => f) i =
          -aux_decl_448 L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [aux_sym_6589 _ hG i P, Finsupp.neg_apply, aux_sym_171 hC.fld_2726 hg]
        rfl
      unfold auxDef_3817
      rw [e, AuxNs84.aux_eq_lem_6122, hC.fld_2902 L (S.K i) _ hg, neg_zero]
  · have h_step_49339 : AuxStruct59 M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.aux_sym_2786 β) ^ n / G β ^ n ∈ M.AuxStruct4 β
        rw [← div_zpow]
        exact aux_sym_3728.aux_mem_lem_25 k (hG.aux_sym_2786 β) (by rw [inv_div]; exact aux_sym_3728.aux_mem_lem_2540 hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.aux_sym_61 (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.aux_sym_61 (G (M.sp x) ^ n) = 0
        rw [x.aux_eq_lem_11419 hC.aux_sym_7194 (hG.ne _), h0, mul_zero]
    refine ⟨h_step_49339, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_step_49339, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.aux_sym_61 (G (M.sp x) ^ n) = _
      rw [x.aux_eq_lem_11419 hC.aux_sym_7194 (hG.ne _)]
      ring
    · obtain ⟨P⟩ := aux_sym_3728.aux_sym_7738 k i
      have e : auxDef_3210 M (G ^ n) i = n • auxDef_3210 M G i := by
        ext Q
        rw [aux_sym_6589 _ h_step_49339, Finsupp.smul_apply, aux_sym_6589 _ hG, smul_eq_mul]
        show -M.aux_sym_120 Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [aux_sym_3728.aux_eq_lem_5214 k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold auxDef_3817; rw [e, AuxNs84.aux_lem_9692], ?_⟩
      rw [hs _ h_step_49339 i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have h_step_35702 : AuxStruct59 M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.aux_sym_2786 β) * G' (S.aux_sym_2786 β) / (G β * G' β) ∈ M.AuxStruct4 β
        rw [mul_div_mul_comm]
        exact aux_sym_3728.aux_mem_lem_20 k (hG.aux_sym_2786 β) (hG'.aux_sym_2786 β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.aux_sym_61 (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.aux_sym_61 (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.aux_sym_7194 Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨h_step_35702, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_step_35702, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.aux_sym_61 (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.aux_sym_7194 Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := aux_sym_3728.aux_sym_7738 k i
      have e : auxDef_3210 M (G * G') i = auxDef_3210 M G i + auxDef_3210 M G' i := by
        ext Q
        rw [aux_sym_6589 _ h_step_35702, Finsupp.add_apply, aux_sym_6589 _ hG, aux_sym_6589 _ hG']
        show -M.aux_sym_120 Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.aux_sym_7718 _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold auxDef_3817; rw [e, AuxNs84.aux_lem_25787], ?_⟩
      rw [hs _ h_step_35702 i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.AuxStruct4 β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, aux_sym_3728.aux_eq_lem_5464 (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have h_step_26621 : ∀ x : aux_sym_9762 Ω F, x.aux_sym_61 (G' (M.sp x)) = x.aux_sym_61 (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.aux_sym_7194 Ω F x _ _ (hG.ne _) (hu0 _),
        aux_sym_3728.aux_eq_zero_lem_1437 k (hu0 _) (hu _).2.1 (hu1 _) x (M.aux_sym_9276 x), add_zero]
    have h_step_36339 : AuxStruct59 M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.aux_sym_2786 β) / G (S.aux_sym_2786 β) ∈ M.AuxStruct4 β := by
          have := (hu (S.aux_sym_2786 β)).2.1
          rwa [M.aux_lem_29337] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.aux_sym_2786 β)
        have e : G' (S.aux_sym_2786 β) / G' β =
            G (S.aux_sym_2786 β) / G β * (G' (S.aux_sym_2786 β) / G (S.aux_sym_2786 β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact aux_sym_3728.aux_mem_lem_20 k (aux_sym_3728.aux_mem_lem_20 k (hG.aux_sym_2786 β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [h_step_26621]
        exact hG.fin
    refine ⟨h_step_36339, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ h_step_36339, hd _ hG, h_step_26621]
    · funext i
      ext P
      rw [aux_sym_6589 _ h_step_36339, aux_sym_6589 _ hG, hsplit ⟨i, P⟩, hV.aux_sym_7718 _ _ _ (hG.ne _) (hu0 _),
        aux_sym_3728.aux_lem_10484 k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := aux_sym_3728.aux_sym_7738 k i
      rw [hs _ h_step_36339 i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.AuxStruct4 β) ↔ ∀ β, φ / G β ∈ M.AuxStruct4 β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact aux_sym_3728.aux_mem_lem_20 k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact aux_sym_3728.aux_mem_lem_20 k (h β) (hu β).2.2

end aux_sym_5167.AuxNs6225.AuxNs36
