module

public import Proofs.Galois.GaloisNumberFieldAlgHom29
public import Proofs.Measure.MeasureGaloisNumberField100
public import Proofs.Galois.GaloisNumberFieldAlgHomLt2
public import Proofs.Galois.GaloisNumberFieldAlgHom8
public import Proofs.Galois.GaloisNumberFieldAlgHom11

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs4043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316 aux_sym_9833.Field.AuxNs6046

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_13352 {w : AuxNs1686 L} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (j : ℕ) (hj : j < G.N) : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065 :=
  { G with
    R := G.aux_sym_491 j
    aux_sym_491 := fun i => if i = j then G.R else G.aux_sym_491 i
    aux_sym_4795 := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := aux_sym_1069.aux_lem_17925 G.aux_sym_4795
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, aux_sym_403⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, aux_sym_403⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have h_step_1603 : i = J := Fin.ext hi
        simp [hi, h_step_1603]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have h_step_1603 : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, h_step_1603] }

theorem of_alg_hom_lem_91 {w : AuxNs1686 L} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065} {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {p₀ : aux_sym_360 L}
    {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) (j : ℕ) (hj : j < G.N) :
    AlgHomLogCardStruct w (auxDef_13352 G j hj) c sc g p₀ aux_sym_5829 :=
  ⟨hF.aux_sym_7415, hF.fld_14, hF.fld_2202, hF.fld_2985, hF.card_le, hF.fld_2973, hF.fld_1346, hF.aux_sym_1041, hF.aux_sym_7128, hF.size_le⟩

theorem dist_eq_zero_of_alg_hom_lem {c₀ : ℕ} {w : AuxNs1686 L} {cp : FinsetStruct w.toExt} {p₀ : aux_sym_360 L} {S : AuxNs2966 w.toAuxStruct6 cp p₀}
    (hR : numberFieldAlgHomZmodDef c₀ w S) {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065} {m : ℕ}
    {C : AuxNs6553 g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : AlgHomLogCardStruct w G c₀ sc g p₀ aux_sym_5829) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.AuxNs6522 sc (algHomNnrealOptionDef G C k) (G.optionDef_64 G.aux_sym_7269 k (w.algHomDef_175 1 (G.X k))) x →
        w.AuxNs6522 sc (algHomNnrealOptionDef G C k) (G.optionDef_64 G.aux_sym_7269 k (G.aux_sym_7269 k)) x' →
        dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.AuxNs6522 sc (algHomNnrealOptionDef G C k) (G.optionDef_64 (auxDef_1562 w G c' G.R) k (w.algHomDef_175 1 (G.X k))) x →
        w.AuxNs6522 sc (algHomNnrealOptionDef G C k) (G.optionDef_64 (auxDef_1562 w G c' G.R) k ((auxDef_1562 w G c' G.R) k)) x' →
        dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have aux_sym_2971 : G.n - G.optionDef_5 k none = G.n - 1 - k + 1 := by simp only [AuxNs6046.optionDef_5]; omega
  have h_step_38518 : G.n - G.optionDef_5 k (some (.inr aux_sym_3336)) = G.n - 1 - k := by simp only [AuxNs6046.optionDef_5, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.fld_14]
  have h_step_44540 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.fld_2985
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.optionDef_5 k none) (aux_sym_5829 (G.n - 1 - k))).f i =
        (C.S (G.n - G.optionDef_5 k (some (.inr aux_sym_3336))) (aux_sym_5829 (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [aux_sym_2971, h_step_38518, C.aux_sym_2959 _ hr i, if_pos ⟨h1, h2⟩]
  have aux_sym_5848 : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.optionDef_5 k none) (aux_sym_5829 (G.n - 1 - k))).f i =
        (C.S (G.n - G.optionDef_5 k (some (.inr aux_sym_3336))) (aux_sym_5829 (G.n - 1 - k))).f i := by
    intro i h
    rw [aux_sym_2971, h_step_38518, C.aux_sym_2959 _ hr i, if_neg (by omega), add_zero]
  have h_step_3053 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.aux_sym_6851 _ hr
  have h_step_12431 : ∀ τ', τ' ≠ aux_sym_5829 (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.optionDef_5 k none) τ').f i = (C.S (G.n - G.optionDef_5 k (some (.inr aux_sym_3336))) τ').f i := by
    intro τ' hτ' i
    rw [aux_sym_2971, h_step_38518, C.fld_2627 _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.optionDef_5 k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.aux_sym_1246 _ _ _).trans hm
  have h_step_49950 : p₀.1.ι (aux_sym_5829 (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_step_54353 : ∀ Y : aux_sym_1797 → 𝓞 L, aux_sym_297 (fun o => w.algHomDef_175 1 (G.X k) o ≠ w.algHomDef_175 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [aux_sym_1069.aux_eq_zero_lem_86 fun o h => h (by simp)]
    linarith [sc.aux_sym_3445]
  have h_step_7013 : Loc (w.algHomDef_175 1 (G.X k)) :=
    (AuxNs4789.aux_lem_2022 G hk).1.comp (fun t => aux_sym_1850 (w.aux_decl_33 1) t.1)
  have h_step_4223 := AuxNs4789.aux_lem_2022 G hk
  have h_step_48926 : p₀.1.ι (aux_sym_5829 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : aux_sym_5829 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (aux_sym_5829 (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (aux_sym_7243 p₀.1.P) (p₀.1.P : ℕ), hF.fld_14]
    exact dvd_pow_self _ (by have := G.aux_sym_5529; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have h_step_17507 : ∀ v : aux_sym_1797 → 𝓞 L,
        G.optionDef_64 G.aux_sym_7269 k v = fun α => α.elim v fun γ => w.algHomDef_175 1 (AuxNs4789.auxDef_832 G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (AuxNs4789.aux_eq_lem_15629 G hk (.inl a)).symm
      · exact (AuxNs4789.aux_eq_lem_15629 G hk (.inr j)).symm
    have h_step_37464 : Loc (G.aux_sym_7269 k) := by
      rw [← G.aux_eq_lem_1288 hk.le]
      exact (G.aux_lem_26744 hk.le).1.comp (aux_sym_1850 (w.aux_decl_33 1))
    have h_step_32799 : aux_sym_297 (fun o => G.aux_sym_7269 k o ≠ w.algHomDef_175 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.algHomDef_175 1 (AuxNs4789.auxDef_832 G k (.inr aux_sym_3336)) o) ≤ sc.τ / 4 := by
      have e : w.algHomDef_175 1 (AuxNs4789.auxDef_832 G k (.inr aux_sym_3336)) = G.aux_sym_7269 (k + 1) := by
        show (fun ω => aux_sym_1850 (w.aux_decl_33 1) (AuxNs4789.auxDef_832 G k (.inr aux_sym_3336) ω)) = _
        rw [AuxNs4789.aux_eq_lem_15629 G hk]
        simp only [AuxNs4789.aux_sym_204, Sum.elim_inr, hj0, add_zero, AuxNs6046.auxDef_4538]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.aux_le_lem_6784 hk).trans (AuxNs1233.card_le_lem_49 hF)
    rw [h_step_17507] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.aux_sym_7415 h_step_44540 (Fin k) (Fin (G.n - k)) aux_sym_3336 hcard (aux_sym_5829 (G.n - 1 - k))
      (fun i => C.S (G.n - G.optionDef_5 k i.1) i.2) (fun _ _ => C.aux_sym_5963 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 aux_sym_5848 h_step_3053 h_step_12431
      (G.aux_sym_10933 k) (AuxNs4789.auxDef_7395 G k) (AuxNs4789.auxDef_12692 G k) (G.X k) (AuxNs4789.low G k) (AuxNs4789.high G k)
      (AuxNs1233.exp_card_le_lem_4 hF k) (AuxNs1233.exp_card_le_lem_5 hF k) h_step_4223
      (AuxNs4789.auxDef_6721 G k) (AuxNs4789.auxDef_832 G k) (AuxNs4789.aux_lem_26109 G hk) (AuxNs4789.aux_lem_16670 G hk)
      (AuxNs4789.aux_lem_26070 G hk) (fun γ => ⟨AuxNs1233.aux_le_lem_9304 hF hk γ, AuxNs1233.log_card_le_lem_100 hF hk γ⟩)
      (fun P hP => AuxNs1233.alg_hom_zmod_exists_lem_6 hF hk hP) (AuxNs1233.aux_le_lem_10539 hF hk aux_sym_3336 hj0) (AuxNs1233.log_card_le_lem_68 hF k)
      0 ((G.s : ℕ) : 𝓞 L) h_step_49950 h_step_48926 (AuxNs1233.number_field_log_le_lem hF) (AuxNs1233.number_field_log_le_lem_2 hF hk)
      (w.algHomDef_175 1 (G.X k)) (G.aux_sym_7269 k) h_step_7013 h_step_37464 (h_step_54353 _) h_step_32799 x x' hx hx'
  · have vS : ∀ v : aux_sym_1797 → 𝓞 L, G.optionDef_64 (auxDef_1562 w G c' G.R) k v =
        fun α => α.elim v fun γ => w.algHomDef_175 1 (AuxNs4789.auxDef_13575 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (AuxNs4789.aux_eq_lem_15391 G hc' hk (.inl a)).symm
      · exact (AuxNs4789.aux_eq_lem_15391 G hc' hk (.inr j)).symm
    have aux_sym_5370 : auxDef_1562 w G c' G.R k = G.small (G.aux_sym_6888 c') k := by
      simp only [auxDef_1562, if_neg (show k ≠ G.n by omega)]
      rfl
    have h_step_44607 : Loc (G.small (G.aux_sym_6888 c') k) := by
      rw [← G.aux_eq_lem_9434 hc' hk]
      exact (G.aux_lem_4717 hc' hk).1.comp (aux_sym_1850 (w.aux_decl_33 1))
    have h_step_53680 : p₀.1.ι (aux_sym_5829 (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.fld_2202 k hk
      · rw [smul_mul', map_mul, hF.fld_2202 k hk, zero_mul]
    have h_step_33278 : aux_sym_297 (fun o => G.small (G.aux_sym_6888 c') k o ≠ w.algHomDef_175 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.algHomDef_175 1 (AuxNs4789.auxDef_13575 G c' k (.inr aux_sym_3336)) o) ≤
        sc.τ / 4 := by
      have e : w.algHomDef_175 1 (AuxNs4789.auxDef_13575 G c' k (.inr aux_sym_3336)) = G.auxDef_2327 c' k (k + 1) := by
        show (fun ω => aux_sym_1850 (w.aux_decl_33 1) (AuxNs4789.auxDef_13575 G c' k (.inr aux_sym_3336) ω)) = _
        rw [AuxNs4789.aux_eq_lem_15391 G hc' hk]
        simp only [AuxNs4789.aux_sym_204, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (AuxNs325.aux_le_lem_3747 fun o h => ?_) ((G.aux_le_lem_5651 hc' hk).trans (AuxNs1233.aux_le_lem_8017 hF))
      by_cases h1 : k + 1 < G.n
      · simp only [AuxNs6046.auxDef_2327, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [AuxNs6046.auxDef_2327,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.aux_sym_6888 c') (k + 1) o = (c' : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (G.R o) := by
          simp only [AuxNs6046.small, show G.n - (k + 1) = 0 by omega, AuxNs6046.auxDef_10113, AuxNs6046.aux_sym_6888]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [aux_sym_5370] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.aux_sym_7415 h_step_44540 (Fin k) (Fin (G.n - k)) aux_sym_3336 hcard (aux_sym_5829 (G.n - 1 - k))
      (fun i => C.S (G.n - G.optionDef_5 k i.1) i.2) (fun _ _ => C.aux_sym_5963 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 aux_sym_5848 h_step_3053 h_step_12431
      (G.aux_sym_10933 k) (AuxNs4789.auxDef_7395 G k) (AuxNs4789.auxDef_12692 G k) (G.X k) (AuxNs4789.low G k) (AuxNs4789.high G k)
      (AuxNs1233.exp_card_le_lem_4 hF k) (AuxNs1233.exp_card_le_lem_5 hF k) h_step_4223
      (AuxNs4789.auxDef_11316 G k) (AuxNs4789.auxDef_13575 G c' k) (AuxNs4789.aux_lem_6838 G hc' hk)
      (AuxNs4789.aux_lem_33543 G c' hk) (AuxNs4789.aux_lem_15486 G c' hk)
      (fun γ => ⟨AuxNs1233.aux_le_lem_10299 hF hk γ, AuxNs1233.log_card_le_lem_35 hF hk γ⟩)
      (fun P hP => AuxNs1233.alg_hom_zmod_exists_lem_5 hF hc' hk hP) (AuxNs1233.aux_le_lem_5429 hF hk aux_sym_3336 hj0) (AuxNs1233.log_card_le_lem_68 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) h_step_49950 h_step_53680 (AuxNs1233.number_field_log_le_lem hF)
      (AuxNs1233.number_field_log_le_lem_3 hF hk hc')
      (w.algHomDef_175 1 (G.X k)) (G.small (G.aux_sym_6888 c') k) h_step_7013 h_step_44607 (h_step_54353 _) h_step_33278 x x' hx hx'

theorem alg_hom_dist_eq_zero_lem_2 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p₀ : aux_sym_360 L)
    (S : AuxNs2966 w.toAuxStruct6 cp p₀) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (m : ℕ)
    (C : AuxNs6553 g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (aux_sym_2847 : ℕ) (B : ℝ) (ℛ : AuxNs205 w sc aux_sym_2847 B),
    1 ≤ m → m ≤ sc.n → numberFieldAlgHomZmodDef c₀ w S → AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829 →
    (∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r)) →
    (∀ k < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 G.aux_sym_7269 k (w.algHomDef_175 1 (G.X k))) x →
        w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 G.aux_sym_7269 k (G.aux_sym_7269 k)) x' →
        dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 (auxDef_1562 w G c' aux_sym_9292) k (w.algHomDef_175 1 (G.X k))) x →
        w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 (auxDef_1562 w G c' aux_sym_9292) k ((auxDef_1562 w G c' aux_sym_9292) k)) x' →
        dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g aux_sym_5829 G m C aux_sym_2847 B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (AuxStruct286.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(dist_eq_zero_of_alg_hom_lem hR (sc := AuxStruct286.depth sc m) (C := C) hF hdn hk).1, fun aux_sym_9292 h_step_37551 c' hc' x x' hx hx' => ?_⟩
  rcases h_step_37551 with rfl | ⟨j, hj, rfl⟩
  · exact (dist_eq_zero_of_alg_hom_lem hR (sc := AuxStruct286.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have aux_sym_8859 : ∀ α, (auxDef_13352 G j hj).optionDef_5 k α = G.optionDef_5 k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : algHomNnrealOptionDef (auxDef_13352 G j hj) C k = algHomNnrealOptionDef G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.aux_sym_8338 ((auxDef_13352 G j hj).n - (auxDef_13352 G j hj).optionDef_5 k α) τ = C.aux_sym_8338 (G.n - G.optionDef_5 k α) τ
           rw [aux_sym_8859]; rfl)
    have aux_sym_5370 : ∀ t i, (auxDef_13352 G j hj).auxDef_10113 t i = G.auxDef_10113 t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [AuxNs6046.auxDef_10113, AuxNs6046.auxDef_10113, ih]; rfl
    have e2 : auxDef_1562 w (auxDef_13352 G j hj) c' (auxDef_13352 G j hj).R = auxDef_1562 w G c' (G.aux_sym_491 j) := by
      funext i
      show (if i = G.n then w.algHomDef_175 1 (G.aux_sym_491 j) else (auxDef_13352 G j hj).auxDef_10113 (auxDef_9061 w c' (G.aux_sym_491 j)) (G.n - i)) =
        (if i = G.n then w.algHomDef_175 1 (G.aux_sym_491 j) else G.auxDef_10113 (auxDef_9061 w c' (G.aux_sym_491 j)) (G.n - i))
      rw [aux_sym_5370]
    have aux_sym_7858 : (auxDef_13352 G j hj).X k = G.X k := rfl
    have aux_sym_755 : ∀ v x, (auxDef_13352 G j hj).optionDef_64 v k x = G.optionDef_64 v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (dist_eq_zero_of_alg_hom_lem hR (sc := AuxStruct286.depth sc m) (G := auxDef_13352 G j hj) (C := C) (of_alg_hom_lem_91 hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← aux_sym_7858, ← aux_sym_755, ← e1] at hx
    rw [← e2, ← aux_sym_755, ← e1] at hx'
    exact h x x' hx hx'

end aux_sym_10207.AuxNs316.AuxNs4043
