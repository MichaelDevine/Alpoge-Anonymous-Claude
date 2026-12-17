import Proofs.NumberField.NumberFieldMvpolyFinrank107
import Proofs.NumberField.NumberFieldMvpolyFinrank97

namespace aux_sym_5167.AuxNs4873

open MvPolynomial NumberField Height Module V.aux_sym_7037 AuxNs228 AuxNs3108 IntermediateField

theorem aux_lem_7885 (dual : AuxNs5782.auxDef_13547) {L : Type} [Field L] [CharZero L] {M : ℕ} (w : Fin (M + 1) → L)
    (one : w 0 = 1) : ∃ (X : AuxNs2966 M) (ι : X.K →+* L), ι ∘ X.x = w := by
  let x (i) : adjoin ℚ (Set.range w) := ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin ℚ (Set.range x) = ⊤ := lift_injective _ (by rw [lift_adjoin, lift_top, ← Set.range_comp]; rfl)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) (adjoin ℚ (Set.range w)) :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : adjoin ℚ (Set.range x))⟩
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range x)
  have := ((Set.finite_range x).subset sub).fintype
  choose T hT using fun i : Fin (Fintype.card t) => sub ((Fintype.equivFin t).symm i).2
  have basis : IsTranscendenceBasis ℚ (x ∘ T) := (funext hT : x ∘ T = _).symm ▸ ht.comp_equiv (Fintype.equivFin t).symm
  obtain ⟨D, hD⟩ := (dual _ _ _ basis).1
  exact ⟨⟨_, _, x, T, D, Subtype.ext one, top, basis, hD⟩, algebraMap _ L, rfl⟩

theorem aeval_of_mvpoly_lem_93 {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval (ι ∘ x) P = 0 ↔ aeval x P = 0 :=
  (comp_aeval_apply x ι.toIntAlgHom P).symm.congr_left.trans (map_eq_zero ι)

theorem aux_lem_27405 (dual : AuxNs5782.auxDef_13547) (all : auxDef_12534) {G G₁ G' : ℕ → ℕ} (hG : aux_sym_8606 G) (le : ∀ b, G b ≤ G₁ b)
    (hL : Lift G₁ G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_7831 : AuxNs279 G G₁) (field : numberFieldFinrankLogDef_111 G) : numberFieldFinrankRingHomDef_4 G' := by
  intro g t M N π L _ _ Y F _ _ j y hM hN ht π₀ one above gen
  obtain ⟨s, Z, a, b, aux_sym_5944, sp, free⟩ := aux_sym_7831 (g + 3) M L Y (by omega) one
  have h₁ := hL.1
  have top : G^[9] s ≤ G₁^[3] g := b.trans (h₁.aux_le_lem_6 (le_trans (by omega)
    (h₁.aux_sym_266 (h₁.aux_le_lem_2123 g) (h₁.aux_le_lem_2123 g))))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.aux_sym_582 i s
  have hn := Z.aux_le_lem_110
  have lift : ∀ P, aux_sym_388 (G^[5] s) P → aeval Y P = 0 → aeval Z.x P = 0 := fun P hP h => by
    by_contra o
    obtain ⟨H, H₀, H₁, H₂⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 Z.auxDef_4941 _ _ Z.x Z.T P rfl (aux_sym_5944.mono (up 5)) hP o
    exact free ⟨H, H₀, aux_sym_6714 (hG.up (hG.aux_le_lem_6 le_rfl) (by norm_num)) H₁, H₂ L Y sp h⟩
  obtain ⟨X, ι, hι⟩ := aux_lem_7885 dual (Z.x ∘ π) (by simp [π₀, Z.one])
  have hn' := X.aux_le_lem_110
  have down : AuxNs3351 X.x y := fun P h => by
    rw [← aeval_of_mvpoly_lem_93 j, above, ← aeval_rename]
    exact sp _ (by rwa [aeval_rename, ← hι, aeval_of_mvpoly_lem_93])
  have dep : ∀ (γ : Type) [Fintype γ] (c : γ → Fin (N + 1)), X.n < Fintype.card γ → Fintype.card γ ≤ s →
      aux_sym_6190 (G s) (X.x ∘ c) := fun γ _ c lt h => by
    obtain ⟨H, H₀, H₁, H₂⟩ := aux_sym_8186.2.2.1 Z.auxDef_4941 s _ (ι ∘ X.x ∘ c) ⟨(Fintype.card_fin _).trans_le (by omega), h,
      fun l => (congrFun hι (c l)).symm ▸ aux_sym_5944 _⟩ fun h => lt.not_ge (by
        simpa using (h.of_comp ι.toRatAlgHom).cardinalMk_le_trdeg.trans X.basis.cardinalMk_eq_trdeg.ge)
    exact ⟨H, H₀, H₁, (aeval_of_mvpoly_lem_93 ι _ H).1 H₂⟩
  rcases lt_or_ge X.n t with lt | ge
  · refine .inl fun c => ?_
    obtain ⟨H, H₀, H₁, H₂⟩ := dep _ c (by simpa using lt) (by simpa using (by omega : t ≤ s))
    exact ⟨H, H₀, aux_sym_6714 (hL.le ((hG.up (i := 1) le_rfl (by norm_num)).trans top) (by norm_num)) H₁, by
      rw [← aeval_rename] at H₂ ⊢
      exact down _ H₂⟩
  have hX : X.AuxNs32 (G s) := fun i => by
    have := dep (Option (Fin X.n)) (fun o => o.elim i X.T) (by simp) (by simpa using (by omega : X.n + 1 ≤ s))
    unfold aux_sym_9536
    convert this using 2 with o
    cases o <;> rfl
  have hb : G (G s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.aux_le_lem_6 (h₁.aux_sym_266
    (((hG.up (i := 1) le_rfl (by norm_num)).trans top).trans (h₁.aux_sym_3857 le_rfl (Nat.le_add_right _ _)))
      ((Nat.le_add_left _ _).trans (h₁.aux_sym_582 3 _))))) (by norm_num)
  refine .inr (((field (G s) N X (le_trans (by omega) (up 1)) hX (fun _ => all N X (gen Z.K Z.x sp
    (fun P hP => lift P (aux_sym_6714 (le_trans (by omega) (up 5)) hP)) X ι hι ge)) F y down).resolve_left ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (aux_le_lem_9288 F))))
  rintro ⟨H, H₀, H₁, H₂⟩
  have zero := lift (rename (π ∘ X.T) H) (aux_sym_10023 (aux_sym_6714 (hG.up (i := 2) le_rfl (by norm_num)) H₁) _)
    (by rwa [aeval_rename, ← Function.comp_assoc, ← above, Function.comp_assoc, aeval_of_mvpoly_lem_93])
  rw [aeval_rename, ← Function.comp_assoc, ← hι, Function.comp_assoc, aeval_of_mvpoly_lem_93] at zero
  exact H₀ ((X.basis.1.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H zero)

end aux_sym_5167.AuxNs4873
