module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureGaloisNumberField22
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero45
public import Proofs.Galois.GaloisNumberFieldFinrankLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs181
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem of_nnreal_lem_328 {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : AuxNs5949 n b) (hn : n ≤ n') : AuxNs5949 n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem card_le_lem_250 : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.finrank_card_eq_lem, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem card_le_lem_92 {sc : AuxStruct286} {c : ℕ} {B : ℝ} {m : ℕ} {a : aux_sym_4209 L} (hc : 1 ≤ c)
    (ha : AuxNs5212 w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, hW⟩, h_step_8035⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW
  have hT := sc.aux_sym_5686
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_8035.2.2
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have hcc : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have hβ : sc.T ≤ g.β := h_step_13241.trans h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_9572
  have h_step_46761 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_step_45884 (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := h_step_46761.trans h_step_38957
  have h_step_54627 : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ h_step_54627]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ h_step_45916.ne'
  have h_step_31128 := sc.aux_sym_3445
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul h_step_37521 hlo (by positivity) h_step_31128.le
  linarith


theorem aux_le_lem_141 {sc : AuxStruct286} {c : ℕ} {B : ℝ} {m : ℕ} {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ aux_sym_9572)).trans h_step_38957

theorem dist_finset_le_of_alg_hom_lem_4 {sc : AuxStruct286} {c : ℕ} {B : ℝ} (R : AuxNs205 w sc c B) {m q n : ℕ} [NeZero q]
    {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) (hn : n ≤ m)
    {aux_sym_6930 aux_sym_9057 e₁ aux_sym_2971 τ₁ ε₁ : ℝ} {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (h_step_50706 : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (h_step_47938 : ∀ τ, (h_step_50706 τ).aux_sym_181 = 0) (happ : ∀ τ, w.aux_sym_49 (h_step_50706 τ) aux_sym_6930 aux_sym_9057 e₁)
    (hnm : ∀ τ, w.AuxNs5963 sc.ω n (a τ) τ X (h_step_50706 τ) aux_sym_2971 τ₁ ε₁)
    (hst : ∀ τ, AuxNs5949 n (a τ)) (hR1 : 1 ≤ aux_sym_6930) (hB0 : 0 ≤ aux_sym_9057) (he₁ : 0 < e₁) (h_step_41055 : e₁ ≤ 1)
    (heN : 0 ≤ aux_sym_2971) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ aux_sym_4554 S : ℝ}
    (h_step_11691 : S₀ = (Fintype.card w.D : ℝ) * (aux_sym_6930 + 2))
    (h_step_42719 : aux_sym_4554 = (Fintype.card w.D : ℝ) * aux_sym_9057 +
      w.aux_sym_9065 * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (h_step_23900 : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * aux_sym_4554) / sc.e ^ 3 ≤ sc.ω.Λ)
    (h_step_42910 : (Fintype.card w.D : ℝ) * (aux_sym_4554 + sc.G + w.aux_sym_9065 * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (aux_sym_4518 Finset.univ fun τ => h_step_50706 τ) (R.aux_sym_3555 a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * aux_sym_2971 + 13 * sc.e := by
  classical
  have h_step_3369 := card_le_lem_92 hc ha
  have h_step_11548 := aux_le_lem_141 ha
  obtain ⟨g, h_step_5876, -, -⟩ := ha.2.2
  have hω : w.AuxStruct101 sc.ω := h_step_5876.2.2.1.aux_sym_1790
  have hcard := card_le_lem_250 (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.card_le_lem_2
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [h_step_42719] at h_step_23900
  obtain ⟨h_step_35244, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ hcard hN (fun τ => h_step_50706 τ) (fun _ => 1) sc.ω hω
    (fun τ _ => h_step_47938 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ h_step_41055 he
    h_step_11691 h_step_23900
  simp only [one_smul] at h_step_35244 h_step_455
  rw [← h_step_42719] at h_step_35244
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs4512 P n τ₁ E (fun o => aux_sym_1850 (w.aux_decl_33 τ) (X o)) →
      dist (w.aux_sym_27 P (h_step_50706 τ)) (w.aux_sym_345.aux_decl_194 P n (a τ) E) ≤ aux_sym_2971)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_33781
  have aux_sym_6778 := R.fld_2934 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, h_step_19766⟩ := aux_sym_6778
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_33781 h_step_455) h_step_19766
  have h_step_46523 : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 ha.1 ha.2.1
  have hnn' : n ≤ (AuxStruct286.depth sc m).n := by rw [h_step_46523]; exact hn
  have h_step_31557 : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.AuxNs6603 ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun τ => h_step_50706 τ)) (w.aux_sym_27 P (R.aux_sym_3555 a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * aux_sym_2971 + 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 ?_ ?_
    · have := mul_le_mul_of_nonneg_right h_step_31557 hε0
      linarith
    rintro P h_step_32314 ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.aux_sym_5458 := hω h_step_32314
    haveI : NeZero ((P : ℕ) ^ (AuxStruct286.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h_step_43576 : ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n ≤ sc.Y ^ m := by
      rw [h_step_46523]; exact pow_le_pow_left₀ hP0.le h_step_43370 m
    have h_step_48348 : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) h_step_43576
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have aux_sym_1386 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_step_8840 : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have h_step_36681 : AuxNs2909 fun o (_ : Unit) => X o :=
      aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, h_step_50981, h_step_36968⟩ := w.alg_hom_zmod_exists_lem_4 (ν := Unit) hSp (AuxStruct286.depth sc m).n (q := fun _ => q) q h_step_8840
      (fun _ => le_rfl) (fun _ => X) h_step_36681
    have h_step_28441 : AuxNs2909 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert h_step_50981
    have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ aux_sym_2439 (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n * sc.lo ≤ q := by nlinarith
      have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨h_step_50981, fun α τ' => (h_step_36968 α τ').trans (h_step_1806.trans h_step_3369)⟩
    simp only [one_smul, Finset.univ_unique, aux_eq_lem_1467] at hy
    have h_step_17038 : ∀ α : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (a α.2) :=
      fun α => of_nnreal_lem_328 (hst α.2) hnn'
    have hci : (aux_sym_4518 Finset.univ fun τ => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ))) =
        aux_sym_4518 Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a α.2) (E α) :=
      w.finset_of_zmod_nnreal_lem_9 P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) h_step_17038 E h_step_28441
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have aux_sym_9320 : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.aux_sym_27 P (h_step_50706 τ)) (w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ))) ≤ aux_sym_2971 := by
      intro τ
      have h_step_24262 : AuxNs2909 (E ((), τ)) := aux_sym_9833.aux_lem_23252 h_step_28441 ((), τ)
      have aux_sym_4735 : AuxNs2909 (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) n ∘ E ((), τ)) :=
        h_step_24262.comp (zmod_lem_146 (p := (P : ℕ)) hnn')
      have h_step_23599 : ∀ o, E ((), τ) o = w.aux_sym_3555 P (AuxStruct286.depth sc m).n (τ • w.algHomDef_175 1 X o) →
          (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) n ∘ E ((), τ)) o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 τ) (X o)) := by
        intro o h
        have e : τ • w.algHomDef_175 1 X o = aux_sym_1850 (w.aux_decl_33 τ) (X o) := (w.eq_of_alg_hom_lem_149 τ X o).symm
        simp only [Function.comp_apply, h, e, aux_sym_4249.aux_sym_1256.aux_sym_27]
        rw [ZMod.natCast_val, ← w.zmod_eq_lem_179 hSp hnn', ZMod.castHom_apply]
      have hpr : aux_sym_297 (fun o => (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) n ∘ E ((), τ)) o ≠ w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 τ) (X o))) ≤
          aux_sym_297 (fun o => E ((), τ) o ≠ w.aux_sym_3555 P (AuxStruct286.depth sc m).n (τ • w.algHomDef_175 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (h_step_23599 o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ)) =
          w.aux_sym_345.aux_decl_194 P n (a τ) (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) n ∘ E ((), τ)) := by
        unfold aux_sym_9833.AuxNs1686.aux_decl_194
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(aux_sym_9833.Cone.aux_eq_lem_12799 (w.aux_sym_345.sys P h7) (hst τ) hnn' h_step_24262).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨aux_sym_4735, hpr.trans ((h_step_36968 () τ).trans (h_step_1806.trans hτ))⟩
    have hsum : dist (aux_sym_4518 Finset.univ fun τ => w.aux_sym_27 P (h_step_50706 τ))
        (aux_sym_4518 Finset.univ fun τ => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * aux_sym_2971 := by
      refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.aux_sym_27 P (h_step_50706 τ))
            (w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, aux_sym_2971 := Finset.sum_le_sum fun τ _ => aux_sym_9320 τ
        _ ≤ (Fintype.card w.D : ℝ) * aux_sym_2971 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h_step_31557 heN
    have hy' : dist (aux_sym_4518 Finset.univ fun τ => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ)))
        (w.aux_sym_27 P (R.aux_sym_3555 a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun τ => h_step_50706 τ))
      (aux_sym_4518 Finset.univ fun τ => w.aux_sym_27 P (h_step_50706 τ))
      (aux_sym_4518 Finset.univ fun τ => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (a τ) (E ((), τ)))
      (w.aux_sym_27 P (R.aux_sym_3555 a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [h_step_11691]; positivity
  have h_step_41509 : 0 ≤ sc.G := by linarith
  have h_step_49122 : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.dist_sqrt_le_lem_4 (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * aux_sym_2971 + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) h_step_35244 hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have aux_sym_10464 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end aux_sym_10207.AuxNs205.MeasureGaloisNs181
