module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureMatrixZmodLe5
public import Proofs.Measure.MeasureMatrixFilterLe9
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1163

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207

section AuxNs786

variable {w : aux_sym_9833.AuxNs1686}

theorem bijective_of_finset_lem_2 {κ m N : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : aux_sym_8954 𝓔 N) : Function.Bijective fun A : aux_sym_2880 (κ := κ) Q => zmodFinsetDef_12 b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [zmodFinsetDef_12] using this

theorem aux_lem_2999 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : AuxNs234 f)
    (t : ℕ → AuxStruct302 w Γ) (n : ℕ) (X : aux_sym_1797 → Γ') :
    (aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_decl_49 (fun i => AuxNs207.aux_sym_254 f hf (t i)) n).Y X =
      (aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_decl_49 t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_decl_49 (fun i => AuxNs207.aux_sym_254 f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_decl_49 t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def finsetDef_192 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (v : AuxNs269) (i' : ℕ) (x : aux_sym_8954 𝓔 N) :
    ↥(Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x)) :=
  ⟨auxDef_10052 v i' (finsetDef_400 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def auxDef_4222 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (v : AuxNs269) (i' : ℕ) (b : ℤ) (α : AuxStruct196 κ m)
    (θ : ↥(Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem nnreal_of_zmod_exp_lem {sc : AuxStruct286} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : AuxStruct196 κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : aux_sym_2880 (κ := κ) Q → ∀ α, ZMod (q' α)) (h_step_43223 : AuxNs234 f)
    (h_step_20491 : Fintype.card (aux_sym_2880 (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : AuxNs269) (st : AuxStruct196 κ m → ℕ → ℝ → ℝ≥0) (aux_sym_10930 : ∀ α, w.AuxNs3805 sc (q' α) (st α))
    (hinj : ∀ (S : Finset (AuxStruct196 κ m)) x, Function.Injective fun A => zmodFinsetDef_10 f (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (h_step_6688 : ∀ (A : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 (aux_sym_352 A X) → ∀ α,
      aux_sym_297 (fun o => aux_sym_1850 (fun o => f (zmodFinsetDef_12 b (A o) (X o)) α) o ≠
        aux_sym_1850 (fun o => f (A o) α + ((b * auxDef_22 v (fun l => finsetDef_400 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_step_3873 : ∀ (A : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 (aux_sym_352 A X) → ∀ α,
      aux_sym_297 (fun o => aux_sym_1850 (fun o => f (A o) α + ((b * auxDef_22 v (fun l => finsetDef_400 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * auxDef_22 v (fun l => finsetDef_400 𝓔 N (X o) (α.1, l)) α.2 + aux_sym_1850 (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b)
      (AuxNs207.aux_sym_254 f h_step_43223 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul ((m : ℝ≥0) - (α.2 : ℕ)) (aux_sym_10930 α).toAuxStruct96.toAuxStruct302))
      (auxDef_66 m v (finsetDef_400 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set aux_sym_9700 : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (q' α)) := fun α => (aux_sym_10930 α).toAuxStruct96.toAuxStruct302 with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_step_10635 : 0 ≤ δ₁ := by
    have := sc.aux_sym_1729
    have : 0 ≤ aux_sym_2300 (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have aux_sym_11019 : ∀ i' < m, Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b) (AuxNs207.aux_sym_254 f h_step_43223 (zmodDef_191 aux_sym_9700 i'))
      (aux_sym_10207.AuxNs77.MeasureFilterNs20.nnrealDef_50 1 fun x => auxDef_10052 v i' (finsetDef_400 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := card_of_zmod_exp_lem (sc := sc) f h_step_43223 h_step_20491 (zmodFinsetDef_12 b) (bijective_of_finset_lem_2 b)
      (Finset.univ.filter fun α : AuxStruct196 κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then aux_sym_9700 α else AuxNs207.aux_sym_256)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st aux_sym_10930 (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => auxDef_10052 v i' (finsetDef_400 𝓔 N x)) (finsetDef_192 𝓔 v i')
      (fun x x' => by simp [finsetDef_192])
      (by simpa using hrows i') (auxDef_4222 𝓔 v i' b) hp (hinj)
      (fun A X h_step_34477 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_step_6688 A X h_step_34477 α
        simpa [auxDef_4222, finsetDef_192, hα, auxDef_10052] using this)
      (fun A X h_step_34477 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_step_3873 A X h_step_34477 α
        simpa [auxDef_4222, finsetDef_192, hα, auxDef_10052] using this)
    refine AuxNs207.aux_lem_29511 h ?_
    have hc : ((Finset.univ.filter fun α : AuxStruct196 κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc h_step_10635
  have hch := aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_lem_18612 (bijective_of_finset_lem_2 b) m aux_sym_11019
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : AuxNs207.aux_sym_7087 (aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_decl_49 (fun i' => AuxNs207.aux_sym_254 f h_step_43223 (zmodDef_191 aux_sym_9700 i')) m)
      (AuxNs207.aux_sym_254 f h_step_43223 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul ((m : ℝ≥0) - (α.2 : ℕ)) (aux_sym_9700 α))) 0 := by
    intro X hX
    rw [aux_lem_2999, dist_comm]
    exact nnreal_of_zmod_lem_5 aux_sym_9700 _ (AuxNs207.aux_lem_24513 h_step_43223 X hX)
  have hN2 : AuxNs207.aux_sym_7087 (aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_decl_49 (fun i' => aux_sym_10207.AuxNs77.MeasureFilterNs20.nnrealDef_50 (w := w) 1
      fun x => auxDef_10052 v i' (finsetDef_400 𝓔 N x)) m) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact aux_sym_10207.AuxNs77.MeasureFilterNs20.aux_lem_22274 (w := w) m v (finsetDef_400 𝓔 N) X hX
  have h3 := AuxNs207.aux_lem_32163 (AuxNs207.aux_lem_9056 hch hN1) hN2
  simpa using h3

end AuxNs786

section Main

theorem log_finset_le_lem_18 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (aux_sym_2776 : ℝ),
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) →
      (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * aux_sym_2776 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.AuxNs3805 sc (Q i) (Cone.auxDef_5939 n' (𝒥.indicator 1))) (v : AuxNs269),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b) (nnrealDef_22 (κ := κ) J v) (auxDef_66 m v (finsetDef_400 𝓔 N)) (aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 aux_sym_2776 h_step_15686 h_step_24126 Q _ hF _ b hb n' 𝒥 J v aux_sym_6589
  classical
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  by_cases aux_sym_8846 : ∀ x α, b * finsetDef_400 𝓔 N x α = 0
  · refine ⟨bijective_of_finset_lem_2 b, fun A X _ => ?_⟩
    have aux_sym_8526 : (fun o => zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [zmodFinsetDef_12, aux_sym_8846]
    rw [aux_sym_8526, dist_self]
    exact h_step_45179
  push_neg at aux_sym_8846
  obtain ⟨x0, α0, aux_sym_8036⟩ := aux_sym_8846
  have hR1 : 1 ≤ aux_sym_2776 := by
    have h1 : finsetDef_400 𝓔 N x0 α0 ≠ 0 := fun h => aux_sym_8036 (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(finsetDef_400 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |finsetDef_400 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (h_step_15686 x0 α0)
  have h_step_9480 : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have h_step_33487 : 0 ≤ Real.log aux_sym_2776 := Real.log_nonneg hR1
  have h_step_30383 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, h_step_36804, h_step_1806⟩ := aux_le_lem_4284 (c := 10) le_rfl hE h_step_9480 h_step_30383
  have h_step_31378 : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, h_step_37521⟩, _, _, h_step_49283, _⟩ := hE.aux_sym_7415
    have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
    have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_step_49283
    have h_step_45884 : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have h_step_49034 : 0 < g.β := by linarith
    have h_step_4685 : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ h_step_4685]
    have h_step_31128 : 0 ≤ sc.τ := sc.aux_sym_3445.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) h_step_45884 (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v aux_sym_6589 i' => exp_finset_le_of_log_lem hE.aux_sym_4140 𝓔 hR1 h_step_15686 h_step_24126 v aux_sym_6589 i'
  have h_step_44362 : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine AuxNs207.aux_lem_29511 ?_ h_step_1806
  rcases aux_sym_6589 with rfl | rfl | rfl
  · exact nnreal_of_zmod_exp_lem (aux_decl_229 (-1)) (aux_lem_11283 (aux_bijective_lem_53 (-1))) rfl b (some (-1))
      (fun _ => Cone.auxDef_5939 n' (𝒥.indicator 1)) (fun α => J α.2) (injective_of_finset_lem (-1) b) hp
      (fun A X h_step_34477 α => zmod_le_lem_8 h_step_36804 hF (-1) b (by norm_num) h_step_15686 hb A X h_step_34477 α)
      (fun A X h_step_34477 α => (zmod_le_lem_17 h_step_36804 hF (-1) b (by norm_num) h_step_15686 hb A X h_step_34477 α).trans h_step_31378)
      (hrows _ (Or.inl rfl))
  · exact nnreal_of_zmod_exp_lem (aux_decl_229 (-2)) (aux_lem_11283 (aux_bijective_lem_53 (-2))) rfl b (some (-2))
      (fun _ => Cone.auxDef_5939 n' (𝒥.indicator 1)) (fun α => J α.2) (injective_of_finset_lem (-2) b) hp
      (fun A X h_step_34477 α => zmod_le_lem_8 h_step_36804 hF (-2) b (by norm_num) h_step_15686 hb A X h_step_34477 α)
      (fun A X h_step_34477 α => (zmod_le_lem_17 h_step_36804 hF (-2) b (by norm_num) h_step_15686 hb A X h_step_34477 α).trans h_step_31378)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine nnreal_of_zmod_exp_lem zmodDef_267 (aux_lem_11283 aux_bijective_lem_32) (Fintype.card_of_bijective aux_bijective_lem_32) b none
      (fun _ => Cone.auxDef_5939 n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (injective_of_finset_lem_7 b) hp
      (fun A X h_step_34477 α => ?_)
      (fun A X h_step_34477 α => (zmod_le_lem_7 h_step_36804 hF b h_step_15686 hb A X h_step_34477 α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) h_step_31378))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) h_step_44362
    unfold aux_sym_297
    rw [show {o | aux_sym_1850 (fun o => zmodDef_267 (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        aux_sym_1850 (fun o => zmodDef_267 (A o) α + ((b * auxDef_22 none (fun l => finsetDef_400 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [aux_sym_1850, zmodDef_267, zmodFinsetDef_12, auxDef_22])]
    simp

end Main

end aux_sym_10207.AuxNs1163

namespace aux_sym_10207.Filter.MeasureZmodNs47

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_finset_le_lem_32 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (aux_sym_2776 : ℝ),
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) →
      (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * aux_sym_2776 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.AuxNs3805 sc (Q i) (Cone.auxDef_5939 n' (𝒥.indicator 1))) (v : AuxNs269),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b) (nnrealDef_22 (κ := κ) J v) (auxDef_66 m v (finsetDef_400 𝓔 N)) (aux_sym_7357.aux_decl_302 sc 5) :=
  aux_sym_10207.AuxNs1163.log_finset_le_lem_18

end aux_sym_10207.Filter.MeasureZmodNs47
