module

public import Proofs.ZMod.ZmodNnrealFinset5
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Metric.ZmodDistNnreal10
public import Proofs.Measure.MeasureZmodLog23
public import Proofs.ZMod.ZmodNnreal4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs200.AuxNs319

namespace ZmodDistNs4

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def nnrealDef_16 {w : AuxNs1686} {sc : AuxStruct286} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, ZmodDistLogStruct2 w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ aux_sym_565 σ₁ σ₀ → ZmodDistLogStruct2 w sc (auxDef_4718 q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [aux_sym_565])
  | Sum.inr i, _ => ζ' i

theorem sum_eq_lem_523 (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ aux_sym_565 σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [aux_sym_565, Finset.sum_filter, Fintype.sum_sum_type]

theorem sum_eq_lem_316 (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ aux_sym_565 σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ aux_sym_565 σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [aux_sym_565, Finset.mul_sum]

theorem log_card_le_lem_65 (N : ℕ) (q aux_sym_9563 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (aux_sym_9563 α)]
    (hle : ∀ i, (aux_sym_9563 (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (zmodDef_177 N (aux_sym_565 σ₁ σ₀) q aux_sym_9563)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_47420 : ∀ α, (0 : ℝ) < aux_sym_9563 α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (aux_sym_9563 α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (h_step_47420 _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ aux_sym_565 σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (aux_sym_9563 k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ aux_sym_565 σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [aux_sym_565] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (h_step_47420 _).ne']
          have := Real.log_le_log (h_step_47420 _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [sum_eq_lem_316 N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem zmod_eq_lem_43 (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (Sum.inl i, l)))).val = x.val := by
  have hB : auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [auxDef_9962, aux_sym_565]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem zmod_bijective_lem_2 {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => auxDef_8762 t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [auxDef_8762] using this
  · funext k
    simp [auxDef_8762]

theorem eq_of_zmod_lem_46 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    zmodDef_140 N q q' (auxDef_8762 t p.1 d, p.2) = auxDef_8762 (auxDef_4307 t) (zmodDef_140 N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : auxDef_9962 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [auxDef_9962, aux_sym_565]
    simp only [zmodDef_140, auxDef_8762, auxDef_4307, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [zmodDef_140, auxDef_8762, auxDef_4307]

end ZmodDistNs4

theorem zmod_dist_le_lem_35 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.AuxNs3805 sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, ZmodDistLogStruct2 w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : aux_sym_1797 → ZMod (q' i)), AuxNs2909 X →
        |aux_sym_2804 ((ζ' i).Y X) ^ 2 - integralNnrealFinsetDef sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : AuxStruct302 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : aux_sym_1797 → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), AuxNs2909 X → w.aux_sym_49 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (aux_sym_4890 S₁ h_step_27043 : ℝ), AuxStruct74 aux_sym_4890 S₁ h_step_27043 →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, integralNnrealFinsetDef_5 sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ aux_sym_4890 / 10 ^ 9 →
    ∃ (aux_sym_9563 : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (aux_sym_9563 α)) (y' : AuxStruct302 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = auxDef_7435 N q q' aux_sym_9563 y (S ^ 10).toNNReal ∧
      aux_sym_7087 y' (AuxStruct302.aux_decl_151 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toAuxStruct302)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      AuxNs243 y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + h_step_27043)
        (D - N * ∑ i : σ₀, integralNnrealFinsetDef_5 sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log aux_sym_4890)
        (o + 2 / sc.T + 2 * h_step_27043) ∧
      (∀ aux_sym_10453 Λ em : ℝ, AuxNs462 y aux_sym_10453 Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ aux_sym_10453 →
        AuxNs462 y' aux_sym_10453 (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : AuxStruct302 w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le zmodDef_147 ξ y δ → Le zmodDef_292 ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : AuxStruct302 w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (auxDef_8762 (auxDef_4307 t)) y ζ δ → Le (auxDef_8762 t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := zmod_coprime_le_lem_3 hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_step_8966 σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M h_step_44009 h_step_14570 h_step_20624 q' _ h_step_31937 h_step_22689 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_step_24382 h_step_6475 h_step_32020 hε0 aux_sym_3785 aux_sym_4890 S₁ h_step_27043 hr hS₁ h_step_45884 h_step_34500
  obtain ⟨aux_sym_9563, h_step_45970, -, h_step_52059, -, aux_sym_903⟩ := hc w hw sc g S z h_step_8966 (σ₁ ⊕ σ₀) N a q Ω hF J M h_step_44009 h_step_14570 h_step_20624
    (aux_sym_565 σ₁ σ₀) (auxDef_4718 q q')
    (by
      rintro (i | i) hi
      · simp [aux_sym_565] at hi
      · simpa [auxDef_4718] using h_step_31937 i)
    (by
      rintro (i | i) hi
      · simp [aux_sym_565] at hi
      · simpa [auxDef_4718] using h_step_22689 i)
    (ZmodDistNs4.nnrealDef_16 ζ')
    (by
      rintro (i | i) hi X hX
      · simp [aux_sym_565] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 h_step_24382 h_step_6475 h_step_32020 hε0 aux_sym_3785
  have hS0 : 0 ≤ S := by linarith [h_step_8966.fld_935, h_step_8966.aux_sym_7790]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have h_step_49687 : ∑ α ∈ aux_sym_565 σ₁ σ₀, integralNnrealFinsetDef_5 sc.n (a α) *
        (Real.log (q α) - Real.log (auxDef_4718 q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, integralNnrealFinsetDef_5 sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    ZmodDistNs4.sum_eq_lem_523 _
  refine ⟨aux_sym_9563, h_step_45970, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have aux_sym_6804 : aux_sym_7087 (zmodNnrealDef_36 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y (S ^ 10).toNNReal) _ _ :=
      fun Z aux_sym_5944 => (aux_sym_903 Z aux_sym_5944).1
    have h1 := aux_sym_7087.push (aux_sym_7087.aux_sym_254 (aux_lem_4075 N q q') aux_sym_6804) X hX
    have h2 := AuxNs710.of_zmod_lem_163 N q q'
      (fun k => (ZmodDistNs4.nnrealDef_16 ζ' k.1.1 k.2).toAuxStruct302) (fun α => (J α).toAuxStruct302) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have h_step_12408 : AuxNs243 (zmodNnrealDef_36 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y (S ^ 10).toNNReal) _ _ _ :=
      fun Z aux_sym_5944 => (aux_sym_903 Z aux_sym_5944).2
    rw [h_step_49687] at h_step_12408
    exact log_lem_6 hr hS₁ h_step_34500 (aux_lem_9576 (aux_lem_4075 N q q') h_step_12408)
  · intro aux_sym_10453 Λ em hm h_step_50624
    have hle : ∀ i, (aux_sym_9563 (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := h_step_52059 (Sum.inr i) (by simp [aux_sym_565])
      have h1 : (1 : ℝ) ≤ ((auxDef_4718 q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ h_step_45884
      have h0 : (0 : ℝ) ≤ aux_sym_9563 (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (ZmodDistNs4.log_card_le_lem_65 N q aux_sym_9563 hle).trans h_step_50624
    have h := aux_lem_30519 (aux_lem_29905 (aux_lem_4075 N q q')
      (AuxNs710.of_zmod_log_lem_14 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := aux_lem_28672
      (AuxNs710.of_zmod_nnreal_lem_87 N q q' aux_sym_9563 y (S ^ 10).toNNReal ξ δ h) (aux_lem_4075 N q q')
    refine aux_lem_29895 (h_step_36240 := zmodDef_292) (fun B p => ?_) h1
    funext k
    simp only [zmodDef_147, zmodDef_292, zmodDef_140]
    rw [ZmodDistNs4.zmod_eq_lem_43]
  · intro Δ _ ζ t δ h
    have h1 := of_zmod_nnreal_lem_78 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y (S ^ 10).toNNReal ζ (auxDef_4307 t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [aux_sym_565] at hk
        · rfl) δ h
    have hb := ZmodDistNs4.zmod_bijective_lem_2 (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := MeasureDistNs.aux_lem_13668 h1 (aux_lem_4075 N q q')
      (act' := fun p d => (auxDef_8762 t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (ZmodDistNs4.eq_of_zmod_lem_46 t)
    exact aux_lem_14883 (h_step_36240 := auxDef_8762 t) hb (fun p d => rfl) h2

end aux_sym_10207.AuxNs200
