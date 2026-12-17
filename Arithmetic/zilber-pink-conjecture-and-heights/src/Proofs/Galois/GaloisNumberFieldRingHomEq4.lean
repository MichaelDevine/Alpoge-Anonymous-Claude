module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Galois.GaloisNumberFieldAlgHom35
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Metric.ZmodDistExpNeZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace GaloisNumberFieldNs113

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_alg_hom_nnreal_lem_9 {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : algHomNnrealDef_5 β a (i, β) = a i := by
  simp [algHomNnrealDef_5]

theorem eq_zero_of_alg_hom_nnreal_lem {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    algHomNnrealDef_5 β a (i, τ') = 0 := by
  simp [algHomNnrealDef_5, h]

theorem aux_lem_26925 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem nnreal_lem_59 (g : aux_sym_6503) : g.AuxNs4445 (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem le_of_alg_hom_nnreal_lem_9 {ν : Type} (n : ℕ) (g : aux_sym_6503) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, AuxNs5949 n (a i) ∧ g.AuxNs4445 (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    AuxNs5949 n (algHomNnrealDef_5 β a t) ∧ g.AuxNs4445 (algHomNnrealDef_5 β a t) ∧ ∀ m μ, algHomNnrealDef_5 β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [eq_of_alg_hom_nnreal_lem_9]
    exact ha i
  · rw [eq_zero_of_alg_hom_nnreal_lem h]
    exact ⟨aux_lem_26925 n, nnreal_lem_59 g, fun _ _ => by simp⟩

theorem aux_lem_13898 : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem aux_lem_17714 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem number_field_le_of_alg_hom_lem_2 (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end GaloisNumberFieldNs113

theorem zmod_dist_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : distLogDef_4 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (aux_sym_5829 : L ≃ₐ[ℚ] L) (p : aux_sym_360 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g) (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (aux_sym_2186 aux_sym_1177 : σ → ℕ) [∀ α, NeZero (aux_sym_2186 α)] [∀ α, NeZero (aux_sym_1177 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_1177 α) → (∀ α, (aux_sym_1177 α : ℝ) * sc.T ^ c ≤ aux_sym_2186 α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * (aux_sym_1177 α : ℝ) ≤ sc.τ * aux_sym_2186 α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 α) + (Fintype.card w.D : ℝ) * Real.log (aux_sym_1177 α)) ≤ sc.T →
    ∀ (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_1177 α)), AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → aux_sym_1797 → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.algHomDef_175 1 (w.auxDef_6287 aux_sym_5829 (U α) fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 α) o))
        else w.algHomDef_175 1 (U α)) → (∀ A α, V A (.inr α) = w.algHomDef_175 1 (aux_sym_3093 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P' : ℕ) ^ sc.n),
        w.algHomZmodDef_5 P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.AuxNs6522 sc (algHomNnrealDef_5 aux_sym_5829 fun k : σ ⊕ σ => k.elim
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x ∅))
        ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR aux_sym_5829 p hP π hπ _ _ _ σ _ _ hσ S hi h_step_43592 hf s hs aux_sym_2186 aux_sym_1177 _ _ h_step_40341 h_step_51167 h_step_31389 aux_sym_5417 U aux_sym_3093 hUY
    V hVl hVr hE x hx
  have hβ := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_48037 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.aux_le_lem_10431
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_step_20253 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, AuxNs5949 sc.n (st k) ∧ g.AuxNs4445 (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact aux_sym_9833.aux_le_lem_4223 sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_step_20253 β) 0
    · exact aux_sym_9833.aux_le_lem_4223 sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_step_20253 β) 1
  have aux_sym_9943 : ∀ k : σ ⊕ σ, NeZero (aux_sym_9833.aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k) := by
    rintro (β | β) <;> simp only [aux_sym_9833.aux_sym_8696.aux_sym_4064, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_step_50216 : ∀ β, (Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (aux_sym_1177 β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 β) + (Fintype.card w.D : ℝ) * Real.log (aux_sym_1177 β) :=
      fun β => add_nonneg (mul_nonneg aux_sym_6653 (Real.log_natCast_nonneg _)) (mul_nonneg aux_sym_6653 (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 β) + (Fintype.card w.D : ℝ) * Real.log (aux_sym_1177 β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg aux_sym_6653 (Real.log_natCast_nonneg (aux_sym_2186 β))
    have h3 := mul_nonneg aux_sym_6653 (Real.log_natCast_nonneg (aux_sym_1177 β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (aux_sym_9833.aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (aux_sym_9833.aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := h_step_40341 β
        have h2 := h_step_51167 β
        have h3 : (aux_sym_1177 β : ℝ) ≤ aux_sym_1177 β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)
        simp only [aux_sym_9833.aux_sym_8696.aux_sym_4064, Sum.elim_inl]
        linarith
      · simpa only [aux_sym_9833.aux_sym_8696.aux_sym_4064, Sum.elim_inl] using (h_step_50216 β).1
    · simpa only [aux_sym_9833.aux_sym_8696.aux_sym_4064, Sum.elim_inr] using And.intro (h_step_40341 β) (h_step_50216 β).2
  have h_step_32201 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (aux_sym_8728 w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.algHomDef_175 1 (aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases h_step_22145 : β ∈ A <;> simp only [aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have h_step_8044 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have aux_sym_8036 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, aux_sym_8036]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x A))
        ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α h_step_5380
    have h_step_10986 : AuxNs2909 (aux_sym_352 (U α) (aux_sym_3093 α)) := (aux_iff_lem_1763.1 hUY).1 α
    have h_step_4069 : AuxNs2909 (U α) := aux_sym_1069.aux_sym_9113 h_step_10986
    obtain ⟨lo, hi', hlo, h_step_26770, hhi, h_step_28292, hdiff⟩ :=
      aux_sym_9833.ne_zero_of_exp_lem_3 sc g hK hn p.1.P (S α) (hi α) (h_step_43592 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (aux_sym_9833.aux_sym_8696.optionDef_67 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this aux_sym_6653).trans hσ
    have h_step_12352 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, aux_sym_3093 j ω)) = (fun j : {β // β ≠ α} => (U j ω', aux_sym_3093 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ aux_sym_3093 j ω = aux_sym_3093 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_step_49748 : (Fintype.card (aux_sym_8728 w.D (aux_sym_1177 α)) : ℝ) ≤ Real.exp sc.T := by
      rw [h_step_32201]; exact Real.exp_le_exp.2 (h_step_50216 α).2
    have h_step_44881 : (Fintype.card (∀ j : {β // β ≠ α}, aux_sym_8728 w.D (aux_sym_2186 j) × aux_sym_8728 w.D (aux_sym_1177 j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (aux_sym_8728 w.D (aux_sym_2186 j) × aux_sym_8728 w.D (aux_sym_1177 j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 j) + (Fintype.card w.D : ℝ) * Real.log (aux_sym_1177 j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, h_step_32201, h_step_32201, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ aux_sym_5417)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (aux_sym_2186 β) +
          (Fintype.card w.D : ℝ) * Real.log (aux_sym_1177 β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg aux_sym_6653 (Real.log_natCast_nonneg _)) (mul_nonneg aux_sym_6653 (Real.log_natCast_nonneg _))
    have h_step_832 : AuxNs2909 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, aux_sym_3093 j ω)), aux_sym_3093 α ω)) :=
      aux_sym_1069.aux_lem_17925 hUY ((Equiv.piSplitAt α fun β => aux_sym_8728 w.D (aux_sym_2186 β) × aux_sym_8728 w.D (aux_sym_1177 β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, AuxNs2909 (aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 k) := by
      rintro (β | β)
      · have hp : AuxNs2909 (aux_sym_352 (U β) (aux_sym_3093 β)) := (aux_iff_lem_1763.1 hUY).1 β
        by_cases h_step_22145 : β ∈ A
        · simp only [aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := aux_sym_3104.1 hp
          exact (Indep.aux_sym_4519 hX hXY fun y =>
            Equiv.addRight (zmodDef_268 (w.aux_decl_33 aux_sym_5829) (aux_sym_2186 β) (-(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) y)))).1
        · simp only [aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]
          exact aux_sym_1069.aux_sym_9113 hp
      · exact aux_sym_1069.aux_sym_10511 ((aux_iff_lem_1763.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        auxDef_10189 (aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some (.inl b))))
          (fun ω j => (U j ω, aux_sym_3093 j ω) : aux_sym_1797 → ∀ j : {β // β ≠ α}, aux_sym_8728 w.D (aux_sym_2186 j) × aux_sym_8728 w.D (aux_sym_1177 j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have aux_sym_8036 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_step_12352 ω ω' h ⟨β, aux_sym_8036⟩
        have h_step_44587 : U β ω = U β ω' := e1
        have h_step_21217 : aux_sym_3093 β ω = aux_sym_3093 β ω' := e2
        show aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (.inl β) ω =
          aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (.inl β) ω'
        by_cases h_step_22145 : β ∈ A
        · simp only [aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte, AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, h_step_44587, h_step_21217]
        · simp only [aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337, h_step_22145, ↓reduceIte]
          exact h_step_44587
      · have aux_sym_8036 : β ≠ α := fun e => h2 (by rw [e])
        exact (h_step_12352 ω ω' h ⟨β, aux_sym_8036⟩).2
    have h_step_8288 : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → aux_sym_1797 →
        ZMod ((P' : ℕ) ^ sc.n), w.algHomZmodDef_5 P' sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1
          (aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, h_step_15213⟩ := hE A P' hP'
      obtain ⟨h_step_50981, h_step_36968⟩ := h_step_15213
      refine ⟨fun t => E (aux_sym_9833.aux_sym_8696.optionDef_67 α (some t.1), t.2), ?_⟩
      unfold AuxNs1686.algHomZmodDef_5
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (aux_sym_9833.aux_sym_8696.optionDef_67 α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((aux_sym_9833.aux_sym_8696.optionDef_67 α).injective h1)
        rw [this, h2]
      have hU' := AuxNs2909.aux_sym_89 h_step_50981 hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := h_step_36968 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := aux_sym_9833.Field.AuxNs305.aux_sym_8696.of_nnreal_lem_387 w sc (aux_sym_9833.aux_sym_8696.optionDef_67 α)
      (fun t => (GaloisNumberFieldNs113.le_of_alg_hom_nnreal_lem_9 sc.n g aux_sym_5829 hb t).1) (hx A)
    have hx1 := aux_sym_9833.Field.AuxNs305.aux_sym_8696.of_nnreal_lem_387 w sc (aux_sym_9833.aux_sym_8696.optionDef_67 α)
      (fun t => (GaloisNumberFieldNs113.le_of_alg_hom_nnreal_lem_9 sc.n g aux_sym_5829 hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.algHomDef_175 1 (U α) := by rw [hVl]; simp only [h_step_5380, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.algHomDef_175 1 (w.auxDef_6287 aux_sym_5829 (U α) fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_step_6273 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp h_step_4069.1 (fun z : aux_sym_8728 w.D (aux_sym_2186 α) => aux_sym_1850 (w.aux_decl_33 1) z)
    have h_step_14732 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp h_step_10986.1 (fun z : aux_sym_8728 w.D (aux_sym_2186 α) × aux_sym_8728 w.D (aux_sym_1177 α) =>
        aux_sym_1850 (w.aux_decl_33 1) (auxDef_3892 (w.aux_decl_33 aux_sym_5829) z.1 (-(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) z.2))))
    have hp0 : aux_sym_297 (fun o => V A (.inl α) o ≠ w.algHomDef_175 1 (U α) o + (0 : 𝓞 L) * w.algHomDef_175 1 (aux_sym_3093 α) o) ≤ sc.τ / 4 := by
      have : aux_sym_297 (fun o => V A (.inl α) o ≠ w.algHomDef_175 1 (U α) o + (0 : 𝓞 L) * w.algHomDef_175 1 (aux_sym_3093 α) o) = 0 := by
        simp [hV0, aux_sym_297]
      rw [this]; linarith [sc.aux_sym_3445]
    have hp1 : aux_sym_297 (fun o => V (insert α A) (.inl α) o ≠
        w.algHomDef_175 1 (U α) o + (aux_sym_5829⁻¹ • (-π)) * w.algHomDef_175 1 (aux_sym_3093 α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact aux_sym_9833.Field.AuxNs305.aux_sym_8696.aux_le_lem_6599 w aux_sym_5829 h_step_10986 π (h_step_31389 α)
    have hu0 : p.1.ι (aux_sym_5829 • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (aux_sym_5829 • (aux_sym_5829⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have h_step_17229 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [GaloisNumberFieldNs113.aux_lem_13898] using h0
    have aux_sym_2961 : Real.log (1 + NumberField.house ((aux_sym_5829⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := GaloisNumberFieldNs113.number_field_le_of_alg_hom_lem_2 aux_sym_5829⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, GaloisNumberFieldNs113.aux_lem_17714] at h1
      have h2 := NumberField.house_nonneg ((aux_sym_5829⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((aux_sym_5829⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have h_step_22495 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (aux_sym_9833.aux_sym_8696.optionDef_67 α o)) = fun o => o.elim (V A (.inl α)) fun β => w.algHomDef_175 1
          (aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_step_35090 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (aux_sym_9833.aux_sym_8696.optionDef_67 α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.algHomDef_175 1 (aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, h_step_8044 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [aux_sym_9833.aux_sym_8696.optionDef_67]
    rw [h_step_22495] at hx0
    rw [h_step_35090] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (aux_sym_9833.aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some β))) := fun β => aux_sym_9943 _
    let aux_sym_7877 : AuxNs4655 w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, aux_sym_8728 w.D (aux_sym_2186 j) × aux_sym_8728 w.D (aux_sym_1177 j)) (aux_sym_8728 w.D (aux_sym_1177 α)) (aux_sym_2186 α)
        (fun β => aux_sym_9833.aux_sym_8696.aux_sym_4064 aux_sym_2186 aux_sym_1177 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some β))) :=
      { j := ()
        τ := aux_sym_5829
        card := hcard
        a := fun t => algHomNnrealDef_5 aux_sym_5829 st (aux_sym_9833.aux_sym_8696.optionDef_67 α t.1, t.2)
        aux_sym_3831 := fun t => (GaloisNumberFieldNs113.le_of_alg_hom_nnreal_lem_9 sc.n g aux_sym_5829 hb _).1
        fld_2634 := fun t => (GaloisNumberFieldNs113.le_of_alg_hom_nnreal_lem_9 sc.n g aux_sym_5829 hb _).2.1
        le_one := fun t => (GaloisNumberFieldNs113.le_of_alg_hom_nnreal_lem_9 sc.n g aux_sym_5829 hb _).2.2
        aux_sym_998 := g.β * sc.T
        fld_529 := le_mul_of_one_le_right hβ.le aux_sym_9572
        fld_901 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [GaloisNumberFieldNs113.eq_of_alg_hom_nnreal_lem_9]
          exact aux_sym_9833.aux_sym_8696.aux_le_lem_2942 g (S α) (hi α) (s α) p.1.P (hs0 α) h_step_48037 m μ
        aux_sym_10411 := fun m μ hd => by
          simp only [GaloisNumberFieldNs113.eq_of_alg_hom_nnreal_lem_9] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [GaloisNumberFieldNs113.eq_zero_of_alg_hom_nnreal_lem hτ']
        X := U α
        T₀ := fun ω j => (U j ω, aux_sym_3093 j ω)
        T₁ := aux_sym_3093 α
        exp_card_fld := h_step_44881
        aux_sym_6761 := h_step_49748
        aux_sym_4795 := h_step_832
        U := fun β => aux_sym_9833.Field.AuxNs305.aux_sym_8696.finsetDef_337 w aux_sym_5829 π A U aux_sym_3093 (aux_sym_9833.aux_sym_8696.optionDef_67 α (some β))
        fld_499 := fun β => hUc _
        fld_1426 := hF₀
        fld_1194 := fun _ => aux_sym_1069.aux_lem_22342 _
        log_card_fld_3 := fun β => hQb _
        aux_sym_3530 := h_step_8288
        log_card_fld_4 := ⟨h_step_51167 α, (h_step_50216 α).1⟩ }
    have h_step_38639 : aux_sym_7877.AuxNs6111 lo hi' := by
      intro m μ hd
      simp only [aux_sym_7877, GaloisNumberFieldNs113.eq_of_alg_hom_nnreal_lem_9] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (aux_sym_2186 α) _ aux_sym_7877 p hP lo hi' hlo h_step_26770 hhi h_step_28292 h_step_38639 0 (aux_sym_5829⁻¹ • (-π)) hu0 hu1
      h_step_17229 aux_sym_2961 (V A (.inl α)) (V (insert α A) (.inl α)) h_step_6273 h_step_14732 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x ∅))
      ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x ∅)) ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x A))
              ((w.aux_sym_195 p).aux_sym_344 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end aux_sym_9833.Field.AuxNs305
