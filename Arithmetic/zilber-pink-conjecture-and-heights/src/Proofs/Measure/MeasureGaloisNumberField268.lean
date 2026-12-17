module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero63
public import Proofs.Measure.MeasureGaloisNumberField300
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.Measure.MeasureGaloisNumberFieldEq154
public import Proofs.Galois.GaloisNumberFieldAlgHomLe61
public import Proofs.Measure.MeasurableMeasureIntegrable149
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureIntegralFilterLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs41

theorem aux_lem_2613 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.AuxNs4445 (g.nnrealFinsetIndicatorDef_9 i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.aux_sym_2084 i →
      ∀ i', (g.aux_sym_2084 i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.aux_lem_23971 hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem aux_lem_4598 {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {X : ∀ γ, aux_sym_1797 → aux_sym_8728 D (aux_sym_4014 γ)} (hX : AuxNs2909 fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : AuxNs2909 fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, aux_sym_8728 D (aux_sym_4014 γ)) →+ (∀ α, aux_sym_8728 D (aux_sym_4014 (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => aux_sym_8728 D (aux_sym_4014 γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => aux_sym_8728 D (aux_sym_4014 γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => aux_sym_8728 D (aux_sym_4014 γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact AuxNs2909.comp hX (aux_lem_30302 f hsurj)

end MeasureGaloisNs41

open MeasureGaloisNs41 in
theorem alg_hom_dist_eq_zero_lem (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    ∀ (k : auxDef_4947) (aux_sym_6369 aux_sym_7144 : aux_sym_788), (∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) → (∀ α, aux_decl_574 k (W α) = W α) →
      aux_sym_6369.Is (fun o α => X (pos α) o) → aux_sym_7144.Is (fun o α => W α o) → aux_sym_7144.auxDef_7216 (fun o γ => X γ o) →
      aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.aux_sym_7570 fun α => aux_sym_4014 (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos fun α => X (pos α))) →
      aux_sym_6440.AuxNs5301 (aux_sym_7144.top (w.A.res p.1.P)) (aux_sym_7144.aux_sym_191 (w.A.res p.1.P)) u ∧ aux_sym_6129 u (aux_sym_7144.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ aux_sym_7144.top (w.A.res p.1.P))) (u ⊞₂ aux_sym_7144.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) u ∧ (∀ C, nnrealFinsetDef_9 w p W C → 0 ≤ aux_sym_6129 u C) ∧
        aux_sym_2804 u ≤ aux_sym_5427 ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := alg_hom_dist_eq_zero_lem_3 hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_2262 h_step_19465
    hpos u hu
  have h_step_49552 := K.fld_1559
  rcases hu with rfl | rfl
  · have hT : k • aux_sym_7144.top (w.A.res p.1.P) = aux_sym_7144.top (w.A.res p.1.P) := by
      rw [aux_sym_788.Is.top h_step_41714, aux_sym_7913 k h_step_41714.aux_decl_367]
      congr 1
      funext o α
      exact congrFun (h_step_4176 α) o
    refine ⟨(aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_lem_4859 _ aux_sym_7144) 0).2 (by simp), by simp, ?_,
      (aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_lem_4859 _ aux_sym_6369) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [aux_sym_3680, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.aux_sym_1729.le
    · rw [aux_eq_zero_lem_2150]
      positivity
  · have h_step_24650 : AuxNs2909 fun o α => X (pos α) o := aux_lem_4598 hG.aux_sym_3607 hG.inj
    have h_step_24989 : ∀ α, AuxNs2909 (X (pos α)) := fun α => (aux_iff_lem_1763.1 h_step_24650).1 α
    obtain ⟨Λ₁, h_step_18849, -⟩ := K.good κ (fun α => aux_sym_4014 (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.aux_sym_283 (fun α => X (pos α)) = K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos (fun α => X (pos α)) :=
      h_step_18849 _ h_step_24650
    have hP2 : 2 ≤ aux_sym_1974 p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ aux_sym_5427 := by
      have h2 : (2 : ℝ) ≤ aux_sym_1974 p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (aux_sym_1974 p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ aux_sym_5427 := K.aux_sym_6155
    have aux_sym_11019 : ∀ α, aux_sym_2804 (Λ₁.part α (X (pos α))) ≤ aux_sym_5427 ^ 2 := by
      intro α
      have hs := Λ₁.aux_sym_9005 α (X (pos α)) (h_step_24989 α)
      have hn := K.log_fld_38
      have hx := aux_sym_6881 (Λ₁.part α (X (pos α)))
      have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have h_step_12493 : (Fintype.card w.D : ℝ) ^ 2 ≤ aux_sym_5427 ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * aux_sym_5427 ^ 2 * aux_sym_5427 := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * aux_sym_5427 := hm
          _ ≤ 2 * aux_sym_5427 ^ 2 * aux_sym_5427 := by nlinarith
      have h4 : aux_sym_2804 (Λ₁.part α (X (pos α))) ^ 2 ≤ (aux_sym_5427 ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have h_step_14260 : aux_sym_2804 (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos (fun α => X (pos α))) ≤ aux_sym_5427 ^ 3 := by
      rw [← e₁]
      calc aux_sym_2804 (Λ₁.aux_sym_283 (fun α => X (pos α))) ≤ ∑ α, aux_sym_2804 (Λ₁.part α (X (pos α))) := by
            unfold AuxNs1686.AuxStruct302.aux_sym_283
            exact GaloisNumberFieldNs129.le_of_finset_lem_146 w _ _
        _ ≤ ∑ _α : κ, aux_sym_5427 ^ 2 := Finset.sum_le_sum fun α _ => aux_sym_11019 α
        _ = Fintype.card κ * aux_sym_5427 ^ 2 := by simp
        _ ≤ aux_sym_5427 * aux_sym_5427 ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = aux_sym_5427 ^ 3 := by ring
    obtain ⟨Λ', h_step_32494, -⟩ := K.good ν aux_sym_4014 pos hG.inj hpos
    have e' : Λ'.aux_sym_283 X = K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos (fun α => X (pos α)) := h_step_32494 X h_step_24650
    have aux_sym_3753 : (1 : ℝ) ≤ aux_sym_11017 p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, AuxNs5949 sc.n (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) ∧ g.AuxNs4445 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) ∧
        ∀ m μ, nnrealDef_131 g (K.iA α) (aux_sym_11017 p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := exp_log_ne_zero_lem_15 g (K.iA α) aux_sym_3753
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.aux_sym_1418 hm)⟩,
        aux_lem_2613 g (K.fld_1628 α), h2⟩
    have h0 : AuxNs5949 sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.AuxNs4445 (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have h_step_9603 : ∀ i, AuxNs5949 sc.n (AuxNs1686.algHomNnrealDef_2 pos σ (fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) i) ∧
        g.AuxNs4445 (AuxNs1686.algHomNnrealDef_2 pos σ (fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) i) ∧
        ∀ m μ, AuxNs1686.algHomNnrealDef_2 pos σ (fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) i m μ ≤ 1 := by
      intro i
      unfold AuxNs1686.algHomNnrealDef_2
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : AlgHomNnrealCardStruct2 K aux_sym_4014 (AuxNs1686.algHomNnrealDef_2 pos σ fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) Λ' X pos ω W :=
      { fld_2660 := le_rfl
        fld_97 := ⟨h_step_9603, hG.fld_97.2⟩
        card := hG.card
        aux_sym_3607 := hG.aux_sym_3607
        aux_sym_1218 := by
          rw [e']
          have h3 := aux_sym_6881 (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos (fun α => X (pos α)))
          calc aux_sym_2804 (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (aux_sym_5427 ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 h_step_14260 2
            _ = aux_sym_5427 ^ 6 := by ring
        inj := hG.inj
        fld_1969 := hG.fld_1969
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, aux_sym_10106⟩ :=
      hc₀ c hc cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 _ _ Λ' X pos ω W hG' k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_2262 h_step_19465
    rw [← e']
    refine ⟨h1, h2, h3, h5, aux_sym_10106, ?_⟩
    rw [(MeasureGaloisNs98.aux_eq_lem_3563 w.toAuxStruct6 p _).2, e']
    exact h_step_14260

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
