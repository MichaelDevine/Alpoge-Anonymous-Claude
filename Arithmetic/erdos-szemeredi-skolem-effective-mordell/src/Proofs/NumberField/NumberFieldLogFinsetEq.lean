module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.FinsetSumEq10

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs5193.NumberFieldLogNs3
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma log_sum_eq_lem_37 (μ : aux_sym_4778 Ω) (X : Ω → α) :
    μ.aux_sym_6188 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.aux_sym_10912 fun ω' => X ω' = X ω) := by
  unfold aux_sym_4778.aux_sym_6188
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.aux_sym_10912 fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.aux_sym_10912 fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, aux_sym_4778.aux_sym_10912]
  ring

private lemma aux_eq_lem_14404 (μ : aux_sym_4778 Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.aux_sym_6188 X = μ.aux_sym_6188 Y := by
  rw [log_sum_eq_lem_37, log_sum_eq_lem_37]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.aux_sym_10912 fun ω' => X ω' = X ω) = μ.aux_sym_10912 fun ω' => Y ω' = Y ω := by
    unfold aux_sym_4778.aux_sym_10912
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma aux_eq_lem_4416 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) (E : Ω₁ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => E ω.1) = μ₁.aux_sym_10912 E := by
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_100
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma aux_eq_lem_1157 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (E : Ω₂ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => E ω.2) = μ₂.aux_sym_10912 E := by
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_100
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma of_finset_lem_178 {s : Finset Ω} (hs : s.Nonempty) : (aux_sym_4778.aux_sym_250 s).sumDef_69 := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [aux_sym_4778.aux_sym_250], ?_⟩
  simp only [aux_sym_4778.aux_sym_250, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma aux_iff_lem_135 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    aux_sym_269 P n x = aux_sym_269 P n y ↔ ∀ q ∈ P, x - y ∈ AuxNs6555.auxDef_11150 q (n q) := by
  constructor
  · intro h q hq
    exact (AuxNs6555.iff_of_finset_lem_59 q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (AuxNs6555.iff_of_finset_lem_59 q n x y hq).2 (h q hq)
    · simp [aux_sym_269, hq]

private lemma iff_of_finset_lem_36 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    aux_sym_269 P (Function.update n q (n q + 1)) x = aux_sym_269 P (Function.update n q (n q + 1)) y ↔
      aux_sym_269 P n x = aux_sym_269 P n y ∧ x - y ∈ AuxNs6555.auxDef_11150 q (n q + 1) := by
  simp only [aux_iff_lem_135]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases h_step_55426 : q' = q
    · rw [h_step_55426] at h1 ⊢
      simp only [Function.update_self] at h1
      exact AuxNs6555.aux_le_lem_5796 q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne h_step_55426] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases h_step_55426 : q' = q
    · rw [h_step_55426]
      simpa using h'
    · simpa [Function.update_of_ne h_step_55426] using h q' hq'

omit [NumberField K] in
private lemma aux_iff_lem_25 (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma of_finset_lem_270 {Ω : Type} (μ : aux_sym_4778 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.auxDef_13926 Z (fun ω => (S ω, aux_sym_269 P n (Z ω))) -
        μ.auxDef_13926 Z (fun ω => (S ω, aux_sym_269 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.auxDef_13926 (fun ω => (Z ω : K ⧸ AuxNs6555.auxDef_11150 q (n q + 1))) (fun ω => (S ω, aux_sym_269 P n (Z ω))) := by
  have e1 : μ.aux_sym_6188 (fun ω => (Z ω, (S ω, aux_sym_269 P n (Z ω)))) =
      μ.aux_sym_6188 (fun ω => (Z ω, (S ω, aux_sym_269 P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine aux_eq_lem_14404 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.aux_sym_6188 (fun ω => (S ω, aux_sym_269 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.aux_sym_6188 (fun ω => ((Z ω : K ⧸ AuxNs6555.auxDef_11150 q (n q + 1)), (S ω, aux_sym_269 P n (Z ω)))) := by
    refine aux_eq_lem_14404 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, iff_of_finset_lem_36 n hq, aux_iff_lem_25]
    tauto
  unfold aux_sym_4778.auxDef_13926
  rw [e1, e2]
  ring

private lemma of_finset_lem_59 {Ω : Type} (μ : aux_sym_4778 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.auxDef_13926 Z (fun ω => aux_sym_269 P n (Z ω)) -
        μ.auxDef_13926 Z (fun ω => aux_sym_269 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.auxDef_13926 (fun ω => (Z ω : K ⧸ AuxNs6555.auxDef_11150 q (n q + 1))) (fun ω => aux_sym_269 P n (Z ω)) := by
  have e1 : μ.aux_sym_6188 (fun ω => (Z ω, aux_sym_269 P n (Z ω))) =
      μ.aux_sym_6188 (fun ω => (Z ω, aux_sym_269 P (Function.update n q (n q + 1)) (Z ω))) := by
    refine aux_eq_lem_14404 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.aux_sym_6188 (fun ω => aux_sym_269 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.aux_sym_6188 (fun ω => ((Z ω : K ⧸ AuxNs6555.auxDef_11150 q (n q + 1)), aux_sym_269 P n (Z ω))) := by
    refine aux_eq_lem_14404 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, iff_of_finset_lem_36 n hq, aux_iff_lem_25]
    tauto
  unfold aux_sym_4778.auxDef_13926
  rw [e1, e2]
  ring

private lemma aux_eq_lem_11854 (σ : AuxNs343 K) (B C : Finset K) :
    σ.aux_decl_3 B C = (aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 (aux_sym_4778.aux_sym_250 (B ×ˢ C)) := by
  simp only [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, aux_sym_4778.aux_decl_100]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem lt_of_finset_lem_3 {ε κ : ℝ} (hA : auxDef_9440 ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.auxDef_8551 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.aux_decl_3 B C).aux_decl_2 fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)).aux_sym_10912
      fun p => p.1.1 - p.2.1 ∉ AuxNs6555.auxDef_11150 q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have aux_sym_8036 : σ.A'.Nonempty := hV.2.1
  set S := AuxNs6555.auxDef_11150 q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (aux_sym_4778.aux_sym_250 σ.A').sumDef_69 := of_finset_lem_178 aux_sym_8036
  have hP₂ : (aux_sym_4778.aux_sym_250 (B ×ˢ C)).sumDef_69 := of_finset_lem_178 (hB.product hC)
  have h_step_25479 := aux_eq_lem_11854 σ B C
  have aux_sym_6395 : ((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 (aux_sym_4778.aux_sym_250 (B ×ˢ C))).auxDef_4843
      (fun ω : K × K × K => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1))
      (fun ω => (aux_sym_269 P σ.n ω.1, aux_sym_269 P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [aux_iff_lem_135] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have h_step_17527 : (((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 (aux_sym_4778.aux_sym_250 (B ×ˢ C))).aux_decl_2
      (fun ω : K × K × K => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1))).aux_sym_10912
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have aux_sym_398 : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, aux_iff_lem_25]
    rw [aux_sym_398, ← h_step_25479]
    exact hle
  have h_step_32148 := hA (aux_sym_4778.aux_sym_250 σ.A') (aux_sym_4778.aux_sym_250 (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => aux_sym_269 P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => aux_sym_269 P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) hP₁ hP₂ aux_sym_6395 h_step_17527
  have t1 : (aux_sym_4778.aux_sym_250 σ.A').auxDef_13926 (fun a => (a : K ⧸ S)) (fun a => aux_sym_269 P σ.n a) =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => (ω.1 : K ⧸ S)) (fun ω => aux_sym_269 P σ.n ω.1) := by
    rw [h_step_25479]
    exact (FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _
      fun E => aux_eq_lem_4416 _ _ hP₂ fun a : K => E ((a : K ⧸ S), aux_sym_269 P σ.n a)).symm
  have t2 : (aux_sym_4778.aux_sym_250 (B ×ˢ C)).auxDef_13926 (fun p : K × K => (p.1 : K ⧸ S)) (fun p => aux_sym_269 P σ.n p.1) =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => aux_sym_269 P σ.n ω.2.1) := by
    rw [h_step_25479]
    exact (FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _
      fun E => aux_eq_lem_1157 _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), aux_sym_269 P σ.n p.1)).symm
  rw [t1, t2, ← h_step_25479] at h_step_32148
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((iff_of_finset_lem_36 σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast aux_sym_8036.card_pos.ne'
    have h_step_47938 : ∀ f : AuxNs343 K → ℝ, AuxNs343.aux_sym_181 σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [AuxNs343.aux_sym_181, hc]
    rw [h_step_47938, h_step_47938]
    have e1 := of_finset_lem_270 (σ.aux_decl_3 B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := of_finset_lem_59 (σ.aux_decl_3 B C) σ.n hq (fun ω : K × K × K => ω.1)
    have aux_sym_7858 := of_finset_lem_59 (σ.aux_decl_3 B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : AuxNs343.aux_decl_3 B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.aux_decl_3 B C := rfl
    rw [← hn', ← hS] at e1 e2 aux_sym_7858
    have h_step_21217 := congrArg (fun t => ε * t) e2
    have h_step_25258 := congrArg (fun t => ε * t) aux_sym_7858
    simp only [AuxNs343.aux_sym_7170, AuxNs343.aux_sym_3103, hl]
    linarith

end AuxNs3019.AuxNs6261.AuxNs5193.NumberFieldLogNs3
