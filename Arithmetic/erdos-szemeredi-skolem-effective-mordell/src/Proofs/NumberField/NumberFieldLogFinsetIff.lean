module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.FinsetSumEq10
public import Proofs.NumberField.NumberFieldFinset6
public import Proofs.Finset.FinsetCardSumEq13
public import Proofs.NumberField.NumberFieldFinsetListEq
public import Proofs.NumberField.NumberFieldFinsetEq
public import Proofs.Finset.FinsetEq7
public import Proofs.NumberField.NumberFieldFinsetIff

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldLogNs
open Finset Real NumberField IsDedekindDomain AuxNs6555 NumberFieldFinsetNs7
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma iff_of_finset_lem_17 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    aux_sym_269 P (Function.update n q (n q + g)) a = aux_sym_269 P (Function.update n q (n q + g)) a' ↔
      aux_sym_269 P n a = aux_sym_269 P n a' ∧ a - a' ∈ auxDef_11150 q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨NumberFieldFinsetNs5.aux_eq_lem_6568 P hle h, ?_⟩
    have h' := congrFun h q
    rw [iff_of_finset_lem_59 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [iff_of_finset_lem_59 q' _ a a' hq']
      by_cases h_step_55426 : q' = q
      · subst h_step_55426; simpa using h'
      · have := congrFun h q'
        rw [iff_of_finset_lem_59 q' _ a a' hq'] at this
        simpa [Function.update_of_ne h_step_55426] using this
    · simp [aux_sym_269, hq']

private lemma aux_iff_lem_1639 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    auxDef_1106 q k x = auxDef_1106 q k y ↔ x - y ∈ auxDef_11150 q k := by
  constructor
  · intro h
    have hx : x ∈ auxDef_1106 q k x := by simp [auxDef_1106]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [auxDef_1106, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (auxDef_11150 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (auxDef_11150 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

section Laws
variable {Ω α β : Type}

private lemma log_le_lem_433 (hL : logDef_2) (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.auxDef_13926 X Y - μ.auxDef_13926 X (fun ω => (Y ω, Z ω)) ∧
      μ.auxDef_13926 X Y - μ.auxDef_13926 X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have aux_sym_6395 : μ.auxDef_4843 (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 aux_sym_6395
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have h_step_12413 := FinsetNs5.aux_eq_lem_1209 μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have aux_sym_5944 := (hL μ Z Y Y hμ).2.1
  have aux_sym_5417 := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have h_step_11388 := aux_sym_5417.trans (key _)
  have e : μ.auxDef_13926 X Y - μ.auxDef_13926 X (fun ω => (Y ω, Z ω)) =
      μ.auxDef_13926 Z Y - μ.auxDef_13926 Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def finsetDef_91 (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma of_finset_lem_285 (s t u : Finset Ω) (aux_sym_1270 : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (aux_sym_4778.aux_sym_250 t).auxDef_13926 X Y + (#u / #s : ℝ) * (aux_sym_4778.aux_sym_250 u).auxDef_13926 X Y =
      (aux_sym_4778.aux_sym_250 s).auxDef_13926 X (fun ω => (Y ω, finsetDef_91 t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (FinsetCardNs9.mem_of_finset_lem_93 s t aux_sym_1270 X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma aux_lem_26523 {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (aux_sym_4778.aux_sym_250 (A₁ ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (aux_sym_4778.aux_sym_250 B).auxDef_13926 X Y := by
  refine FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _ fun E => ?_
  rw [FinsetSumNs2.eq_of_finset_lem_306, FinsetSumNs2.eq_of_finset_lem_306]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem log_le_of_finset_lem_8 (hE : logDef_2) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.auxDef_8551 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => auxDef_1106 q (σ.n q + lift Δ) a = x₀ (aux_sym_269 P σ.n a))) :
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have aux_sym_6589 := hst.1
  have hA' : σ.A'.Nonempty := aux_sym_6589.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, aux_sym_4326]; omega
  set g := lift Δ with h_step_45057
  set A₁ := σ.A'.filter fun a => auxDef_1106 q (σ.n q + g) a = x₀ (aux_sym_269 P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have h_step_16873 : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have h_step_44549 : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ h_step_16873) hx₀
    exact_mod_cast this
  have aux_sym_5024 := NumberFieldFinsetNs5.of_finset_lem_250 P A C σ aux_sym_6589 (filter_subset _ _) h_step_44549 hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have aux_sym_1270 : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have h_step_49142 : (#σ.A' : ℝ) ≠ 0 := h_step_16873.ne'
  have h_step_24625 : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have h_step_49314 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (aux_sym_4778.aux_sym_250 s).sumDef_69 := NumberFieldFinsetNs3.of_finset_lem_257 (hA'.product (hB.product hC))
  have hμt : (aux_sym_4778.aux_sym_250 t).sumDef_69 := NumberFieldFinsetNs3.of_finset_lem_257 (h_step_44549.product (hB.product hC))
  have aux_sym_5814 : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (aux_sym_4778.aux_sym_250 t).auxDef_13926 X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (aux_sym_4778.aux_sym_250 ((σ.A' \ A₁) ×ˢ B ×ˢ C)).auxDef_13926 X Y =
      (aux_sym_4778.aux_sym_250 s).auxDef_13926 X (fun ω => (Y ω, finsetDef_91 t ω)) := by
    intro α β X Y
    rw [← of_finset_lem_285 s t u aux_sym_1270 hu' X Y, h_step_24625, h_step_49314]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, aux_sym_269 P σ.n a = aux_sym_269 P σ.n a' → aux_sym_269 P n' a = aux_sym_269 P n' a' := by
    intro a ha a' ha' h
    rw [hn', iff_of_finset_lem_17 σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← aux_iff_lem_1639, h1, h2, h]
  have aux_sym_6395 : ∀ {γ : Type} (S : K × K × K → γ),
      (aux_sym_4778.aux_sym_250 t).auxDef_13926 (fun ω => ω.1) (fun ω => (S ω, aux_sym_269 P n' ω.1)) =
        (aux_sym_4778.aux_sym_250 t).auxDef_13926 (fun ω => ω.1) (fun ω => (S ω, aux_sym_269 P σ.n ω.1)) := by
    intro γ S
    refine FinsetNs5.aux_eq_lem_11052 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_step_22505 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, NumberFieldFinsetNs5.aux_eq_lem_6568 P hnn h.2⟩
    · intro ω hω ω' h_step_22505 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 h_step_22505).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (aux_sym_4778.aux_sym_250 t).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P n' ω.1) =
      (aux_sym_4778.aux_sym_250 t).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) := by
    refine FinsetNs5.aux_eq_lem_11052 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_step_22505 h
      exact NumberFieldFinsetNs5.aux_eq_lem_6568 P hnn h
    · intro ω hω ω' h_step_22505 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 h_step_22505).1 h
  have h_step_7159 : σ.aux_sym_7170 P B C - AuxNs343.aux_sym_181 σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (AuxNs343.aux_sym_7170 P B C) =
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) -
        (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1), finsetDef_91 t ω))) +
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), finsetDef_91 t ω))) := by
    rw [← aux_sym_5814, ← aux_sym_5814]
    simp only [AuxNs343.aux_sym_181, AuxNs343.aux_sym_7170, AuxNs343.aux_decl_3]
    rw [aux_sym_6395 (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := log_le_lem_433 hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) (finsetDef_91 t)
  have hb2 := log_le_lem_433 hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (finsetDef_91 t)
  have h_step_9445 := NumberFieldFinsetNs6.aux_le_lem_6075 P A B C σ _ _ ε hε.le aux_sym_5024 hnc (by rw [h_step_7159]; linarith)
  rw [h_step_7159] at h_step_9445
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have h_step_47910 : σ.aux_sym_3103 P B C - AuxNs343.aux_sym_181 σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (AuxNs343.aux_sym_3103 P B C) =
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) -
        (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1) (fun ω => (aux_sym_269 P σ.n ω.1, finsetDef_91 t ω))) +
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) -
        (t₁ * (aux_sym_4778.aux_sym_250 t).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P n' ω.2.1) +
          t₂ * (aux_sym_4778.aux_sym_250 u).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1))) +
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, finsetDef_91 t ω))) +
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, finsetDef_91 t ω))) +
      ((aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), finsetDef_91 t ω))) := by
    rw [← aux_sym_5814, ← aux_sym_5814, ← aux_sym_5814, ← aux_sym_5814]
    simp only [AuxNs343.aux_sym_181, AuxNs343.aux_sym_3103, AuxNs343.aux_decl_3]
    rw [hdet']
    ring
  have hc1 := log_le_lem_433 hE _ hμ (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) (finsetDef_91 t)
  have hc3 := log_le_lem_433 hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (finsetDef_91 t)
  have h_step_8279 := log_le_lem_433 hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (finsetDef_91 t)
  have h_step_21260 := log_le_lem_433 hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (finsetDef_91 t)
  have aux_sym_6991 := aux_lem_26523 σ.A' B C hA' hC (fun b => b) (fun b => aux_sym_269 P σ.n b)
  have h_step_54428 := aux_lem_26523 A₁ B C h_step_44549 hC (fun b => b) (fun b => aux_sym_269 P n' b)
  have aux_sym_2954 := aux_lem_26523 σ.A' B C hA' hC (fun b => auxDef_1106 q (σ.n q + g) b) (fun b => aux_sym_269 P σ.n b)
  have h_step_18124 : t₂ * (aux_sym_4778.aux_sym_250 u).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) =
      t₂ * (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | aux_sym_8036
    · simp [ht₂, he]
    · rw [aux_lem_26523 (σ.A' \ A₁) B C aux_sym_8036 hC (fun b => b) (fun b => aux_sym_269 P σ.n b)]
  have hμB : (aux_sym_4778.aux_sym_250 B).sumDef_69 := NumberFieldFinsetNs3.of_finset_lem_257 hB
  have h_step_6781 : (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P σ.n b) -
      (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P n' b) =
      (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => auxDef_1106 q (σ.n q + g) b) (fun b => aux_sym_269 P σ.n b) := by
    have c1 := (hE (aux_sym_4778.aux_sym_250 B) (fun b => b) (fun b => aux_sym_269 P σ.n b) (fun b => auxDef_1106 q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (aux_sym_4778.aux_sym_250 B) (fun b => auxDef_1106 q (σ.n q + g) b) (fun b => aux_sym_269 P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (aux_sym_4778.aux_sym_250 B) (fun b => auxDef_1106 q (σ.n q + g) b) (fun b => (aux_sym_269 P σ.n b, b))
      (fun b => auxDef_1106 q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have aux_sym_2220 := FinsetNs5.aux_eq_lem_1209 (aux_sym_4778.aux_sym_250 B) (fun b => b) (fun b => auxDef_1106 q (σ.n q + g) b)
      (fun b => aux_sym_269 P σ.n b)
    have cg : (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => (aux_sym_269 P σ.n b, auxDef_1106 q (σ.n q + g) b)) =
        (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P n' b) := by
      refine FinsetNs5.aux_eq_lem_11052 hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', iff_of_finset_lem_17 σ.n hq hg]
        exact ⟨h.1, (aux_iff_lem_1639 q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', iff_of_finset_lem_17 σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (aux_iff_lem_1639 q _ b b').2 h.2⟩
    linarith
  have h_step_42367 : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq h_step_49142]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => auxDef_1106 q (σ.n q + g) a = x₀ (aux_sym_269 P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have h_step_8519 := (hE (aux_sym_4778.aux_sym_250 B) (fun b => auxDef_1106 q (σ.n q + g) b) (fun b => aux_sym_269 P σ.n b)
    (fun b => b) hμB).1
  have aux_sym_799 : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ h_step_16873]; exact hx₀
  show (aux_sym_4778.aux_sym_250 s).auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + g) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) ≤ _
  rw [aux_sym_2954]
  rw [h_step_47910, h_step_18124, h_step_54428, aux_sym_6991] at h_step_9445
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => auxDef_1106 q (σ.n q + g) b) (fun b => aux_sym_269 P σ.n b)
  have h_step_12338 : t₁ * H ≤ (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P σ.n b) -
      (t₁ * (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P n' b) +
        t₂ * (aux_sym_4778.aux_sym_250 B).auxDef_13926 (fun b => b) (fun b => aux_sym_269 P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← h_step_6781]
    ring_nf
    linarith
  have h_step_49022 : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right aux_sym_799 h_step_8519
  nlinarith [hc1.1, hc3.1, h_step_8279.1, h_step_21260.1, hb1.2, hb2.2]

end AuxNs3019.AuxNs6261.NumberFieldLogNs
