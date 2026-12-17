module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.NumberField.NumberFieldFinsetListEq
public import Proofs.NumberField.NumberFieldFinsetEq
public import Proofs.Finset.FinsetEq7
public import Proofs.Finset.FinsetSumEq10
public import Proofs.Finset.FinsetSumEq7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldFinsetNs3
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem aux_iff_lem_955 (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    aux_sym_269 P (Function.update n q (n q + 1)) a = aux_sym_269 P (Function.update n q (n q + 1)) a' ↔
      aux_sym_269 P n a = aux_sym_269 P n a' ∧ a - a' ∈ AuxNs6555.auxDef_11150 q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨NumberFieldFinsetNs5.aux_eq_lem_6568 P hle h, ?_⟩
    have h' := congrFun h q
    rw [AuxNs6555.iff_of_finset_lem_59 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [AuxNs6555.iff_of_finset_lem_59 q' _ a a' hq']
      by_cases h_step_55426 : q' = q
      · subst h_step_55426
        simpa using hx
      · have h' := congrFun h q'
        rw [AuxNs6555.iff_of_finset_lem_59 q' _ a a' hq'] at h'
        simpa [Function.update_of_ne h_step_55426] using h'
    · simp [aux_sym_269, hq']

theorem aux_eq_lem_15977 (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : aux_sym_269 P n a = aux_sym_269 P n a') :
    aux_sym_269 P n (s - a) = aux_sym_269 P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [AuxNs6555.iff_of_finset_lem_59 q _ _ _ hq]
    have h' := congrFun h q
    rw [AuxNs6555.iff_of_finset_lem_59 q _ a a' hq] at h'
    have := (AuxNs6555.auxDef_11150 q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [aux_sym_269, hq]

abbrev auxDef_3664 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ AuxNs6555.auxDef_11150 q (n q + 1) :=
  QuotientAddGroup.mk a

theorem aux_iff_lem_582 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    auxDef_3664 n q a = auxDef_3664 n q a' ↔ a - a' ∈ AuxNs6555.auxDef_11150 q (n q + 1) := by
  rw [auxDef_3664, auxDef_3664, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (AuxNs6555.auxDef_11150 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (AuxNs6555.auxDef_11150 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem aux_lem_33310 {Ω β : Type} (hL : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.auxDef_13926 a (fun ω => (Y₀ ω, aux_sym_269 P n (a ω))) -
        μ.auxDef_13926 a (fun ω => (Y₀ ω, aux_sym_269 P (Function.update n q (n q + 1)) (a ω))) =
      μ.auxDef_13926 (fun ω => auxDef_3664 n q (a ω)) (fun ω => (Y₀ ω, aux_sym_269 P n (a ω))) := by
  set x : Ω → K ⧸ AuxNs6555.auxDef_11150 q (n q + 1) := fun ω => auxDef_3664 n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, aux_sym_269 P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, aux_sym_269 P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.auxDef_13926 a Y = μ.auxDef_13926 (fun ω => (a ω, x ω)) Y := by
    refine FinsetNs5.aux_eq_lem_7703 hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.auxDef_13926 a (fun ω => (Y ω, x ω)) = μ.auxDef_13926 a Y' := by
    refine FinsetNs5.aux_eq_lem_11052 hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (aux_iff_lem_955 P n hq _ _).2 ⟨h.1.2, (aux_iff_lem_582 n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (aux_iff_lem_955 P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (aux_iff_lem_582 n q _ _).2 hr.2⟩
  linarith

theorem of_finset_lem_257 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (aux_sym_4778.aux_sym_250 s).sumDef_69 := by
  refine ⟨fun _ => by simp [aux_sym_4778.aux_sym_250], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [aux_sym_4778.aux_sym_250, this]

theorem aux_eq_lem_4416 {Ω₁ Ω₂ : Type} (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) (E : Ω₁ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => E ω.1) = μ₁.aux_sym_10912 E := by
  rw [FinsetSumNs13.sum_eq_lem_496]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem aux_eq_lem_1157 {Ω₁ Ω₂ : Type} (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (E : Ω₂ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => E ω.2) = μ₂.aux_sym_10912 E := by
  rw [FinsetSumNs13.sum_eq_lem_496]
  unfold aux_sym_4778.aux_sym_10912
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem aux_eq_lem_11454 {Ω α β : Type} (hL : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β) :
    μ.auxDef_13926 X Y = μ.auxDef_13926 X (fun ω => ((), Y ω)) :=
  FinsetNs5.aux_eq_lem_11052 hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem lt_of_finset_lem_14 (hL : logDef_2) {ε κ κ' : ℝ} (hA : auxDef_9440 ε κ) (A B C : Finset K) (σ : AuxNs343 K)
    (R₀ : ℕ) (hσ : σ.auxDef_8551 P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((aux_sym_4778.aux_sym_250 σ.A').aux_decl_100 (aux_sym_4778.aux_sym_250 B)).aux_decl_2 fun ω => (ω.1 + ω.2, aux_sym_269 P σ.n ω.1)).aux_sym_10912
      fun p => p.1.1 - p.2.1 ∉ AuxNs6555.auxDef_11150 q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := aux_sym_4778.aux_sym_250 σ.A'
  set μ₂ := aux_sym_4778.aux_sym_250 B
  set L := aux_sym_4778.aux_sym_250 (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.sumDef_69 := of_finset_lem_257 hσ.1.2.1
  have h₂ : μ₂.sumDef_69 := of_finset_lem_257 hB
  have h_step_50477 : (μ₁.aux_decl_100 μ₂).sumDef_69 := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := aux_eq_lem_4416 μ₁ μ₂ h₂ (fun _ => True)
    simp only [aux_sym_4778.aux_sym_10912, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have h_step_4187 : L.sumDef_69 := of_finset_lem_257 (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, aux_sym_269 P n ω.1) with hW
  set x : K → K ⧸ AuxNs6555.auxDef_11150 q (n q + 1) := auxDef_3664 n q with hx
  have hlt := NumberFieldFinsetNs6.aux_lem_4622 P A B C σ ε κ' R₀ hσ hq
  have h_step_19785 : σ.aux_sym_7170 P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : AuxNs343 K).aux_sym_7170 P B C =
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => x ω.1) W := by
    have e₁ : L.auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P n ω.1)) =
        (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2, aux_sym_269 P n ω.1)) :=
      FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _ fun E =>
        FinsetSumNs2.eq_of_finset_lem_66 σ.A' B C hC fun aux_sym_1303 => E (aux_sym_1303.1, (aux_sym_1303.1 + aux_sym_1303.2, aux_sym_269 P n aux_sym_1303.1))
    have e₂ : L.auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P n' ω.1)) =
        (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2, aux_sym_269 P n' ω.1)) :=
      FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _ fun E =>
        FinsetSumNs2.eq_of_finset_lem_66 σ.A' B C hC fun aux_sym_1303 => E (aux_sym_1303.1, (aux_sym_1303.1 + aux_sym_1303.2, aux_sym_269 P n' aux_sym_1303.1))
    have e₃ := aux_lem_33310 P hL h_step_50477 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [AuxNs343.aux_sym_7170, AuxNs343.aux_decl_3]
    linarith
  have h_step_47910 : σ.aux_sym_3103 P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : AuxNs343 K).aux_sym_3103 P B C =
      μ₁.auxDef_13926 x (aux_sym_269 P n) + μ₂.auxDef_13926 x (aux_sym_269 P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P m ω.1) = μ₁.auxDef_13926 (fun a => a) (aux_sym_269 P m) :=
      fun m => FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _ fun E => by
        rw [FinsetSumNs2.eq_of_finset_lem_66 σ.A' B C hC fun aux_sym_1303 => E (aux_sym_1303.1, aux_sym_269 P m aux_sym_1303.1)]
        exact aux_eq_lem_4416 μ₁ μ₂ h₂ fun a => E (a, aux_sym_269 P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P m ω.2.1) = μ₂.auxDef_13926 (fun b => b) (aux_sym_269 P m) :=
      fun m => FinsetSumNs2.aux_eq_lem_4977 _ _ _ _ _ _ fun E => by
        rw [FinsetSumNs2.eq_of_finset_lem_66 σ.A' B C hC fun aux_sym_1303 => E (aux_sym_1303.2, aux_sym_269 P m aux_sym_1303.2)]
        exact aux_eq_lem_1157 μ₁ μ₂ h₁ fun b => E (b, aux_sym_269 P m b)
    have aux_sym_10896 := aux_lem_33310 P hL h₁ n hq (fun a => a) (fun _ => ())
    have aux_sym_8738 := aux_lem_33310 P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← aux_eq_lem_11454 hL h₁, ← aux_eq_lem_11454 hL h₁, ← aux_eq_lem_11454 hL h₁] at aux_sym_10896
    rw [← aux_eq_lem_11454 hL h₂, ← aux_eq_lem_11454 hL h₂, ← aux_eq_lem_11454 hL h₂] at aux_sym_8738
    simp only [AuxNs343.aux_sym_3103, AuxNs343.aux_decl_3]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have aux_sym_6395 : (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (aux_sym_269 P n ω.1, aux_sym_269 P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : aux_sym_269 P n ω.2 = aux_sym_269 P n ω'.2 := by
      rw [hb, hb', h.1]
      exact aux_eq_lem_15977 P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, auxDef_3664, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have aux_sym_398 : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ AuxNs6555.auxDef_11150 q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, aux_iff_lem_582])
  by_contra hle
  push Not at hle
  rw [← aux_sym_398] at hle
  have h_step_32148 := hA μ₁ μ₂ x (aux_sym_269 P n) x (aux_sym_269 P n) W h₁ h₂ aux_sym_6395 hle
  rw [← h_step_19785, ← h_step_47910] at h_step_32148
  linarith

end AuxNs3019.AuxNs6261.NumberFieldFinsetNs3
