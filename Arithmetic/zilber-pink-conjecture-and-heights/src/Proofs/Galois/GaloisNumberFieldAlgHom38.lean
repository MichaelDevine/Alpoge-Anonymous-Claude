module
public import Proofs.Galois.GaloisNumberFieldAlgHom36
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Measure.MeasureGaloisNumberFieldLe358

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : aux_sym_6503} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.aux_sym_9833.Field.AuxNs305.AuxNs423.of_alg_hom_lem_14 (C : AuxNs423 g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    AuxNs5949 n (C.S r τ').aux_sym_3831 :=
  (C.S r τ').aux_lem_32991 fun i => C.aux_sym_1246 r τ' i

theorem _root_.aux_sym_9833.Field.AuxNs305.AuxNs423.aux_eq_zero_lem_899 (C : AuxNs423 g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').aux_sym_3831 = 0 := by
  funext m μ
  unfold AuxNs38.aux_sym_3831
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.aux_sym_6420 τ' i, if_neg (by omega)]

section AuxNs5963
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def aux_sym_225 (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem aux_eq_lem_16346 {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.optionDef_5 r (G.aux_sym_225 r hr j) = j := by
  unfold aux_sym_225
  split_ifs with h1 h2 h3 <;> simp [optionDef_5] <;> omega

theorem aux_eq_lem_6698 (C : AuxNs423 g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.nnrealOptionDef_2 C r (G.aux_sym_225 r hr j, τ') = (C.S (G.n - j) τ').aux_sym_3831 := by
  unfold nnrealOptionDef_2
  by_cases hj : j ≤ G.n
  · rw [G.aux_eq_lem_16346 hr hj]
  · have h : G.optionDef_5 r (G.aux_sym_225 r hr j) = G.n := by
      unfold aux_sym_225
      split_ifs with h1 h2 h3 <;> simp [optionDef_5] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem aux_lem_32138 {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.aux_sym_225 r hr i = G.aux_sym_225 r hr j) :
    i = j := by
  rw [← G.aux_eq_lem_16346 hr hi, ← G.aux_eq_lem_16346 hr hj, h]

theorem eq_of_option_lem_46 {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.optionDef_5 r α < G.n) :
    G.aux_sym_225 r hr (G.optionDef_5 r α) = α := by
  rcases α with _ | a | b
  · simp [optionDef_5, aux_sym_225]
  · have := a.2
    simp [optionDef_5, aux_sym_225, a.2]
  · have := b.2
    simp only [optionDef_5] at hα ⊢
    unfold aux_sym_225
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem aux_lem_17867 {k : ℕ} (hk : k < G.n) : AuxNs2909 (G.X k) := by
  have h1 := aux_sym_1069.aux_sym_9113 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω))) G.aux_sym_4795
  exact (aux_iff_lem_1763.1 h1).1 ⟨k, hk⟩

end AuxNs5963

theorem eq_of_nnreal_lem_480 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.AuxStruct96 ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.AuxStruct96 ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem of_exp_log_lem_5 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (C : AuxNs423 g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.AuxStruct96 sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.aux_sym_9065 ≤ sc.T) (hω : w.AuxStruct101 sc.ω)
    (Z : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)) (aux_sym_5944 : ∀ i ∈ s, AuxNs2909 (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → aux_sym_1797 → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.aux_sym_225 r hr (cd i)) = w.algHomDef_175 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.aux_sym_9065 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.AuxNs6522 sc (G.nnrealOptionDef_2 C r) V (aux_sym_4518 s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (aux_sym_5944 i₀ hi₀))
  have h_step_43967 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.aux_decl_33 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_step_43967] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.aux_sym_225 r hr (cd i), lb i)
  have aux_sym_7719 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.aux_lem_32138 hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.nnrealOptionDef_2 C r α = 0 := by
    intro α hα
    by_cases h : G.optionDef_5 r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.eq_of_option_lem_46 hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.optionDef_5 r α.1) α.2).aux_sym_3831 = 0
      rw [show G.n - G.optionDef_5 r α.1 = 0 by omega]
      exact C.aux_eq_zero_lem_899 _
  have ha : ∀ α, AuxNs5949 sc.n (G.nnrealOptionDef_2 C r α) := fun α => C.of_alg_hom_lem_14 _ _
  let J' : ∀ i, w.AuxStruct96 sc.ω (e i).2 (q i) sc.n (G.nnrealOptionDef_2 C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.AuxStruct96 sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.aux_eq_lem_6698 C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => eq_of_nnreal_lem_480 (G.aux_eq_lem_6698 C hr (cd i) (lb i)).symm (J i)
  have key := w.of_exp_log_lem_4 (sc := sc) s hcard (by nlinarith) e aux_sym_7719 (G.nnrealOptionDef_2 C r) ha0 ha J' hω hε₀ Z aux_sym_5944 V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ h_step_13977 (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end aux_sym_9833.Field.AuxNs6046
