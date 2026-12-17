import Proofs.NumberField.NumberFieldPlaceMvpoly138
import Proofs.WittVector.WittNumberFieldPlace27

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead matrixDef_112)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def placeMatrixFinsetDef (d : aux_sym_3910 F s r) (k θ g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.AuxNs32 g ∧ aux_sym_6738 𝓛 c d.x V A ∧ (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ numberFieldPlaceMatrixDef_11 d.x V (d.J / k) ∧
  (∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  placeFinrankLogDef_5 d.K d.D d.W d.x d.J d.u d.aux_sym_6518 d.κ₁ S ∧
  placeMatrixDetDef_7 d.x V (fun w => matrixDef_245 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = aux_sym_217 0 2 g

def detDef_10 (d : aux_sym_3910 F s r) (g : ℕ) (ch : AuxStruct183 s r φ) : Prop :=
  (∀ f, (ch.shape f).auxDef_3529 d.W) ∧
  (∀ κ, κ.auxDef_3529 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.aux_sym_288 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ aux_sym_217 0 2 g * ht (d.x ch.l₁)

def aux_decl_52 (d : aux_sym_3910 F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def aux_sym_3910.aux_sym_5421 (d : aux_sym_3910 F s r) [Fintype φ] (ch : AuxStruct183 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_23 ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)))
end Hyp

def numberFieldPlaceFinsetDef_4 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    aux_sym_3910 F s r → ℕ → ℕ → ℕ → AuxStruct183 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : aux_sym_3910 F s r)
    (k θ g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : AuxStruct183 s r φ), placeMatrixFinsetDef d k θ g 𝓛 c V A S → detDef_10 d g ch → P F s r φ d k θ g ch S

def AuxNs4746 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : aux_sym_3910 F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixDef_226 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.aux_sym_288 (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def auxDef_4995 : Prop := auxDef_8382 → numberFieldSumDef_3 (aux_sym_217 0 1) → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.aux_sym_8509 ch).AuxNs4519 d.W d.T θ (aux_sym_217 0 2 g)

def AuxNs6493 : Prop := AuxNs277 → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.aux_sym_8509 ch).AuxNs1035 (d.aux_sym_77 ch e) d.D d.W d.T e d.t

def auxDef_11224 : Prop := AuxNs277 → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.aux_sym_8509 ch).AuxNs220 (d.aux_sym_77 ch e) (· ≠ 0)

def AuxNs4299 : Prop := auxDef_8382 → numberFieldSumDef_3 (aux_sym_217 0 1) → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.aux_sym_8509 ch).auxDef_273 (d.aux_sym_77 ch e) (ht · ≤ aux_sym_217 0 2 g * d.J)

def AuxNs2585 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : aux_sym_3910 F s r) (k θ g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : AuxStruct183 s r φ), placeMatrixFinsetDef d k θ g 𝓛 c V A S →
  detDef_10 d g ch → ∀ e i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) (d.aux_sym_77 ch e) i = 0

def placeDef_32 : Prop := matrixDef_112 → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.aux_sym_8509 ch).aux_sym_201 (d.aux_sym_77 ch e) j (d.placeDef_23 ch w) i) ≤ 1

def AuxNs1958 : Prop := matrixDef_112 → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.aux_sym_8509 ch).aux_sym_201 (d.aux_sym_77 ch e) j (d.placeDef_4 ch w) i) ≤ 1

def finrankDef_4 : Prop := matrixDef_112 → AuxNs277 → numberFieldPlaceFinsetDef_4
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), aux_decl_52 d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_37 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * aux_sym_7889 F)) ≤ d.aux_sym_5421 ch j

def logSumDef_21 : Prop := numberFieldPlaceFinsetDef_4 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_37 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * aux_sym_7889 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.aux_decl_196 j * d.logDef_37

def AuxNs3639 : Prop := matrixDef_112 → AuxNs277 → finrankDef_4 → logSumDef_21 → AuxNs2850 →
  numberFieldPlaceFinsetDef_4 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ numberFieldPlaceLogDef_2 ((d.aux_sym_77 ch e).β (some j)) (d.placeDef_23 ch) (d.placeDef_4 ch)

def finrankDef_67 : Prop := numberFieldPlaceFinrankDef_2 → numberFieldPlaceFinsetDef_4 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ numberFieldPlaceLogDef_2 ((d.aux_sym_77 ch e).β none) (d.placeDef_23 ch) (d.placeDef_4 ch)

def AuxNs1026 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.One (matrixDef_112)

theorem aux_lem_10971 (hz : numberFieldMatrixDef_2) (hh : AuxNs6795)
    (hb : AuxNs1026) (hfc : AuxNs4746) (hn : auxDef_4995) (hfi : AuxNs6493)
    (hu : auxDef_11224) (he : AuxNs4299) (hrel : AuxNs2585) (hinf : placeDef_32)
    (hfin : AuxNs1958) (aux_sym_10391 : AuxNs3639) (hg : finrankDef_4) (hm : logSumDef_21)
    (hx : AuxNs2850) (aux_sym_9899 : finrankDef_67) (h_step_34659 : numberFieldPlaceFinrankDef_2) : auxDef_1146 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u aux_sym_6518 κ₁ S ν L hk hs hK h_step_24382
    h_step_33947 hKW hθ hT h_step_53399 hL h_step_31185 aux_sym_5952 hxJ aux_sym_4750 h_step_3948 h_step_25894 aux_sym_2099 h_step_48636
  obtain ⟨h_step_5822, hsg, h_step_35628⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_step_33947 hKW hT h_step_53399 aux_sym_5952
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg h_step_35628 (Nat.cast_nonneg _)) h_step_31185.ne_zero h_step_31185.dual)
      aux_sym_4750
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_step_5822 hsg h_step_31185 h_step_3948 aux_sym_5952 aux_sym_4750
  let d : aux_sym_3910 F s r := ⟨K, D, W, T, y, aux_sym_217 0 2 g, J, x, ν, L, u, aux_sym_6518, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_step_31185.ne_zero h_step_31185.dual aux_sym_2099.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_step_3829, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have h_step_26446 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : AuxNs38 (Fin s ⊕ Fin r)).auxDef_3529 W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have aux_sym_8036 : Nonempty φ := ⟨(hsurj _ h_step_26446 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : AuxNs38 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.auxDef_3529 W then (hsurj κ' h τ').choose else Classical.choice aux_sym_8036
  let ch : AuxStruct183 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : placeMatrixFinsetDef d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_step_24382, h_step_33947, hKW, hθ, hT, h_step_53399, hL, h_step_31185, aux_sym_5952, hxJ, aux_sym_4750, h_step_3948, h_step_25894, aux_sym_2099, h_step_48636,
      rfl⟩
  have hc : detDef_10 d g ch := by
    refine ⟨h_step_3829, fun κ' h τ' => ?_, hπ, hl₁⟩
    have h_step_22216 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.auxDef_3529 W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [h_step_22216]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.aux_sym_8509 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.aux_sym_77 ch e, d.placeDef_23 ch, d.placeDef_4 ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact aux_sym_9899 h_step_34659 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact aux_sym_10391 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391

def auxDef_14042 : Prop := auxDef_8382 → logSumDef_21

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391

def AuxNs4103 : Prop := auxDef_8382 → placeDef_32

def auxDef_4953 : Prop := auxDef_8382 → finrankDef_4

def auxDef_777 : Prop := auxDef_8382 → AuxNs3639

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_24064 (hz : numberFieldMatrixDef_2) (hh : AuxNs6795)
    (hb : AuxNs1026) (hfc : AuxNs4746) (hn : auxDef_4995) (hfi : AuxNs6493)
    (hu : auxDef_11224) (he : AuxNs4299) (hrel : AuxNs2585) (hinf : AuxNs4103)
    (hfin : AuxNs1958)
    (aux_sym_10391 : auxDef_777) (hg : auxDef_4953) (hm : auxDef_14042) (hx : AuxNs2850)
    (aux_sym_9899 : finrankDef_67) (h_step_34659 : numberFieldPlaceFinrankDef_2) : auxDef_1146 := fun hF =>
  aux_lem_10971 hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (aux_sym_10391 hF) (hg hF) (hm hF) hx aux_sym_9899 h_step_34659 hF

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

def numberFieldFinrankLogDef_109 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      numberFieldFinrankLogDef_10 B k

def auxDef_8155 : Prop := ∀ r n : ℕ,
  numberFieldFinrankLogDef_109 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def auxDef_5640 : Prop := numberFieldDef_42 → auxDef_8382 → numberFieldDef_146 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d
  3)) →
  numberFieldMvpolyFinrankDef_15 → AuxNs1516 → auxDef_8155

theorem aux_lem_16025 (h : auxDef_8155) : SharpInequalityFixedDegreeInternal := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [numberFieldFinrankLogDef_10, numberFieldFinrankLogDef_102, discr_rat] using this

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
  aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

def auxDef_10055 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def auxDef_12947 (d L : ℕ) : ℕ := aux_sym_217 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def auxDef_11820 (d n L : ℕ) : ℕ := auxDef_4299 (aux_sym_5167.One.aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def auxDef_1145 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => aux_sym_217 d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ auxDef_11820 d n L * (auxDef_12947 d L + 1) ^ (d + 1) *
      auxDef_1145 d n s (L + auxDef_10055 d)

def aux_sym_8960 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ auxDef_11820 d n L) (aux_sym_8960 d n s (L + auxDef_10055 d))

def AuxNs5004 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : AuxNs455 σ r) (g g' : ℕ), g ≤ g' → 𝓛.AuxNs32 g →
  𝓛.AuxNs32 g'

def AuxNs5209 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : AuxNs455 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.AuxNs32 0 ∧ aux_decl_136 c = 1 ∧ ∀ a, auxDef_13735 𝓛 c a

def auxDef_5624 : Prop := ∀ d b : ℕ, b ≤ aux_sym_217 d 3 b

def auxDef_470 : Prop := ∀ d b b' : ℕ, b ≤ b' → aux_sym_217 d 3 b ≤ aux_sym_217 d 3 b'

def auxDef_4713 : Prop := ∀ d L : ℕ, (auxDef_12947 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + auxDef_10055 d)

def AuxNs1782 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.AuxNs32 (2 ^ 2 ^ L) → auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  (2 ^ 2 ^ auxDef_11820 d n L : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ auxDef_11820 d n L) k) ≤
    ht x₀ →
  ∃ (h_step_9654 : AuxNs455 (Fin d) 0) (c' : h_step_9654.γ → k), h_step_9654.s = s ∧ h_step_9654.AuxNs32 (2 ^ 2 ^ (L + auxDef_10055 d)) ∧
    auxDef_13735 h_step_9654 c' (aux_sym_10132 k d x₀) ∧ aux_decl_136 c' ≤ ((auxDef_12947 d L + 1) ^ (d + 1) : ℕ) *
      aux_decl_136 c

def numberFieldFinrankDef_102 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.AuxNs32 (2 ^ 2 ^ L) → auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  (auxDef_1145 d n s L : ℝ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (aux_sym_8960 d n s L) k) ≤ ht x₀ → False

def numberFieldFinrankLogDef_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ ∧ Y < ht x₀

def auxDef_12984 : Prop := ∀ r n : ℕ,
  numberFieldFinrankLogDef_109 r n (2 * auxDef_1145 r n r (r + n + 2)) (aux_sym_8960 r n r (r + n + 2))

def auxDef_7672 : Prop := ∀ d n s L : ℕ,
  auxDef_1145 d n s L ≤ 2 ^ 2 ^ (auxDef_11820 d n (L + (s + 1) * auxDef_10055 d) + s + 2)

def AuxNs5530 : Prop := ∀ d n s L : ℕ, aux_sym_8960 d n s L ≤ 2 ^ auxDef_11820 d n (L + s *
  auxDef_10055 d)

def auxDef_9236 : Prop := ∀ d n : ℕ, 1 ≤ d →
  auxDef_11820 d n (d + n + 2 + (d + 1) * auxDef_10055 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def auxDef_5962 : Prop := auxDef_8382 → auxDef_5624
def auxDef_3378 : Prop := auxDef_8382 → auxDef_470
def auxDef_3757 : Prop := auxDef_8382 → auxDef_4713
def AuxNs808 : Prop := numberFieldDef_42 → numberFieldDef_146 → AuxNs1516 → auxDef_5624 → auxDef_4713 →
  AuxNs5004 → AuxNs1782
def auxDef_8206 : Prop := numberFieldDef_42 → auxDef_5624 → AuxNs1782 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d 3)) →
  numberFieldMvpolyFinrankDef_15 → numberFieldFinrankDef_102
def auxDef_2015 : Prop := numberFieldDef_42 → AuxNs5209 → AuxNs5004 → numberFieldFinrankLogDef_11 →
  numberFieldFinrankDef_102 →
  auxDef_12984
def auxDef_5349 : Prop := auxDef_470 → auxDef_4713 → auxDef_7672
def auxDef_10268 : Prop := numberFieldDef_42 → auxDef_12984 → auxDef_7672 → AuxNs5530 →
  auxDef_9236 →
  auxDef_8155

end aux_sym_5167.AuxNs1036

end
