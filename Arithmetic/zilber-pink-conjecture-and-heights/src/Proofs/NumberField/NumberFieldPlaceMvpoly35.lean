import Proofs.NumberField.NumberFieldMvpolyPoly8
import Proofs.NumberField.NumberFieldPlaceMvpoly6

noncomputable section
namespace aux_sym_5167.AuxNs409
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module V V.AuxNs417

def auxDef_7287 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    matrixDef_211 Λ x v p.1.1 p.1.2

def numberFieldFinrankLogDef_65 (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.AuxNs327 x v → good F x → S.aux_sym_6190 e x ∨
      auxDef_7287 S Λ x v ≤ ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) + ε * ∑ k, numberFieldDef_113 S.β x k + numberFieldIdealLogDef_6 S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def auxDef_2508 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), numberFieldFinrankLogDef_65 S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, numberFieldMvpolyMatrixDef_3 True 𝒟 e (fun n d => a + b * C n d) C

def AuxNs1869 : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.auxDef_12805 lead → numberFieldFinrankLogDef_65 S Λ 𝒟 a b ε fun _ _ x => S.auxDef_3065 lead x) →
    numberFieldFinrankLogDef_65 S Λ 𝒟 a b ε fun _ _ _ => True

def numberFieldPlaceFinrankDef_67 : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.auxDef_12805 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.AuxNs327 x v → S.auxDef_3065 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (a w) t ≠ 0) ∧
      (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (b w) t ≠ 0) ∧
      auxDef_7287 S Λ x v ≤ aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b +
        ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) + numberFieldIdealLogDef_6 S.β Λ x + c * finrank ℚ F

def numberFieldPlaceFinrankDef_61 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.AuxNs400 lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : AuxStruct13 M.P.K F), S.AuxNs327 x v → S.auxDef_3065 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (a w) t ≠ 0) →
        (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (b w) t ≠ 0) →
        aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def auxDef_5002 : Prop := ∀ 𝒟 err, numberFieldFinrankFinsetDef_17 𝒟 err → numberFieldPlaceFinrankDef_61 𝒟 err

def auxDef_8704 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → S.AuxNs116 lead) →
  numberFieldPlaceFinrankDef_67 → numberFieldSumDef_17 → auxDef_6606 → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    numberFieldPlaceFinrankDef_61 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.auxDef_12805 lead →
      numberFieldFinrankLogDef_65 S Λ 𝒟 a b ε fun _ _ x => S.auxDef_3065 lead x

def auxDef_5765 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), numberFieldFinrankFinsetDef_17 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, numberFieldMvpolyMatrixDef_3 True 𝒟 e (fun n d => a + b * C n d) C

theorem aux_lem_24459 (aux_sym_7596 : auxDef_2508) (normal : AuxNs1869) (aux_sym_7738 : numberFieldPlaceFinrankDef_67)
    (frames : auxDef_5002) (bound : auxDef_8704)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → S.AuxNs116 lead) (aux_sym_6661 : numberFieldSumDef_17)
    (euler : auxDef_6606) : auxDef_5765 := fun 𝒟 a b h =>
  aux_sym_7596 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering aux_sym_7738 aux_sym_6661 euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def AuxNs3439 : Prop := ∀ aux_sym_889 𝒟 e B C, numberFieldMvpolyMatrixDef_3 aux_sym_889 𝒟 e B C →
  numberFieldMvpolyFinrankDef_98 aux_sym_889 𝒟 (AuxNs336 e) (lift e B) (lift e C) ∧ finsetDef_166 aux_sym_889 𝒟 (AuxNs336 e) (lift e B) (lift e C)

theorem aux_lem_11626 (named : AuxNs3439) (aux_sym_3533 : auxDef_5765) (h : numberFieldFinrankFinsetDef_17 Set.univ fun C L => C * (1 + L)) :
    AuxNs409.auxDef_122 := by
  obtain ⟨e, C, hG⟩ := aux_sym_3533 Set.univ 0 1 (by simpa using h)
  have hG' : numberFieldMvpolyMatrixDef_3 True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem aux_lem_13400 (named : AuxNs3439) (aux_sym_3533 : auxDef_5765) (h : ∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => L + C) : aux_sym_6479 := by
  intro d
  obtain ⟨e, C, hG⟩ := aux_sym_3533 {d} 1 0 (by simpa using h d)
  have hG' : numberFieldMvpolyMatrixDef_3 True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem aux_lem_19710 (named : AuxNs3439) (plain : AuxNs6847) (comp : AuxNs5328) (h : computableDef_110) :
    AuxNs2938 :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem aux_lem_1495 (named : AuxNs3439) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : numberFieldMvpolyMatrixDef_3 True Set.univ e (fun n _ => B n) C) : aux_sym_10058 := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, finsetDef_171]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨AuxNs336 e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end aux_sym_5167.AuxNs409
