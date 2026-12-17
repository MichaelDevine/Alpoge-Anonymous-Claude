module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

namespace MvpolyPolyNs60

theorem of_mvpoly_poly_lem_7 {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => AuxNs3435.aux_sym_6714 h (hq.2 k)⟩

theorem aux_le_lem_3562 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold aux_sym_6031
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem aux_sym_351 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold aux_sym_6031
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem aux_le_lem_7328 {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem of_mvpoly_poly_lem_60 (aux_sym_5102 : mvpolyPolyAlgHomDef_23) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (h_step_39649 : AuxNs4315 b W)
    (hD : AuxNs4315 b D) (hP : AuxNs4315 b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (mvpolyPolyEvalDef_14 (algebraMap S S' ∘ c) t ϑ W = 0 →
        mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    aux_decl_773 (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := aux_sym_5102 γ ι s b W D P hW h_step_39649 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => AuxNs3435.aux_sym_6714 hB (AuxNs3435.aux_sym_10023 (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def mvpolyAlgHomCardDef_3 (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : cardDef_95 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.AuxNs315 c' t ϑ → ∑ l, aeval (𝒮.aux_sym_271 c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.aux_sym_271 c' t ϑ l * 𝒮.auxDef_7086 c' t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0) l) = 0

def AuxNs5239 (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : cardDef_95 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.AuxNs315 c' t ϑ → ∀ y, 𝒮.aux_sym_14 c' t ϑ I ≠ 0 →
    let v := 𝒮.auxDef_7086 c' t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.aux_sym_14 c' t ϑ I' / 𝒮.aux_sym_14 c' t ϑ I) (mvpolyFinsetCardDef_3 u b I l k) * v l ^ (k : ℕ) = 0

def AuxStruct203 : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (cardDef_95 γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), mvpolyAlgHomCardDef_3 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        AuxNs5239 𝒮 n b I l S S' c u t ϑ

theorem aux_iff_lem_2024 (S : Type) [Field S] [CharZero S] (c : γ → S) (u : cardDef_95 γ σ s r n → S) :
    (∀ j, AuxStruct203 𝒮 ρ n j S c u) ↔ mvpolyAlgHomDef_2 𝒮 ρ c n (aux_sym_4468 u) (mvpolyFinsetCardDef_3 u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm aux_sym_6589 l => h (.inr (b, I, l)) S' t ϑ hreg y hm aux_sym_6589⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ aux_sym_6589
      exact (h S' t ϑ hreg b).2 I y hm aux_sym_6589 l

end MvpolyPolyNs60

open MvpolyPolyNs60 in
theorem aux_lem_15795 : auxDef_12593 := by
  intro h_step_53332 aux_sym_5102 htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, h_step_54194, hconj⟩ := h_step_53332
  have hW : AuxNs4315 (G g) 𝒮.W :=
    of_mvpoly_poly_lem_7 ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (aux_le_lem_3562 hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := aux_le_lem_3562 hG (G g)
  have h_step_19583 : ∀ j, aux_decl_773 (AuxStruct203 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact of_mvpoly_poly_lem_60 aux_sym_5102 𝒮.W D P 𝒮.monic hW hD hP hB (mvpolyAlgHomCardDef_3 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact of_mvpoly_poly_lem_60 aux_sym_5102 𝒮.W D P 𝒮.monic hW hD hP hB (AuxNs5239 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using aux_le_lem_7328 hs ha
  exact h_step_54194 _ _ _ _ _ (aux_iff_lem_2024 𝒮 ρ n) (hmono _ _ _ _ _ (aux_sym_351 hG hK (G^[2] g)) (hconj _ _ _ _ _ h_step_19583))

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
