import Proofs.NumberField.NumberFieldMvpolyMatrix113

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One

def mvpolyAevalDef_59 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, aux_sym_388 g h → aeval y h = 0 → aeval w h = 0

abbrev auxDef_35 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def aux_sym_2944 {ι S : Type} {s s' r' : ℕ} (z : AuxNs4590 ι s s' r' S) : auxDef_35 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mvpolyDef_43 (ι : Type) (s s' r' : ℕ) : AuxNs4590 ι s s' r' (MvPolynomial (auxDef_35 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def auxDef_6097 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def auxDef_14122 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def auxDef_621 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def auxDef_4920 (N g W D l' : ℕ) : ℕ := 4 * (auxDef_14122 N W D l' + auxDef_621 N g + N * N + 4)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)

def AuxNs2748 : Prop := AuxNs3435 →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, AuxNs6360 e w (q f)) → aux_sym_388 g P →
      aux_sym_388 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    AuxNs6360 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def AuxNs5663 : Prop := AuxNs3435 →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  mvpolyAevalDef_59 (2 * (g + 1) * (card Ψ * e + 1)) y w → mvpolyAevalDef_59 g (Sum.elim y q) (Sum.elim w q')

def AuxNs1834 : Prop := AuxNs3435 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, aux_sym_388 g (M i j)) →
  (∀ i, aux_sym_388 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      AuxNs6360 ((card ι + 1) * (g + card ι + 1)) w (y j)

def AuxNs4422 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : AuxStruct121 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.auxDef_116 (z.map f) i = f (κ.auxDef_116 z i)) ∧ κ.aux_sym_363 (z.map f) = f (κ.aux_sym_363 z) ∧
    (∀ i, κ.aux_sym_201 (z.map f) i = Prod.map f (Prod.map f id) (κ.aux_sym_201 z i)) ∧
    κ.aux_sym_5421 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.aux_sym_5421 z D W l')

def AuxNs4064 : Prop := AuxNs3435 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : AuxStruct121 σ s s' r), s' ≤ card σ → κ.auxDef_3529 W →
  let z := mvpolyDef_43 (σ ⊕ Fin r) s s' r'
  let b := auxDef_14122 (card σ + r) W D l'
  (∀ i, aux_sym_388 b (κ.auxDef_116 z i)) ∧ aux_sym_388 b (κ.aux_sym_363 z) ∧
    (∀ i, aux_sym_388 b (κ.aux_sym_201 z i).1 ∧ aux_sym_388 b (κ.aux_sym_201 z i).2.1) ∧
    aux_sym_388 b (κ.aux_sym_5421 z D W l').1 ∧ aux_sym_388 b (κ.aux_sym_5421 z D W l').2.1

def AuxNs1189 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W}.Finite ∧
    Set.ncard {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W} ≤ auxDef_6097 (card σ + r) s' W

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One aux_sym_5167.V.AuxNs272
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

def auxDef_12751 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (auxDef_6097 N s' W + 1)

def auxDef_1545 (N g W D l' : ℕ) : ℕ :=
  100 * (auxDef_14122 N W D l' + auxDef_621 N g + 3) * (N + 1) ^ 2 * (auxDef_621 N g + g + 2)

def mvpolyDef_219 {σ : Type} {r : ℕ} (𝓛 : AuxNs455 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

section

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open aux_sym_5167.V.AuxNs391 aux_sym_5167.One

def auxDef_6105 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def AuxNs6678 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + auxDef_12751 N s' W ≤ auxDef_6105 a g ∧ auxDef_1545 N g W D l' ≤ auxDef_6105 a g ∧
    2 * (auxDef_4920 N g W D l' + 1) * (auxDef_12751 N s' W * auxDef_1545 N g W D l' + 1) ≤ auxDef_6105 a g ∧
    auxDef_6097 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ auxDef_6105 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        auxDef_6105 a g ∧
    auxDef_6105 a g ≤ aux_sym_6031 a g

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One
open Fintype (card)

namespace AuxNs4064

section Laws
variable {ι : Type} (hB : AuxNs3435)
include hB

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem mvpoly_lem_226 (i : ι) : aux_sym_388 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem mvpoly_lem_56 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_388 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial ι ℤ) := by
  simpa using mvpoly_lem_56 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial ι ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem aux_lem_33424 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem aux_lem_9332 {g : ℕ} {P : MvPolynomial ι ℤ} (h : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem of_mvpoly_matrix_lem_31 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, aux_sym_388 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : aux_sym_388 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact aux_sym_6714 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : AuxNs3435)
include hB

theorem aux_lem_33072 (κ : AuxStruct121 σ s s' r) (hL : κ.auxDef_3529 W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    aux_sym_388 (W + 2) (κ.aux_sym_4531 (mvpolyDef_43 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, aux_sym_388 1 (Fin.append ((mvpolyDef_43 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (auxDef_35 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact mvpoly_lem_226 hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact aux_sym_413 hB 1
      · exact mvpoly_lem_83 hB 1
  have he : ∀ l, aux_sym_388 W ((κ.e l : ℤ) : MvPolynomial (auxDef_35 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    mvpoly_lem_56 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [AuxStruct121.aux_sym_4531]
  split_ifs
  · rw [sub_eq_add_neg]
    exact aux_lem_33424 hB (aux_lem_8754 hB (he _) (hcol _))
        (aux_lem_16499 hB (aux_lem_8754 hB (he _) (hcol _)))
  · exact aux_sym_6714 hB (hcol l) (by omega)

theorem aux_lem_8057 (κ : AuxStruct121 σ s s' r) (hL : κ.auxDef_3529 W) :
    (∀ i, aux_sym_388 ((s + r) * (W + 2 + (s + r))) (κ.auxDef_116 (mvpolyDef_43 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, aux_sym_388 ((s + r) * (W + 2 + (s + r)))
        (aux_sym_14 (κ.aux_sym_4531 (mvpolyDef_43 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => of_mvpoly_matrix_lem_31 hB _ (aux_lem_33072 hB κ hL) _ i,
    fun i _ => of_mvpoly_matrix_lem_31 hB _ (aux_lem_33072 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem aux_lem_4508 (κ : AuxStruct121 σ s s' r) :
    aux_sym_388 (s' * (1 + s')) (κ.aux_sym_363 (mvpolyDef_43 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (auxDef_35 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvpolyDef_43 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        mvpoly_lem_226 hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem mvpoly_matrix_lem_16 (κ : AuxStruct121 σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    aux_sym_388 ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (auxDef_35 (σ ⊕ Fin r) s s' r') ℤ) ((mvpolyDef_43 (σ ⊕ Fin r) s s' r').A l')
        ((mvpolyDef_43 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine of_mvpoly_matrix_lem_31 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact mvpoly_lem_226 hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact mvpoly_lem_226 hB _

theorem aux_decl_373 [Fintype σ] (κ : AuxStruct121 σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.auxDef_3529 W) :
    let z := mvpolyDef_43 (σ ⊕ Fin r) s s' r'
    let b := auxDef_14122 (s + r) W D l'
    (∀ i, aux_sym_388 b (κ.auxDef_116 z i)) ∧ aux_sym_388 b (κ.aux_sym_363 z) ∧
      (∀ i, aux_sym_388 b (κ.aux_sym_201 z i).1 ∧ aux_sym_388 b (κ.aux_sym_201 z i).2.1) ∧
      aux_sym_388 b (κ.aux_sym_5421 z D W l').1 ∧ aux_sym_388 b (κ.aux_sym_5421 z D W l').2.1 := by
  intro z b
  set N := s + r with h_step_50861
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_step_26828 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have h_step_38824 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have h_step_9445 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) h_step_9445
  obtain ⟨h_step_42657, aux_sym_2099⟩ := aux_lem_8057 (r' := r') hB κ hL
  have aux_sym_3753 : aux_sym_388 b (1 : MvPolynomial (auxDef_35 (σ ⊕ Fin r) s s' r') ℤ) := aux_sym_413 hB b
  have hx : ∀ l, aux_sym_388 b (z.x l) := fun l => aux_sym_6714 hB (mvpoly_lem_226 hB _) h1
  refine ⟨fun i => aux_sym_6714 hB (h_step_42657 i) hP, aux_sym_6714 hB (aux_lem_4508 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨aux_sym_3753, aux_sym_3753⟩
    · exact ⟨hx l, aux_sym_3753⟩
    · exact ⟨aux_sym_3753, hx l⟩
    · exact ⟨mvpoly_lem_83 hB b, aux_sym_3753⟩
    · refine ⟨?_, aux_sym_6714 hB (h_step_42657 _) hP⟩
      dsimp only [AuxStruct121.aux_sym_201]
      split_ifs
      · exact aux_sym_6714 hB (aux_sym_2099 _ _) hP
      · exact mvpoly_lem_83 hB b
    · refine ⟨aux_sym_6714 hB (aux_lem_8754 hB (g := W) ?_ (mvpoly_matrix_lem_16 hB κ a l)) h_step_26828,
        aux_sym_6714 hB (aux_lem_4508 hB κ) hbase⟩
      split_ifs
      · exact mvpoly_lem_56 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact aux_sym_413 hB W
    · refine ⟨?_, aux_sym_6714 hB (h_step_42657 _) hP⟩
      dsimp only [AuxStruct121.aux_sym_201]
      split_ifs
      · exact mvpoly_lem_83 hB b
      · exact aux_sym_6714 hB (aux_sym_2099 _ _) hP
    · exact ⟨aux_sym_3753, aux_sym_3753⟩
    · refine ⟨aux_sym_6714 hB (h_step_42657 _) hP,
          aux_sym_6714 hB (aux_lem_8754 hB (g := N) ?_ (h_step_42657 _)) h_step_38824⟩
      split_ifs
      · have h := mvpoly_lem_56 hB (ι := auxDef_35 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact aux_sym_413 hB N
  · have aux_sym_8200 := ((hB (auxDef_35 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => mvpoly_lem_226 hB _).2
    rw [Finset.card_univ, hN] at aux_sym_8200
    exact aux_sym_6714 hB (aux_lem_8754 hB (aux_lem_9332 hB aux_sym_8200 D)
        (aux_lem_9332 hB (h_step_42657 _) l')) h_step_9445
  · exact aux_sym_6714 hB (aux_lem_9332 hB (h_step_42657 _) l') hden

end AuxNs4064

theorem aux_lem_30893 : AuxNs4064 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact AuxNs4064.aux_decl_373 hB κ D l' (by omega) hN hL

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix
open Fintype (card)

namespace AuxNs1834

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem det_aeval_eq_lem_2 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem of_mvpoly_matrix_lem_18 {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, aux_sym_388 g (M i k)) (hb : ∀ i, aux_sym_388 g (b i)) (i k : ι) :
    aux_sym_388 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem det_of_mvpoly_matrix_lem_9 (hL : AuxNs3435) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, aux_sym_388 g (M i k)) :
    aux_sym_388 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem det_ne_zero_lem (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, aux_sym_6589, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact aux_sym_6589 (hA v hAv)

theorem det_eq_of_matrix_lem_47 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end AuxNs1834

open AuxNs1834 in
theorem AuxNs209 : AuxNs1834 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, det_of_mvpoly_matrix_lem_9 hL _ (of_mvpoly_matrix_lem_18 M b j hM hb),
      det_of_mvpoly_matrix_lem_9 hL M hM, ?_, ?_⟩
  · rw [det_aeval_eq_lem_2]
    exact det_ne_zero_lem A hA
  · rw [det_aeval_eq_lem_2, det_aeval_eq_lem_2, Matrix.map_updateCol]
    exact det_eq_of_matrix_lem_47 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

end

end
