import Proofs.MvPolynomial.MvpolyMatrixDet176

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs4048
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
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (auxDef_35 (σ ⊕ Fin r) s s' r') ℤ)
        ((mvpolyDef_43 (σ ⊕ Fin r) s s' r').A l') ((mvpolyDef_43 (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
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

end aux_sym_4781.aux_sym_9190.AuxNs207
