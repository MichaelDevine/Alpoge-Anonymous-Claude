module
public import Proofs.NumberField.NumberFieldDerivationMvpoly6
public import Proofs.NumberField.NumberFieldDerivationMvpoly10
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

namespace AuxNs4413

section AuxNs6858
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_sym_10023 (f : σ → τ) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_of_mvpoly_lem_2 (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem det_of_mvpoly_matrix_lem_9 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (card τ * (g + card τ)) M.det :=
  (aux_lem_31905 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end AuxNs6858

variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {τ : Type}

private def mvpolyDef_287 (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def aux_sym_10784 (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => mvpolyDef_287 𝓗 a₀ (row i) (col j)).det

private theorem aeval_lem_20 {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (aux_sym_10784 𝓗 a₀ col row) =
      aux_sym_4365 (fun c q => 𝓗.aux_sym_71 x a₀ (v q.1) c q.2) col row := by
  rw [aux_sym_10784, AlgHom.map_det]
  unfold aux_sym_4365
  congr 1
  ext i j
  simp [mvpolyDef_287, aux_sym_3661.aux_sym_71, aeval_rename]

private theorem card_lem_156 {s : ℕ} (hS : 𝓗.AuxNs302 s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : aux_sym_388 (k * (s + 1 + card 𝒞.θ + k)) (aux_sym_10784 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), aux_sym_388 (s + 1 + card 𝒞.θ) (mvpolyDef_287 𝓗 a₀ c q) := fun c q =>
    sum_of_mvpoly_lem_2 Finset.univ _ fun c' _ =>
      aux_lem_8754 (aux_sym_10023 Sum.inl (hS.aux_sym_4531.2.2.1 a₀ c q.2 c')) (mvpoly_lem_226 _)
  have h := det_of_mvpoly_matrix_lem_9 (Matrix.of fun i j => mvpolyDef_287 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem eq_zero_of_card_lem_5 {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : aux_sym_4365 N col = 0 := by
  funext row
  have aux_sym_10077 : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, aux_sym_8036⟩ := Function.not_injective_iff.mp aux_sym_10077
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq aux_sym_8036 (by funext l; simp [hij])

private theorem aux_ne_zero_lem_244 {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : aux_sym_4365 N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [aux_sym_4365, Matrix.det_isEmpty] at this

end AuxNs4413

open AuxNs4413 in
public theorem aux_lem_30318 : AuxNs4413 := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T aux_sym_1508 x v hS aux_sym_7598 hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have h_step_32240 : AuxNs32.AuxNs2804 G := hL.1
  have h_step_3627 : AuxNs32.derivationDef_3 G := hL.2.2.2.2.2.2.2.1
  have h_step_51424 : AuxNs32.auxDef_13 G := hL.2.2.2.2.2.2.2.2.1
  set aux_sym_3053 := fun c (q : E.τ × 𝓗.E) => 𝓗.aux_sym_71 w a₀ (fun l => aux_sym_1508 q.1 (w l)) c q.2
  set aux_sym_2934 := fun c (q : E.τ × 𝓗.E) => 𝓗.aux_sym_71 x a₀ (v q.1) c q.2
  let aux_sym_3755 : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, aux_sym_4365 aux_sym_3053 col ≠ 0
  set k := Nat.findGreatest aux_sym_3755 (card 𝓗.E)
  have h_step_1651 : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : aux_sym_3755 k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, aux_ne_zero_lem_244 aux_sym_3053 _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, aux_sym_4365 aux_sym_3053 col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra aux_sym_8036
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', aux_sym_8036⟩
    · exact eq_zero_of_card_lem_5 aux_sym_3053 (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, aux_sym_4365 aux_sym_2934 col' = 0 := by
    intro col'
    funext row
    exact (aeval_lem_20 𝓗 a₀ x v col' row).symm.trans (hgen.aux_sym_3745 _
      ((aeval_lem_20 𝓗 a₀ w (fun t l => aux_sym_1508 t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨h_step_383, h_step_21587⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : aux_sym_4365 aux_sym_2934 col h_step_383 = 0
  · left
    have hnum := hS.aux_sym_9480
    have he1 : e ≤ G e := (hG.aux_sym_117 e).le
    have aux_sym_5187 : e ≤ G^[2] e := hG.aux_sym_582 2 e
    have h_step_43327 : G e ≤ G^[2] e := hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, aux_sym_9536 (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aux_sym_1508 q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact aux_lem_7501 aux_sym_5187 (hgen.aux_sym_425.2.2 l)
      · have hc := (h_step_32240 E e (w (.inl a₀)) (w (.inl a₀)) (hgen.aux_sym_425.2.2 _) (hgen.aux_sym_425.2.2 _)).2.2.2.2.2
        have aux_sym_9871 : E.AuxStruct302 (G e) fun i => aux_sym_1508 t (E.y i) := by
          refine ⟨hgen.aux_sym_425.1.trans he1, hgen.aux_sym_425.1.trans he1, fun i => ?_⟩
          show aux_sym_9536 (G e) E.y (aux_sym_1508 t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact h_step_3627 E (G e) (aux_sym_1508 t) (w l) aux_sym_9871 (aux_lem_7501 he1 (hgen.aux_sym_425.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have h_step_34892 : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.aux_sym_351 (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := aux_sym_6714 hsize (card_lem_156 𝓗 hS a₀ col h_step_383)
    have aux_sym_8036 : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aux_sym_1508 q.1 (w q.2)) (aux_sym_10784 𝓗 a₀ col h_step_383) ≠ 0 := by
      exact (aeval_lem_20 𝓗 a₀ w (fun t l => aux_sym_1508 t (w l)) col h_step_383).trans_ne h_step_21587
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h_step_51424 E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aux_sym_1508 q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb aux_sym_8036
    have aux_sym_7114 : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.aux_sym_3857 (by norm_num) le_rfl
    refine ⟨H, h_step_8519, aux_sym_6714 aux_sym_7114 h_step_53716, ?_⟩
    have aux_sym_6647 : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (aux_sym_10784 𝓗 a₀ col h_step_383) = 0 :=
      (aeval_lem_20 𝓗 a₀ x v col h_step_383).trans hx0
    have hH := h_step_21811 F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.aux_sym_3745 aux_sym_6647
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h h_step_383), hx1⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
