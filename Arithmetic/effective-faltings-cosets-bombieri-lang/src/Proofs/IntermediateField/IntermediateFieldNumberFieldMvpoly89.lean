module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.MvPolynomial.MvpolyFinsetCoeff16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660.AuxNs3507
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.AuxNs5351

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : aux_sym_388 g p) :
    aux_sym_388 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, h0, he⟩

private theorem aux_le_lem_5424 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_le_lem_9598 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  le_trans (by nlinarith : b ≤ (b + 2) ^ 2) (aux_le_lem_5424 hG b)

private theorem aux_le_lem_6631 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b ≤ G b :=
  le_trans (by nlinarith : 2 * b ≤ (b + 2) ^ 2) (aux_le_lem_5424 hG b)

private theorem aux_le_lem_10449 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_le_lem_9598 hG _)

private def auxDef_4941 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : AuxNs1828 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

theorem aux_lem_32519 {G G' : ℕ → ℕ} (hL : Lift G G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_9085 : auxDef_3752 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) :
    ∃ t ≤ G' g, ∃ u : Fin t → P.K, (∀ l, AuxNs6360 (G' g) P.x (u l)) ∧
      (∃ ι : Fin (2 * (P.M + 1) ^ 2) → Fin t, ∀ l, u (ι l) = auxDef_7799 P l) ∧
      ∀ a, aux_sym_9536 (G (G (G g))) (P.x ∘ T) a → ∃ l, u l = a := by
  classical
  have hG := hL.1
  have hMg : P.M ≤ g := le_trans (Nat.le_add_right _ _) hP.1
  set E := auxDef_4941 P T hP.2.1
  have hM : P.M + 1 ≤ G (G (G g)) :=
    ((by omega : P.M + 1 ≤ g + 1).trans (by have := aux_le_lem_5424 hG g; nlinarith : g + 1 ≤ G g)).trans
      ((aux_le_lem_9598 hG _).trans (aux_le_lem_9598 hG _))
  have hn : Fintype.card E.τ ≤ G (G (G g)) := by
    have hT : Function.Injective T := hP.2.1.injective.of_comp
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_fin] at this
    exact (show Fintype.card E.τ = P.n from Fintype.card_fin _).le.trans (this.trans hM)
  obtain ⟨hfin, hcard⟩ := aux_sym_9085 E _ hn
  set s := hfin.toFinset
  have hs : s.card ≤ G (G (G (G g))) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have aux_sym_9871 : E.AuxStruct302 (G (G (G g))) P.x :=
    ⟨hn, by simpa using hM, fun l => aux_sym_10705 ((aux_le_lem_9598 hG _).trans ((aux_le_lem_9598 hG _).trans (aux_le_lem_9598 hG _)))
      (hP.2.2.1 l)⟩
  have h4 : G (G (G (G g))) ≤ G' g := (aux_le_lem_10449 hG g (by norm_num : 4 ≤ 99)).trans (hL.2 g)
  have hframe : 2 * (P.M + 1) ^ 2 ≤ G (G (G (G g))) := by
    have h1 : (P.M + 1) ^ 2 ≤ G g := le_trans (Nat.pow_le_pow_left (by omega) 2) (aux_le_lem_5424 hG g)
    have h2 : 2 * G g ≤ G (G g) := aux_le_lem_6631 hG _
    exact (by omega : 2 * (P.M + 1) ^ 2 ≤ G (G g)).trans ((aux_le_lem_9598 hG _).trans (aux_le_lem_9598 hG _))
  let u : Fin (2 * (P.M + 1) ^ 2 + s.card) → P.K :=
    Fin.append (auxDef_7799 P) fun i => (s.equivFin.symm i).1
  refine ⟨2 * (P.M + 1) ^ 2 + s.card, ?_, u, ?_, ⟨Fin.castAdd _, fun l => Fin.append_left _ _ l⟩, ?_⟩
  · have h5 : 2 * G (G (G (G g))) ≤ G (G (G (G (G g)))) := aux_le_lem_6631 hG _
    have h_step_46925 : G (G (G (G (G g)))) ≤ G' g := (aux_le_lem_10449 hG g (by norm_num : 5 ≤ 99)).trans (hL.2 g)
    omega
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [show u (Fin.castAdd _ i) = auxDef_7799 P i from Fin.append_left _ _ i]
      exact aux_sym_3880 (hframe.trans h4) (aux_lem_27746 P i)
    · rw [show u (Fin.natAdd _ i) = (s.equivFin.symm i).1 from Fin.append_right _ _ i]
      have hmem : ((s.equivFin.symm i).1) ∈ {f | aux_sym_9536 (G (G (G g))) E.y f} :=
        hfin.mem_toFinset.mp (s.equivFin.symm i).2
      have hgen : ((s.equivFin.symm i).1) ∈ gen P.x := by
        show _ ∈ IntermediateField.adjoin ℚ (Set.range P.x)
        rw [P.intermediate_field_fld_3]; exact IntermediateField.mem_top
      exact aux_sym_3880 h4 (aux_sym_8186.2.2.2.2.1 E _ (Fin (P.M + 1)) P.x _ aux_sym_9871 hmem hgen)
  · intro a ha
    have hmem : a ∈ s := hfin.mem_toFinset.mpr ha
    refine ⟨Fin.natAdd _ (s.equivFin ⟨a, hmem⟩), ?_⟩
    rw [show u (Fin.natAdd _ (s.equivFin ⟨a, hmem⟩)) = (s.equivFin.symm (s.equivFin ⟨a, hmem⟩)).1 from
      Fin.append_right _ _ _, Equiv.symm_apply_apply]

end aux_sym_5167.AuxNs2660.AuxNs3507
