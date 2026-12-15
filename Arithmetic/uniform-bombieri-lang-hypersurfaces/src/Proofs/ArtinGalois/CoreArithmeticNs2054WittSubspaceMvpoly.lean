module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.PolynomialRings.PolynomialRingsNs1784PolynomialRings274

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858.CoreArithmeticNs2054
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, h0, he⟩

private theorem artin_galois_le_lem_1884 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem artin_galois_le_lem_3366 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  le_trans (by nlinarith : b ≤ (b + 2) ^ 2) (artin_galois_le_lem_1884 hG b)

private theorem artin_galois_le_lem_2358 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b ≤ G b :=
  le_trans (by nlinarith : 2 * b ≤ (b + 2) ^ 2) (artin_galois_le_lem_1884 hG b)

private theorem polynomial_rings_le_lem_1910 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (artin_galois_le_lem_3366 hG _)

private def artinGaloisDef_576 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : ArtinGaloisNs758 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

theorem computable_dvd_lem_4 {G G' : ℕ → ℕ} (hL : Lift G G') (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (combinatorics_graph_eq_lem_5172 : NcardAbsStruct10 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) :
    ∃ t ≤ G' g, ∃ u : Fin t → P.K, (∀ l, QuotOfSize (G' g) P.x (u l)) ∧
      (∃ ι : Fin (2 * (P.M + 1) ^ 2) → Fin t, ∀ l, u (ι l) = IsMvpolyPolySuppLePred18 P l) ∧
      ∀ a, AlgOfSize (G (G (G g))) (P.x ∘ T) a → ∃ l, u l = a := by
  classical
  have hG := hL.1
  have hMg : P.M ≤ g := le_trans (Nat.le_add_right _ _) hP.1
  set E := artinGaloisDef_576 P T hP.2.1
  have hM : P.M + 1 ≤ G (G (G g)) :=
    ((by omega : P.M + 1 ≤ g + 1).trans (by have := artin_galois_le_lem_1884 hG g; nlinarith : g + 1 ≤ G g)).trans
      ((artin_galois_le_lem_3366 hG _).trans (artin_galois_le_lem_3366 hG _))
  have hn : Fintype.card E.τ ≤ G (G (G g)) := by
    have hT : Function.Injective T := hP.2.1.injective.of_comp
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_fin] at this
    exact (show Fintype.card E.τ = P.n from Fintype.card_fin _).le.trans (this.trans hM)
  obtain ⟨hfin, hcard⟩ := combinatorics_graph_eq_lem_5172 E _ hn
  set s := hfin.toFinset
  have hs : s.card ≤ G (G (G (G g))) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have sumDef_588 : E.ConvexMeasureNs1988 (G (G (G g))) P.x :=
    ⟨hn, by simpa using hM, fun l => artin_galois_prop_lem_3028 ((artin_galois_le_lem_3366 hG _).trans ((artin_galois_le_lem_3366 hG _).trans (artin_galois_le_lem_3366 hG _)))
      (hP.2.2.1 l)⟩
  have h4 : G (G (G (G g))) ≤ G' g := (polynomial_rings_le_lem_1910 hG g (by norm_num : 4 ≤ 99)).trans (hL.2 g)
  have hframe : 2 * (P.M + 1) ^ 2 ≤ G (G (G (G g))) := by
    have h1 : (P.M + 1) ^ 2 ≤ G g := le_trans (Nat.pow_le_pow_left (by omega) 2) (artin_galois_le_lem_1884 hG g)
    have h2 : 2 * G g ≤ G (G g) := artin_galois_le_lem_2358 hG _
    exact (by omega : 2 * (P.M + 1) ^ 2 ≤ G (G g)).trans ((artin_galois_le_lem_3366 hG _).trans (artin_galois_le_lem_3366 hG _))
  let u : Fin (2 * (P.M + 1) ^ 2 + s.card) → P.K :=
    Fin.append (IsMvpolyPolySuppLePred18 P) fun i => (s.equivFin.symm i).1
  refine ⟨2 * (P.M + 1) ^ 2 + s.card, ?_, u, ?_, ⟨Fin.castAdd _, fun l => Fin.append_left _ _ l⟩, ?_⟩
  · have h5 : 2 * G (G (G (G g))) ≤ G (G (G (G (G g)))) := artin_galois_le_lem_2358 hG _
    have h_step_hyp_53004 : G (G (G (G (G g)))) ≤ G' g := (polynomial_rings_le_lem_1910 hG g (by norm_num : 5 ≤ 99)).trans (hL.2 g)
    omega
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [show u (Fin.castAdd _ i) = IsMvpolyPolySuppLePred18 P i from Fin.append_left _ _ i]
      exact artin_galois_prop_lem_1126 (hframe.trans h4) (polynomial_rings_prop_lem_1680 P i)
    · rw [show u (Fin.natAdd _ i) = (s.equivFin.symm i).1 from Fin.append_right _ _ i]
      have hmem : ((s.equivFin.symm i).1) ∈ {f | AlgOfSize (G (G (G g))) E.y f} :=
        hfin.mem_toFinset.mp (s.equivFin.symm i).2
      have hgen : ((s.equivFin.symm i).1) ∈ gen P.x := by
        show _ ∈ IntermediateField.adjoin ℚ (Set.range P.x)
        rw [P.adjoin_x]; exact IntermediateField.mem_top
      exact artin_galois_prop_lem_1126 h4 (witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.1 E _ (Fin (P.M + 1)) P.x _ sumDef_588 hmem hgen)
  · intro a ha
    have hmem : a ∈ s := hfin.mem_toFinset.mpr ha
    refine ⟨Fin.natAdd _ (s.equivFin ⟨a, hmem⟩), ?_⟩
    rw [show u (Fin.natAdd _ (s.equivFin ⟨a, hmem⟩)) = (s.equivFin.symm (s.equivFin ⟨a, hmem⟩)).1 from
      Fin.append_right _ _ _, Equiv.symm_apply_apply]

end Arithmetic2.PolynomialRingsNs858.CoreArithmeticNs2054
