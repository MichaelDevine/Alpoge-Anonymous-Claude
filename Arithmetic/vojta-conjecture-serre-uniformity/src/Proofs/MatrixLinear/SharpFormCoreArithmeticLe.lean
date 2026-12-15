import Proofs.PolynomialRings.LinearRecurrenceNs36PolynomialRingsEq
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Module Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open Fintype (card)

namespace LinearRecurrenceNs36

theorem core_arithmetic_le_lem_6780 (a β : ℕ) : 2 * a + β + 2 ≤ (a + 11) ^ 163 * (β + 1) := by
  have h1 : (a + 11) ^ 2 ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : 2 * a + 2 ≤ (a + 11) ^ 2 := by nlinarith
  have e2 : β ≤ (a + 11) ^ 2 * β := Nat.le_mul_of_pos_left β (pow_pos (by omega) 2)
  have matrix_linear_eq_lem_9940 : (a + 11) ^ 2 * (β + 1) = (a + 11) ^ 2 * β + (a + 11) ^ 2 := by ring
  have h2 : 2 * a + β + 2 ≤ (a + 11) ^ 2 * (β + 1) := by linarith
  exact h2.trans (Nat.mul_le_mul_right _ h1)

theorem matrix_linear_le_lem_326 (a β : ℕ) : 2 ^ (a + β + 1) ≤ wittSubspaceDef_326 a β := by
  unfold wittSubspaceDef_326
  have := core_arithmetic_le_lem_6780 a β
  exact Nat.pow_le_pow_right (by norm_num) (by linarith)

theorem matrix_linear_le_lem_140 {m r a β : ℕ} (hm : m ≤ a) (hr : r ≤ 2 ^ β) : m * a + m + r ≤ wittSubspaceDef_326 a β := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a * 2 ^ a ≤ 2 ^ (2 * a + β) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ β ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ a ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : m * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul (by omega) (by omega)
  have core_arithmetic_eq_lem_23628 : 2 ^ (2 * a + β + 2) = 2 ^ (2 * a + β) * 4 := by rw [pow_add]; norm_num
  have h7 : 2 ^ (2 * a + β + 2) ≤ wittSubspaceDef_326 a β := by
    unfold wittSubspaceDef_326; exact Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_6780 a β)
  linarith

theorem matrix_linear_le_lem_320 (hF : WittSubspaceNs66.IsCoreArithmeticLePred296) (a β : ℕ) : (WittSubspaceNs66.coreArithmeticDef_1626 a)^[81] (2 ^ (a + β + 1)) ≤ wittSubspaceDef_326 a β := by
  have h1 := (hF a).2.1 81 (2 ^ (a + β + 1))
  have ha : a + 2 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    linarith
  have h2 : a + 2 ^ (a + β + 1) + 2 ≤ 2 ^ (a + β + 2) := by rw [pow_succ 2 (a + β + 1)]; linarith
  have h3 : (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) ^ 163 * (β + 1) :=
    calc (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) * (β + 1) * (a + 11) ^ (2 * 81) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a + 11) ^ 163 * (β + 1) := by ring
  calc (WittSubspaceNs66.coreArithmeticDef_1626 a)^[81] (2 ^ (a + β + 1)) ≤ (a + 2 ^ (a + β + 1) + 2) ^ (a + 11) ^ (2 * 81) := h1
    _ ≤ (2 ^ (a + β + 2)) ^ (a + 11) ^ (2 * 81) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ ((a + β + 2) * (a + 11) ^ (2 * 81)) := (pow_mul _ _ _).symm
    _ ≤ wittSubspaceDef_326 a β := by unfold wittSubspaceDef_326; exact Nat.pow_le_pow_right (by norm_num) h3

theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {σ : Type} {X g N : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hg : g ≤ N)
    (h : Bounded2 g P) : ConvexMeasurePermNs X N P :=
  ⟨h.1.trans hg, h.2.trans ((Nat.pow_le_pow_left hX g).trans (Nat.pow_le_pow_right (by omega) hg))⟩

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_14 {K F ι : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) (y : ι → K)
    (hy : ∀ i, y i ∈ z.A) (Q : MvPolynomial ι ℤ) (h : aeval (z.val ∘ y) Q ≠ 0) : aeval y Q ≠ 0 := by
  intro h0
  apply h
  rw [← (mvpoly_poly_mem_lem_304 z y hy Q).2, h0, artin_galois_eq_zero_lem_6]

theorem matrix_linear_eq_lem_4234 {K σ τ τ' : Type} [CommRing K] (d n : ℕ) (s : σ) (p : σ × Fin d → K) {v : τ} {v' : τ'}
    (w : τ → K) (w' : τ' → K) (h : w v = w' v') :
    aeval (Sum.elim p w) (IsMvpolyPolySumLePred6 d n s v) = aeval (Sum.elim p w') (IsMvpolyPolySumLePred6 d n s v') := by
  simp [IsMvpolyPolySumLePred6, h]

theorem deriv_ne_zero_of_mvpoly_poly_lem_10 {σ F : Type} [Fintype σ] [DecidableEq σ] [Field F] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F} (hT : Tangent2 (contradiction_of_plaquette_and_expander_routing R) x V) (l : Fin r) :
    aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (R l) = 0 ∧
      aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (pderiv none (R l)) ≠ 0 := by
  have hg : ∀ i : Fin r, Function.Injective (fun o : Option σ => o.elim (Sum.inr i) Sum.inl : Option σ → σ ⊕ Fin r) := by
    intro i o o' h
    cases o <;> cases o' <;> simp_all
  have hcomp : ∀ i : Fin r, x ∘ (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (x (.inr i)) (x ∘ .inl) := by
    intro i; funext o; cases o <;> rfl
  have hM : (Matrix.of fun i j : Fin r => aeval x (pderiv (.inr j) (contradiction_of_plaquette_and_expander_routing R i))) =
      Matrix.diagonal fun i => aeval (fun o : Option σ => o.elim (x (.inr i)) (x ∘ .inl)) (pderiv none (R i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have key : pderiv (Sum.inr i) (rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (R i)) =
          rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (pderiv none (R i)) := pderiv_rename (hg i) none (R i)
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, contradiction_of_plaquette_and_expander_routing, key, aeval_rename, hcomp]
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, contradiction_of_plaquette_and_expander_routing, pderiv_eq_zero_of_notMem_vars, map_zero]
      intro core_arithmetic_eq_lem_15176
      obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ core_arithmetic_eq_lem_15176)
      cases o <;> simp_all
  refine ⟨?_, ?_⟩
  · have h := hT.1 l
    rwa [contradiction_of_plaquette_and_expander_routing, aeval_rename, hcomp] at h
  · have h := hT.2.1
    rw [hM, Matrix.det_diagonal] at h
    exact Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l)

end LinearRecurrenceNs36

open LinearRecurrenceNs36 in
theorem matrix_linear_eq_lem_448 : LinearRecurrenceNs36 := by
  intro hF hB hE _ hG F σ _ _ _ _ a β a' X L r R x V 𝒢 c hT hsize hs h_lt_hyp_154 hX hc
  obtain ⟨hcard, hr, hRb, hx0, h_step_hyp_43010⟩ := hT
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  let n : σ → ℕ := fun s => (minpoly ℚ ((x ∘ Sum.inl) s)).natDegree
  have hn : ∀ s, n s ≤ finrank ℚ F := fun s => minpoly.natDegree_le (A := ℚ) _
  have h_step_hyp_14384 : ∀ l, Bounded2 (2 ^ (a + β + 1)) (R l) := fun l =>
    (hB _ Unit _ _ _ 0).1 (Nat.pow_le_pow_right (by norm_num) (by omega)) (hRb l)
  have h_finrank_le_hyp_56 : 2 * finrank ℚ F + 1 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    have h4 : finrank ℚ F ≤ a := by omega
    linarith
  have h_step_hyp_36894 : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (i : σ ⊕ ν),
      Bounded2 (2 ^ (a + β + 1)) (mvpolyPolyDef_368 (finrank ℚ F) r R n f i) := fun f i =>
    polynomial_rings_prop_lem_1136 _ _ R n f hB hn h_step_hyp_14384 h_finrank_le_hyp_56 i
  have h_step_hyp_27778 : 2 ^ (a + β + 1) ≤ size L := ((matrix_linear_le_lem_326 a β).trans (hsize.trans h_lt_hyp_154)).trans (abelian_heights_le_lem_18 L)
  let p0 : σ × Fin (finrank ℚ F) → F := fun k => algebraMap ℚ F ((minpoly ℚ ((x ∘ Sum.inl) k.1)).coeff k.2)
  have h_step_hyp_14068 := deriv_ne_zero_of_mvpoly_poly_lem_10 h_step_hyp_43010
  have h_step_hyp_45388 : (fun k => algebraMap ℚ F (𝒢.z.val (c k))) = p0 := funext fun k => by rw [(hc k).2]; rfl
  have het : IsMvpolyPolyPropPred238 ∅ (fun i => subst (fun k => algebraMap ℚ F (𝒢.z.val (c k))) (mvpolyPolyDef_368 (finrank ℚ F) r R n id i)) x := by
    rw [h_step_hyp_45388]
    have hm0 : ∀ s, aeval (Sum.elim p0 x) (IsMvpolyPolySumLePred6 (finrank ℚ F) (n s) s (.inl s)) = 0 := fun s =>
      finrank_coeff_nat_deg_eq_zero_lem (x ∘ Sum.inl) s (Sum.inl s) x rfl
    have hm1 : ∀ s, aeval (Sum.elim p0 x) (pderiv (.inr (.inl s)) (IsMvpolyPolySumLePred6 (finrank ℚ F) (n s) s (.inl s))) ≠ 0 :=
      fun s => finrank_deriv_coeff_ne_zero_lem (x ∘ Sum.inl) s (Sum.inl s) x rfl
    exact polynomial_rings_eq_of_deriv_lem_6 _ _ R n id p0 x hm0 hm1 (fun u => (h_step_hyp_14068 u).1) (fun u => (h_step_hyp_14068 u).2)
  have h_step_hyp_17890 : card (σ × Fin (finrank ℚ F)) + card (σ ⊕ Fin r) ≤ 2 ^ a' := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 := matrix_linear_le_lem_140 (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 : card σ * finrank ℚ F ≤ card σ * a := Nat.mul_le_mul_left _ (by omega)
    have h3 : a' < 2 ^ a' := Nat.lt_two_pow_self
    linarith
  obtain ⟨𝒢', ε, ξ, e, hξ, he, -, heq⟩ := hG ℚ F 𝒢 a' X L (σ × Fin (finrank ℚ F)) (σ ⊕ Fin r) c ∅
    (mvpolyPolyDef_368 (finrank ℚ F) r R n id) x hs h_lt_hyp_154 hX h_step_hyp_17890 (fun k => (hc k).1)
    (fun i => polynomial_rings_prop_of_mvpoly_poly_lem_112 hX h_step_hyp_27778 (h_step_hyp_36894 id i)) het
  have hA : ∀ k, ε.j (c k) ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j (c k)) = p0 k := fun k => by
    obtain ⟨h1, h2⟩ := ε.val (c k) (hc k).1.1
    exact ⟨h1, by rw [h2, (hc k).2]; rfl⟩
  have key : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (t : σ ⊕ ν), card ν ≤ 1 →
      ∃ P : MvPolynomial ((σ × Fin (finrank ℚ F)) ⊕ Option (Fin 0)) ℤ, Bounded2 (wittSubspaceDef_326 a β) P ∧
        subst (ε.j ∘ c) P ≠ 0 ∧
        aeval (Sum.elim (ε.j ∘ c) fun o : Option (Fin 0) => o.elim (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) t) Fin.elim0) P = 0 := by
    intro ν _ f t hν
    have h_step_hyp_3576 : ∀ i, Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) i ∈ 𝒢'.z.A := by
      rintro (s | u) <;> exact (hξ _).1.1
    have hwv : 𝒢'.z.val ∘ Sum.elim (ε.j ∘ c) (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) =
        Sum.elim p0 (Sum.elim (x ∘ .inl) (x ∘ .inr ∘ f)) := by
      funext i
      rcases i with k | s | u
      exacts [(hA k).2, (hξ _).2, (hξ _).2]
    have h_step_hyp_53846 : IsMvpolyPolyPropPred238 ∅ (fun i => subst (ε.j ∘ c) (mvpolyPolyDef_368 (finrank ℚ F) r R n f i))
        (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) := by
      refine polynomial_rings_eq_of_deriv_lem_6 _ _ R n f (ε.j ∘ c) _ (fun s => ?_) (fun s => ?_) (fun u => ?_) (fun u => ?_)
      · rw [matrix_linear_eq_lem_4234 (finrank ℚ F) (n s) s (ε.j ∘ c) (v := Sum.inl s) (v' := Sum.inl s)
          (Sum.elim (ξ ∘ Sum.inl) (ξ ∘ Sum.inr ∘ f)) ξ rfl]
        exact heq (.inl s) (Finset.notMem_empty _)
      · refine matrix_linear_ne_zero_of_mvpoly_poly_lem_14 𝒢'.z _ ?_ _ ?_
        · rintro (k | i)
          exacts [(hA k).1, h_step_hyp_3576 i]
        · rw [hwv]
          exact finrank_deriv_coeff_ne_zero_lem (x ∘ Sum.inl) s (Sum.inl s) (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ f)) rfl
      · have h := heq (.inr (f u)) (Finset.notMem_empty _)
        have e : (Sum.elim (ε.j ∘ c) ξ ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) =
            fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl) := by
          funext o; cases o <;> rfl
        rw [show mvpolyPolyDef_368 (finrank ℚ F) r R n id (Sum.inr (f u)) = rename Sum.inr
          (rename (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) (R (f u))) from rfl, aeval_rename,
          aeval_rename, e] at h
        exact h
      · refine matrix_linear_ne_zero_of_mvpoly_poly_lem_14 𝒢'.z _ ?_ _ ?_
        · rintro (_ | s) <;> exact (hξ _).1.1
        · have e : 𝒢'.z.val ∘ (fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) =
              fun o : Option σ => o.elim (x (Sum.inr (f u))) (x ∘ Sum.inl) := by
            funext o; cases o <;> exact (hξ _).2
          show aeval (𝒢'.z.val ∘ fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) (pderiv none (R (f u))) ≠ 0
          rw [e]
          exact (h_step_hyp_14068 (f u)).2
    obtain ⟨P, hPb, hP0, hPe⟩ := mvpoly_poly_ne_zero_lem_270 _ _ R n f (hE a) (ε.j ∘ c) _ (by omega) (h_step_hyp_36894 f)
      Nat.one_le_two_pow h_step_hyp_53846 t
    exact ⟨P, (hB _ Unit _ _ _ 0).1 (matrix_linear_le_lem_320 hF a β) hPb, hP0, hPe⟩
  refine ⟨𝒢', ε, ξ, ?_, ⟨?_, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx0 l⟩⟩, funext fun l => (hξ l).2,
    fun l => ?_, ?_⟩
  · intro k
    obtain ⟨i | ⟨t, ht⟩, hk⟩ := e.surjective k
    · exact ⟨i, by rw [← he i]; exact hk⟩
    · exact absurd ht (Finset.notMem_empty t)
  · rw [Fintype.card_sum, Fintype.card_fin]
    have h1 := matrix_linear_le_lem_140 (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 := Nat.zero_le (card σ * a)
    linarith
  · have h := heq (.inr l) (Finset.notMem_empty _)
    simp only [mvpolyPolyDef_368, aeval_rename] at h
    rw [contradiction_of_plaquette_and_expander_routing, aeval_rename]
    exact h
  · rintro (s | j)
    · exact key (ν := Empty) Empty.elim (.inl s) (by simp)
    · exact key (ν := Unit) (fun _ => j) (.inr ()) (by simp)

end Arithmetic2.V.SharpForm
