module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs273

open MvPolynomial

variable {κ K : Type} [Field κ] [Field K] [CharZero K] [Algebra κ K]

theorem aeval_eq_of_derivation_mvpoly_lem {σ : Type} (G : σ → K) (v : Derivation ℚ K K) (aux_sym_6589 : ∀ c, v (algebraMap κ K c) = 0)
    (Q : σ → MvPolynomial σ κ) (hQ : ∀ i, aeval G (Q i) = v (G i)) (P : MvPolynomial σ κ) :
    aeval G (mkDerivation κ Q P) = v (aeval G P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero, AlgHom.commutes, aux_sym_6589]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, mkDerivation_X, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, hQ, aeval_X, hp, smul_eq_mul, smul_eq_mul]

theorem mvpoly_le_lem_102 {σ : Type} (Q : σ → MvPolynomial σ κ) (d : ℕ)
    (hQ : ∀ i, (Q i).totalDegree ≤ d) (P : MvPolynomial σ κ) :
    (mkDerivation κ Q P).totalDegree ≤ P.totalDegree + d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [mkDerivation_monomial]
  refine (totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine totalDegree_finsetSum_le fun i _ => ?_
  rw [smul_eq_mul]
  refine (totalDegree_mul _ _).trans (add_le_add ?_ (hQ i))
  have hs' : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
  have hle : ((s - Finsupp.single i 1).sum fun _ e => e) ≤ s.sum fun _ e => e := by
    have := Finsupp.degree_mono (tsub_le_self : s - Finsupp.single i 1 ≤ s)
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  exact (totalDegree_monomial_le _ _).trans (hle.trans hs')

theorem mem_of_alg_hom_subalgebra_lem_2 {s : Set K} (B : Subalgebra κ K) (hs : Algebra.adjoin κ s ≤ B) (v : Derivation ℚ K K)
    (aux_sym_6589 : ∀ c, v (algebraMap κ K c) = 0) (hg : ∀ g ∈ s, v g ∈ B) {x : K} (hx : x ∈ Algebra.adjoin κ s) :
    v x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg' => exact hg g hg'
  | algebraMap c => rw [aux_sym_6589]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hs hx') hy) (B.mul_mem (hs hy') hx)

theorem aux_lem_6598 {S : Set K} (hS : IntermediateField.adjoin κ S = ⊤) (y : K) :
    ∃ q ∈ Algebra.adjoin κ S, q ≠ 0 ∧ y * q ∈ Algebra.adjoin κ S := by
  have hy : y ∈ IntermediateField.adjoin κ S := by rw [hS]; trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h : q = 0
  · exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨q, hq, h, by rwa [div_mul_cancel₀ _ h]⟩

theorem aux_lem_13370 {S : Set K} (hS : IntermediateField.adjoin κ S = ⊤) {ι : Type} [Fintype ι]
    (y : ι → K) : ∃ Q ∈ Algebra.adjoin κ S, Q ≠ 0 ∧ ∀ i, y i * Q ∈ Algebra.adjoin κ S := by
  classical
  choose q hq aux_sym_2439 aux_sym_4921 using fun i => aux_lem_6598 hS (y i)
  refine ⟨∏ i, q i, Subalgebra.prod_mem _ fun i _ => hq i, Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_2439 i,
    fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  exact Subalgebra.mul_mem _ (aux_sym_4921 i) (Subalgebra.prod_mem _ fun j _ => hq j)

theorem aux_sym_4179 (hfg : (⊤ : IntermediateField κ K).FG) {r n : ℕ} (v : Fin r → Derivation ℚ K K)
    (aux_sym_6589 : ∀ a c, v a (algebraMap κ K c) = 0) (t : Fin n → K) :
    ∃ (σ : Type) (_ : Fintype σ) (G : σ → K) (j : Fin n → σ), (∀ l, G (j l) = t l) ∧
      ∀ a i, ∃ P : MvPolynomial σ κ, aeval G P = v a (G i) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨Q, hQ, h_step_17208, h_step_49566⟩ :=
    aux_lem_13370 (κ := κ) hS (Sum.elim (fun p : Fin r × S => v p.1 p.2) t)
  let G : Option (S ⊕ Fin n) → K := fun o => o.elim Q⁻¹ (Sum.elim (fun g => (g : K)) t)
  let B := Algebra.adjoin κ (insert Q⁻¹ (S : Set K))
  have hSB : Algebra.adjoin κ (S : Set K) ≤ B := Algebra.adjoin_mono (Set.subset_insert _ _)
  have h_step_27561 : B ≤ Algebra.adjoin κ (Set.range G) := by
    refine Algebra.adjoin_mono ?_
    rintro x (rfl | hx)
    · exact ⟨none, rfl⟩
    · exact ⟨some (Sum.inl ⟨x, hx⟩), rfl⟩
  have h_step_32657 : Q⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have aux_sym_2075 : ∀ y, y * Q ∈ Algebra.adjoin κ (S : Set K) → y ∈ B := fun y hy => by
    have := B.mul_mem (hSB hy) h_step_32657
    rwa [mul_inv_cancel_right₀ h_step_17208] at this
  have h_step_36671 : ∀ a, ∀ g ∈ (S : Set K), v a g ∈ B := fun a g hg => aux_sym_2075 _ (h_step_49566 (Sum.inl (a, ⟨g, hg⟩)))
  have h_step_3190 : ∀ a, ∀ x ∈ Algebra.adjoin κ (S : Set K), v a x ∈ B := fun a x hx =>
    mem_of_alg_hom_subalgebra_lem_2 B hSB (v a) (aux_sym_6589 a) (h_step_36671 a) hx
  have h_step_41411 : ∀ a, v a Q⁻¹ ∈ B := fun a => by
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact B.neg_mem (B.mul_mem (B.pow_mem h_step_32657 2) (h_step_3190 a Q hQ))
  have h_step_47838 : ∀ a, ∀ x ∈ B, v a x ∈ B := fun a x hx => by
    refine mem_of_alg_hom_subalgebra_lem_2 B le_rfl (v a) (aux_sym_6589 a) (fun g hg => ?_) hx
    rcases hg with rfl | hg
    · exact h_step_41411 a
    · exact h_step_36671 a g hg
  have ht : ∀ l, t l ∈ B := fun l => aux_sym_2075 _ (h_step_49566 (Sum.inr l))
  refine ⟨Option (S ⊕ Fin n), inferInstance, G, fun l => some (Sum.inr l), fun l => rfl, fun a i => ?_⟩
  have hmem : v a (G i) ∈ B := by
    rcases i with _ | g | l
    · exact h_step_41411 a
    · exact h_step_36671 a g g.2
    · exact h_step_47838 a _ (ht l)
  have := h_step_27561 hmem
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  exact (AlgHom.mem_range _).1 this

theorem eq_of_derivation_lem_135 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    aux_sym_133 u x = u 0 (aux_sym_133 (fun j => u j.succ) x) := by
  simp [aux_sym_133, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

theorem mvpoly_aeval_le_of_derivation_lem {σ : Type} (G : σ → K) {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (aux_sym_6589 : ∀ a c, v a (algebraMap κ K c) = 0) (Q : Fin r → σ → MvPolynomial σ κ)
    (hQ : ∀ a i, aeval G (Q a i) = v a (G i)) (d : ℕ) (hd : ∀ a i, (Q a i).totalDegree ≤ d) :
    ∀ (m : ℕ) (a : Fin m → Fin r) (P : MvPolynomial σ κ), ∃ P' : MvPolynomial σ κ,
      P'.totalDegree ≤ P.totalDegree + m * d ∧ aeval G P' = aux_sym_133 (v ∘ a) (aeval G P) := by
  intro m
  induction m with
  | zero => intro a P; exact ⟨P, by simp, by simp [aux_sym_133]⟩
  | succ m ih =>
    intro a P
    obtain ⟨P', aux_sym_8921, heq⟩ := ih (a ∘ Fin.succ) P
    refine ⟨mkDerivation κ (Q (a 0)) P', ?_, ?_⟩
    · have := mvpoly_le_lem_102 (Q (a 0)) d (hd (a 0)) P'
      rw [add_mul, one_mul, ← add_assoc]
      omega
    · rw [aeval_eq_of_derivation_mvpoly_lem G (v (a 0)) (aux_sym_6589 (a 0)) (Q (a 0)) (hQ (a 0)), heq, eq_of_derivation_lem_135]
      rfl

theorem mvpoly_aeval_le_of_intermediate_field_lem (hfg : (⊤ : IntermediateField κ K).FG) {r n : ℕ} (v : Fin r → Derivation ℚ K K)
    (aux_sym_6589 : ∀ a c, v a (algebraMap κ K c) = 0) (t : Fin n → K) :
    ∃ (N C : ℕ) (G : Fin N → K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
      ∃ P : MvPolynomial (Fin N) κ, P.totalDegree ≤ C * (k + m) ∧ aeval G P = aux_sym_133 (v ∘ a) (aux_decl_196 t b) := by
  classical
  obtain ⟨σ, _, G, j, hj, hG⟩ := aux_sym_4179 hfg v aux_sym_6589 t
  choose Q hQ using hG
  let d := Finset.univ.sup fun p : Fin r × σ => (Q p.1 p.2).totalDegree
  have hd : ∀ a i, (Q a i).totalDegree ≤ d := fun a i =>
    Finset.le_sup (f := fun p : Fin r × σ => (Q p.1 p.2).totalDegree) (Finset.mem_univ (a, i))
  let e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, n + d, G ∘ e.symm, fun k m a b => ?_⟩
  let P₀ : MvPolynomial σ κ := ∏ l, X (j l) ^ (b l : ℕ)
  have hP₀ : aeval G P₀ = aux_decl_196 t b := by
    simp only [P₀, aux_decl_196, map_prod, map_pow, aeval_X, hj]
  have h_step_3290 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j l) ^ (b l : ℕ) : MvPolynomial σ κ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  obtain ⟨P', aux_sym_8921, heq⟩ := mvpoly_aeval_le_of_derivation_lem G v aux_sym_6589 Q hQ d hd m a P₀
  refine ⟨rename e P', ?_, ?_⟩
  · have h1 := totalDegree_rename_le e P'
    have h2 : (n + d) * (k + m) = n * k + m * d + (n * m + d * k) := by ring
    rw [h2]
    omega
  · rw [aeval_rename, ← hP₀, ← heq]
    congr 1
    ext i
    simp

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs273

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464

theorem aux_lem_9716 : derivationMvpolyAevalDef_9 := by
  intro 𝒮 X r n v t aux_sym_6589
  exact AuxNs273.mvpoly_aeval_le_of_intermediate_field_lem X.fg v (fun a c => aux_sym_6589.1 a c c.2) t

end aux_sym_5167.V.aux_sym_6479.AuxNs5464
