import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem sum_eq_zero_lem_132 {ι κ L : Type} [Fintype ι] [Fintype κ] [Field L] (J : ι → κ → L)
    (h : ∀ v : κ → L, (∀ i, ∑ l, v l * J i l = 0) → v = 0) :
    ∃ e : κ → ι, ∀ v : κ → L, (∀ k, ∑ l, v l * J (e k) l = 0) → v = 0 := by
  classical
  obtain ⟨κ', a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' L J
  have : Finite κ' := Finite.of_injective a ha
  let : Fintype κ' := Fintype.ofFinite κ'
  have key : ∀ v : κ → L, (∀ k', ∑ l, v l * J (a k') l = 0) → v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    refine h v fun i => ?_
    let φ : (κ → L) →ₗ[L] L := ∑ l, v l • LinearMap.proj l
    have hφ : ∀ w, φ w = ∑ l, v l * w l := fun w => by simp [φ]
    have hle : Submodule.span L (Set.range J) ≤ LinearMap.ker φ := by
      rw [← h_mem_hyp_2074, Submodule.span_le]
      rintro _ ⟨k', rfl⟩
      simp [hφ, core_arithmetic_eq_lem_15176 k']
    have hi := hle (Submodule.subset_span ⟨i, rfl⟩)
    simpa [hφ] using hi
  have h1 : Fintype.card κ ≤ Fintype.card κ' := by
    let M : (κ → L) →ₗ[L] (κ' → L) := LinearMap.pi fun k' => ∑ l, J (a k') l • LinearMap.proj l
    have hM : Function.Injective M := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v core_arithmetic_eq_lem_15176
      refine key v fun k' => ?_
      have hk := congrFun core_arithmetic_eq_lem_15176 k'
      simpa [M, mul_comm] using hk
    simpa using LinearMap.finrank_le_finrank_of_injective hM
  have h2 : Fintype.card κ' ≤ Fintype.card κ := by
    simpa using hli.fintype_card_le_finrank
  refine ⟨a ∘ Fintype.equivOfCardEq (le_antisymm h1 h2), fun v core_arithmetic_eq_lem_15176 => key v fun k' => ?_⟩
  simpa using core_arithmetic_eq_lem_15176 ((Fintype.equivOfCardEq (le_antisymm h1 h2)).symm k')

private theorem deriv_sum_eq_of_mvpoly_poly_lem_22 {σ τ L : Type} [Fintype σ] [Fintype τ] [Field L] {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) (v y : τ → L) :
    ∑ l, v l * aeval y (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (y ∘ f) (pderiv o P) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro l hl
    rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hmem
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hmem)
    exact hl ⟨o, rfl⟩
  · intro o
    rw [pderiv_rename hf, aeval_rename]

private theorem matrix_linear_prop_of_inj_lem {σ σ' K : Type} [CommRing K] {g : ℕ} {w : σ → K} (w' : σ' → K)
    {φ : σ → σ'} (hφ : Function.Injective φ) (hw : w' ∘ φ = w) (h : Exceptional g w) : Exceptional g w' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename φ H, fun h0 => hH (rename_injective φ hφ (by simpa using h0)),
    (combinatorics_graph_eq_lem_6106 σ σ' g g H H).2.2.2.2.2.2.2.2.2.1 hb φ, ?_⟩
  rw [aeval_rename, hw, hz]

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (hg : g ≤ g')
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) g g' H H).1 hg hb, hz⟩

private theorem matrix_linear_prop_of_mvpoly_poly_lem_366 {n N A : ℕ} {L : Type} [Field L] (t : Fin n → L) (x : Fin N → L)
    (b : Fin N ⊕ Fin A → L) (P : Fin N → MvPolynomial (Option (Fin n)) ℤ)
    (R : Fin N ⊕ Fin A → MvPolynomial (Fin N ⊕ (Fin N ⊕ Fin A)) ℤ)
    (hP0 : ∀ p, aeval (fun o : Option (Fin n) => o.elim (x p) t) (P p) = 0)
    (hP1 : ∀ p, aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none (P p)) ≠ 0)
    (h_step_hyp_14068 : ∀ k, aeval (Sum.elim x b) (R k) = 0)
    (hR : ∀ v : Fin N ⊕ Fin A → L, (∀ k, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (R k)) = 0) → v = 0) :
    IsMvpolyPolyPropPred238 (Finset.univ.map Function.Embedding.inl)
      (Sum.elim (fun _ => 0) (Sum.elim (fun p => rename (fun o : Option (Fin n) => o.elim (Sum.inr (Sum.inl p)) Sum.inl)
        (P p)) fun k => rename Sum.inr (R k)))
      (Sum.elim t (Sum.elim x b)) := by
  classical
  set f : Fin N → Option (Fin n) → Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Fin A)) :=
    fun p o => o.elim (Sum.inr (Sum.inl p)) Sum.inl
  set y : Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Fin A)) → L := Sum.elim t (Sum.elim x b)
  have hf : ∀ p, Function.Injective (f p) := by
    intro p o o' h
    rcases o with _ | j <;> rcases o' with _ | j'
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simpa [f] using h
  have hT : ∀ i : Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Fin A)), i ∈ Finset.univ.map Function.Embedding.inl ↔ i.isLeft := by
    intro i
    cases i <;> simp
  have hyf : ∀ p, y ∘ f p = fun o => o.elim (x p) t := by
    intro p
    funext o
    cases o <;> rfl
  refine ⟨?_, ?_⟩
  · rintro (j | p | k) hi
    · exact absurd ((hT _).2 rfl) hi
    · simp only [Sum.elim_inr, Sum.elim_inl]
      rw [aeval_rename, hyf]
      exact hP0 p
    · simp only [Sum.elim_inr]
      rw [aeval_rename]
      exact h_step_hyp_14068 k
  · intro v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
    have hvx : ∀ p, v (Sum.inr (Sum.inl p)) = 0 := by
      intro p
      have hp := core_arithmetic_eq_lem_15176 (Sum.inr (Sum.inl p)) (by simp [hT])
      simp only [Sum.elim_inr, Sum.elim_inl] at hp
      rw [deriv_sum_eq_of_mvpoly_poly_lem_22 (hf p), hyf, Fintype.sum_option] at hp
      rw [Finset.sum_eq_zero (fun j _ => by rw [show f p (some j) = Sum.inl j from rfl,
        abs_sum_le_lem_246 _ ((hT _).2 rfl), zero_mul]), add_zero] at hp
      exact (mul_eq_zero.1 hp).resolve_right (hP1 p)
    have hvb : (fun k => v (Sum.inr (Sum.inr k))) = 0 := by
      refine hR _ fun k => ?_
      have hk := core_arithmetic_eq_lem_15176 (Sum.inr (Sum.inr k)) (by simp [hT])
      simp only [Sum.elim_inr] at hk
      rw [deriv_sum_eq_of_mvpoly_poly_lem_22 Sum.inr_injective, Fintype.sum_sum_type] at hk
      simpa [hvx, y] using hk
    funext i
    rcases i with j | p | k
    · exact abs_sum_le_lem_246 _ ((hT _).2 rfl)
    · exact hvx p
    · exact congrFun hvb k

theorem matrix_linear_eq_lem_6960 : IsWittSubspaceEqPred510 := by
  intro G G' hG h_eq_hyp_9320 s n Q L _ _ t x hs hQ hn hx hP S b h_nat_deg_hyp_62 l
  classical
  obtain ⟨e, he⟩ := sum_eq_zero_lem_132
    (fun i (k : Fin Q.N ⊕ Fin Q.A) => aeval (Sum.elim x b) (pderiv (Sum.inr k) (Q.IsSubmoduleMatrixMatrixIffPred S i)))
    (hQ.core_arithmetic_eq_lem_5498 L x S b hx h_nat_deg_hyp_62)
  choose P hPb hP0 hP1 using hP
  have h_step_hyp_35400 := matrix_linear_prop_of_mvpoly_poly_lem_366 t x b P (fun k => Q.IsSubmoduleMatrixMatrixIffPred S (e k)) hP0 hP1 (fun k => h_nat_deg_hyp_62 (e k)) he
  have hT : ∀ i : Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A)),
      i ∈ Finset.univ.map Function.Embedding.inl ↔ i.isLeft := by
    intro i
    cases i <;> simp
  have hcard : Fintype.card (Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A))) ≤ 2 * s := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hs.1
    omega
  have hbl := h_eq_hyp_9320.2.2.2.2.2.2.2.2.2.1 (2 * s) _ L _ _ _ hcard (fun i hi => by
    rcases i with j | p | k
    · exact absurd ((hT _).2 rfl) hi
    · exact (combinatorics_graph_eq_lem_6106 (Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A))) Unit s (2 * s) (rename _ (P p)) 0).1 (by omega)
        ((combinatorics_graph_eq_lem_6106 _ _ s s (P p) (P p)).2.2.2.2.2.2.2.2.2.1 (hPb p) _)
    · exact (combinatorics_graph_eq_lem_6106 (Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A))) Unit s (2 * s) (rename Sum.inr (Q.IsSubmoduleMatrixMatrixIffPred S (e k))) 0).1
        (by omega) ((combinatorics_graph_eq_lem_6106 _ _ s s (Q.IsSubmoduleMatrixMatrixIffPred S (e k)) (Q.IsSubmoduleMatrixMatrixIffPred S (e k))).2.2.2.2.2.2.2.2.2.1 ((hs.2 (e k)).2 S).1 Sum.inr))
    h_step_hyp_35400 (Sum.inr (Sum.inr l))
  let π : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A)))) → Fin n :=
    fun u => Sum.getLeft u.1 ((hT _).1 u.2)
  have hπ : Function.Injective π := by
    rintro ⟨(j | _), hu⟩ ⟨(j' | _), hu'⟩ h
    · exact Subtype.ext (congrArg Sum.inl h)
    all_goals simp [hT] at hu hu'
  have hw : (fun o : Option (Fin n) => o.elim (b l) t) ∘ Option.map π =
      fun o => o.elim (Sum.elim t (Sum.elim x b) (Sum.inr (Sum.inr l))) fun u => Sum.elim t (Sum.elim x b) u.1 := by
    funext o
    rcases o with _ | ⟨(j | _), hu⟩
    · rfl
    · rfl
    · simp [hT] at hu
  have hsize : G (2 * s) ≤ G' s := by
    have hle : ∀ c, c ≤ G c := fun c =>
      (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) (c + 2)).trans (hG.1.2 c))
    have core_arithmetic_le_of_exp_norm_lem : ∀ k c, c ≤ G^[k] c := by
      intro k c
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hle _)
    have h2 : 2 * s ≤ G s := by
      have hsq : 2 * s ≤ (s + 2) ^ 2 := by nlinarith
      exact hsq.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.1.2 s))
    calc G (2 * s) ≤ G (G s) := hG.1.1 h2
      _ = G^[2] s := rfl
      _ ≤ G^[97] (G^[2] s) := core_arithmetic_le_of_exp_norm_lem 97 _
      _ = G^[99] s := (Function.iterate_add_apply G 97 2 s).symm
      _ ≤ G' s := hG.2 s
  exact artin_galois_prop_lem_3028 hsize (matrix_linear_prop_of_inj_lem _ (Option.map_injective hπ) hw hbl)

end Arithmetic2.MilnorWood.Cone
