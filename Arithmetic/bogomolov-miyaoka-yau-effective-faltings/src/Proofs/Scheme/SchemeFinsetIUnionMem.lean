import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs6387
open AlgebraicGeometry CategoryTheory

theorem aux_mem_lem_5 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : aux_decl_937 β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem aux_mem_lem_32 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : aux_decl_937 β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (aux_mem_lem_32 hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem sum_lem_261 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (aux_sym_6799 zy : Fin n → L)
    (hx : ∀ l, algHomDef_4 p (x l) (aux_sym_6799 l)) (hy : ∀ l, algHomDef_4 p (y l) (zy l)) :
    algHomDef_4 p (∑ l, x l * y l) (∑ l, aux_sym_6799 l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end AuxNs6387

open AlgebraicGeometry CategoryTheory AuxNs6387

theorem AuxNs6387 : auxDef_2155 := by
  intro _ h_step_18378 h_step_51550 h_step_22749 _ h_step_17529 h_step_45056 Φ ι κ _ _ W V U S S' h_step_36548 h_step_53501 h_step_34015 h_step_7917
  have h_step_31253 : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, auxDef_11757 (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), auxDef_10329 Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := h_step_45056 Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (h_step_7917 i j).1
        (h_step_34015 i).2.1 h.2 ((h_step_7917 i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using h_step_31253
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (h_step_7917 i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, auxDef_11757 (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, auxDef_11757 (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((h_step_18378 Φ.X).2.2 _ h _ z ((h_step_34015 i).1 hz)).1
  obtain ⟨h_step_44400, h_step_33780⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨aux_sym_10678, hN1⟩ := h_step_17529 Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) h_step_36548 fun i =>
    ⟨(h_step_34015 i).2.2.1.union (hG i).1, fun f hf => hf.elim ((h_step_34015 i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := h_step_17529 Φ.X (Φ.π ≫ Φ.b) κ U A h_step_53501 hA
  refine ⟨aux_sym_10678 * N2 * (2 * (aux_sym_10678 * N2 * (aux_sym_10678 * N2))) ^ h_step_44400, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have h_step_31633 : aux_sym_10678 ∣ aux_sym_10678 * N2 * (2 * (aux_sym_10678 * N2 * (aux_sym_10678 * N2))) ^ h_step_44400 :=
    (dvd_mul_right aux_sym_10678 N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, aux_sym_6589⟩ := hpS f (Or.inl hf)
    exact ⟨z, aux_mem_lem_5 hβ h_step_31633 hz, aux_sym_6589⟩
  obtain ⟨j, h_step_12684, h_step_290⟩ := hN2 L q β' hβ'
  have hpV : aux_sym_234 p ∈ Φ.π ⁻¹ᵁ V i := (h_step_34015 i).1 hpi
  have hqV : aux_sym_234 q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : aux_sym_234 (q ≫ Φ.π) = aux_sym_234 (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : aux_sym_234 (q ≫ Φ.π) = Φ.π (aux_sym_234 q) := rfl
    have aux_sym_7858 : aux_sym_234 (spec σ ≫ p ≫ Φ.π) = Φ.π (aux_sym_234 (spec σ ≫ p)) := rfl
    have aux_sym_755 : aux_sym_234 (spec σ ≫ p) = aux_sym_234 p := ((h_step_51550 Φ.X E p).2.2 L σ).1
    show Φ.π (aux_sym_234 q) ∈ V i
    rw [← e2, e1, aux_sym_7858, aux_sym_755]
    exact hpV
  refine ⟨j, h_step_12684, fun f hf => ?_⟩
  have h_step_9062 : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨aux_sym_234 q, trivial, h_step_12684, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f h_step_9062
  have ha : ∀ l, ∃ z ∈ β' N2, algHomDef_4 q (coef i j f l) z := fun l =>
    h_step_290 _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, h_step_9062, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' aux_sym_10678, algHomDef_4 q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, aux_sym_6589⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, h_step_9062, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps aux_sym_10678 hz, ?_⟩
    rw [← hh] at aux_sym_6589 ⊢
    have s1 := ((h_step_51550 Φ.X E p).2.1 _ h _ z hpV).1 aux_sym_6589
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((h_step_22749 Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have aux_sym_7098 := (((h_step_22749 Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at aux_sym_7098
    have aux_sym_9858 := (((h_step_22749 Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 aux_sym_7098
    rw [← Scheme.Hom.app_eq_appLE] at aux_sym_9858
    exact ((h_step_51550 Φ.X L q).2.1 _ h _ _ hqV).2 aux_sym_9858
  choose aux_sym_3384 hza hva using ha
  choose aux_sym_7740 h_step_52450 h_step_9735 using hg
  have aux_sym_6589 := sum_lem_261 q _ _ _ _ hva h_step_9735
  rw [← hfeq] at aux_sym_6589
  refine ⟨∑ l, aux_sym_3384 l * aux_sym_7740 l, ?_, aux_sym_6589⟩
  have hlen : len i j f ≤ h_step_44400 :=
    h_step_33780 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, h_step_9062, rfl⟩⟩⟩)
  refine aux_mem_lem_5 hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (aux_mem_lem_32 hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact aux_mem_lem_5 hβ' (dvd_mul_left N2 aux_sym_10678) (hza l)
  · exact aux_mem_lem_5 hβ' (dvd_mul_right aux_sym_10678 N2) (h_step_52450 l)

end aux_sym_5167.AuxNs2369.AuxNs409
