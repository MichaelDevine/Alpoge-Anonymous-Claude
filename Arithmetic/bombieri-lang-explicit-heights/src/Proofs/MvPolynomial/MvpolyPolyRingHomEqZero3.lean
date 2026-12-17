import Proofs.MvPolynomial.MvpolyIdealLocalizationEq7
import Proofs.MvPolynomial.MvpolyPolyLocalization8

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs5598

open MvPolynomial V.aux_sym_956 AuxNs1926

theorem aeval_eq_zero_of_mvpoly_complex_lem (hC : mvpolyCoeffMultisetDef) {N : ℕ} {T : List ℕ} {Q : List AuxNs44}
    (h_step_37502 : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (hx : AuxNs4317 T x) (hR : AuxNs141 N T Q η)
    (hB : AuxNs1162 N η x) (g : MvPolynomial (Fin N) ℚ) (hg : aeval (fun i : Fin N => x i) g = 0) :
    aeval (fun i : Fin N => η i) g = 0 := by
  by_contra hw
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have halg : ∀ i < N, IsAlgebraic R₀ (η i) := by
    intro i hi
    by_cases h_step_53039 : i ∈ T
    · have h₁ : η i = η (T.get ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h_step_53039⟩) := by
        rw [List.idxOf_get]
      have h₂ : η i ∈ R₀ := h₁ ▸ Algebra.subset_adjoin ⟨_, rfl⟩
      exact isAlgebraic_algebraMap (R := R₀) (A := ℂ) ⟨η i, h₂⟩
    · exact aux_lem_13605 hC T η _ _ ((hR i hi).resolve_left h_step_53039)
  have hS : ∀ g : MvPolynomial (Fin N) ℚ,
      aeval (fun i : Fin N => η i) g ∈ Subalgebra.algebraicClosure R₀ ℂ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℚ R₀ ℂ]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p j hp =>
      simpa using mul_mem hp ((Subalgebra.mem_algebraicClosure R₀ ℂ).2 (halg j j.2))
  obtain ⟨q, aux_sym_2439, hq⟩ := ((Subalgebra.mem_algebraicClosure R₀ ℂ).1 (hS g)).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hw)
  have hsurj : ∀ c : R₀, ∃ h : MvPolynomial (Fin T.length) ℚ,
      aeval (fun l => η (T.get l)) h = c := by
    intro c
    have h₂ : (c : ℂ) ∈ (aeval fun l : Fin T.length => η (T.get l) :
        MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] ℂ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact c.2
    obtain ⟨h, hh⟩ := h₂
    exact ⟨h, hh⟩
  choose G hG using hsurj
  let ι : Fin T.length → Fin N := fun l => ⟨T.get l, h_step_37502 _ (List.get_mem _ _)⟩
  let H : MvPolynomial (Fin N) ℚ :=
    ∑ j ∈ Finset.range (q.natDegree + 1), rename ι (G (q.coeff j)) * g ^ j
  have hG' : ∀ c, aeval ((fun i : Fin N => η i) ∘ ι) (G c) = c := hG
  have hH : aeval (fun i : Fin N => η i) H = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hq
    simp only [H, map_sum, map_mul, map_pow, aeval_rename, hG']
    simpa [Algebra.smul_def] using hq
  have hx₀ := aeval_eq_zero_of_mvpoly_complex_lem_6 hB H hH
  simp only [H, map_sum, map_mul, map_pow, aeval_rename, hg] at hx₀
  simp only [Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
    mul_one] at hx₀
  have hG₀ : G (q.coeff 0) = 0 := (algebraicIndependent_iff.1 hx) _ hx₀
  apply aux_sym_2439
  have := hG (q.coeff 0)
  rw [hG₀, map_zero] at this
  exact Subtype.ext this.symm

theorem _root_.aux_sym_5167.AuxNs5782.aux_lem_2570 : AuxNs5598 := by
  intro hC N T Q h_step_37502
  classical
  refine ⟨?_, fun η x hx hR hB => ?_⟩
  · by_cases hex : ∃ h_step_565, AuxNs4317 T h_step_565 ∧ AuxNs141 N T Q h_step_565
    swap
    · exact ⟨∅, fun η hη hr => (hex ⟨η, hη, hr⟩).elim⟩
    obtain ⟨h_step_565, aux_sym_6897, -⟩ := hex
    let t₀ : Fin T.length → ℂ := fun l => h_step_565 (T.get l)
    let u₀ : ℕ → ℂ := fun l => if h : l < T.length then t₀ ⟨l, h⟩ else 0
    let S : Fin N → Set ℂ := fun i => Set.range t₀ ∪ {a | AuxNs1551 (Q.getD i []) a u₀}
    have hS : ∀ i, (S i).Finite := fun i => (Set.finite_range t₀).union (of_complex_lem_747 hC _ _)
    let e : (Fin N → ℂ) → ℕ → ℂ := fun v i => if h : i < N then v ⟨i, h⟩ else 0
    have aux_sym_5944 := (Set.Finite.pi (t := S) hS).image e
    refine ⟨aux_sym_5944.toFinset, fun η hη hr => ?_⟩
    have := mvpoly_lem_77 (ι := Fin T.length)
    obtain ⟨σ, hσ⟩ := ring_hom_eq_of_complex_lem
      (aeval fun l : Fin T.length => η (T.get l) : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom
      (aeval t₀ : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom (by
        ext g
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        constructor <;> intro h
        · rw [(injective_iff_map_eq_zero _).1 hη g h, map_zero]
        · rw [(injective_iff_map_eq_zero _).1 aux_sym_6897 g h, map_zero])
    have h_step_52940 : ∀ l, σ (η (T.get l)) = t₀ l := fun l => by simpa using hσ (X l)
    have h_step_46044 : ⇑σ ∘ aux_sym_357 T η = u₀ := by
      rw [eq_of_list_lem_76 _ (map_zero σ)]
      funext l
      by_cases h : l < T.length
      · simp [aux_sym_357, u₀, h, ← h_step_52940 ⟨l, h⟩]
      · simp [aux_sym_357, u₀, h]
    have he : ∀ i : Fin N, e (fun i => σ (η i)) i = σ (η i) := fun i => by simp [e]
    have hrel : ∀ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => e (fun i => σ (η i)) i) f = σ (aeval (fun i : Fin N => η i) f) := by
      intro f
      have h_step_55675 : (fun i : Fin N => e (fun i => σ (η i)) i) = ⇑σ ∘ fun i : Fin N => η i := funext he
      rw [h_step_55675, aeval_eq_of_mvpoly_ring_hom_lem_31]
    refine ⟨e fun i => σ (η i), aux_sym_5944.mem_toFinset.2 ⟨fun i => σ (η i), fun i _ => ?_, rfl⟩,
      fun f hf => ?_, fun f hf => ?_⟩
    · by_cases h_step_53039 : (i : ℕ) ∈ T
      · refine Or.inl ⟨⟨T.idxOf (i : ℕ), List.idxOf_lt_length_iff.2 h_step_53039⟩, ?_⟩
        rw [← h_step_52940, List.idxOf_get]
      · refine Or.inr ?_
        obtain ⟨h₁, h₂⟩ := (hr i i.2).resolve_left h_step_53039
        have key : ∀ p : AuxNs44, p.val (aux_decl_83 (σ (η i)) u₀) = σ (p.val (aux_decl_83 (η i) (aux_sym_357 T η))) := by
          intro p
          rw [aux_lem_611 hC (aux_decl_83 (σ (η i)) u₀), aux_lem_611 hC (aux_decl_83 (η i) (aux_sym_357 T η)),
            aeval_eq_of_mvpoly_ring_hom_lem_31, aux_eq_lem_199, h_step_46044]
        exact ⟨by rw [key, h₁, map_zero], by rw [key]; exact (map_ne_zero σ).2 h₂⟩
    · rw [hrel, hf, map_zero]
    · rw [hrel] at hf
      exact (map_eq_zero_iff σ σ.injective).1 hf
  · have aux_sym_5181 : RingHom.ker (aeval (fun i : Fin N => η i) : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom =
        RingHom.ker (aeval fun i : Fin N => x i : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom := by
      ext g
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ⟨aeval_eq_zero_of_mvpoly_complex_lem_6 hB g, aeval_eq_zero_of_mvpoly_complex_lem hC h_step_37502 hx hR hB g⟩
    have := mvpoly_lem_77 (ι := Fin N)
    obtain ⟨σ, hσ⟩ := ring_hom_eq_of_complex_lem _ _ aux_sym_5181
    exact ⟨σ, fun i hi => by simpa using hσ (X ⟨i, hi⟩)⟩

end aux_sym_5167.AuxNs5782.AuxNs5598
