module

public import Proofs.Measure.MeasureMvpolyMatrix36
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4409
open MvPolynomial

theorem mvpoly_alg_hom_eq_lem_25 {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A)
    (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have := Algebra.isMulCommutative_adjoin K (s := Set.range ν)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact h a b)
  open scoped IsMulCommutative in
  exact ⟨(Algebra.adjoin K (Set.range ν)).val.comp
    (aeval fun a => ⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩), fun a => by simp⟩

theorem aux_lem_44 {K V σ : Type} [Field K] [AddCommGroup V] [Module K V]
    (π : MvPolynomial σ K →ₗ[K] V) (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π)
    (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have aux_sym_2720 : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) =
      restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have hd : Disjoint (restrictSupport K s) (LinearMap.ker π) := by
    rw [ker, Submodule.disjoint_def]
    exact fun x h1 h2 => support_eq_empty.1 (Finset.coe_eq_empty.1
      (Set.subset_empty_iff.1 fun m hm => h2 hm (h1 hm)))
  have hsup : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      Set.union_compl_self, ← restrictSupport_eq_span, restrictSupport_univ]
  have e := congrArg (Submodule.map π) hsup
  rw [Submodule.map_sup, ← ker, show (LinearMap.ker π).map π = ⊥ from
    eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 le_rfl), sup_bot_eq, Submodule.map_top,
    LinearMap.range_eq_top.2 surj, ← aux_sym_2720, ← Submodule.span_image, ← Set.range_comp] at e
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) := by
    simpa [Function.comp_def] using
      (basisMonomials σ K).linearIndependent.comp _ Subtype.val_injective
  exact ⟨Module.Basis.mk (li.map (aux_sym_2720 ▸ hd)) e.ge, fun a => Module.Basis.mk_apply _ _ _⟩

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E]
  {t : aux_sym_9450.aux_sym_87 dep →₀ E}

theorem aux_lem_29027 (h : aux_sym_9450.AuxNs5071 p K t) {Q Q' : (ι → ℕ) → Prop} {x y : E}
    (hx : x ∈ aux_sym_9450.aux_sym_2433 p K t Q)
    (hy : y ∈ aux_sym_9450.aux_sym_2433 p K t Q') : Commute x y := by
  refine Commute.span_left (fun a ha => Commute.span_right (fun b hb => ?_) y hy) x hx
  obtain ⟨I, -, rfl⟩ := ha
  obtain ⟨J, -, rfl⟩ := hb
  exact h.aux_sym_306 I J

omit [DecidableEq ι] [Infinite K] in
theorem finset_prod_eq_of_alg_hom_lem (μ : aux_sym_9450.AuxStruct4 K dep →ₐ[K] E) (a : aux_sym_9450.aux_sym_87 dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList, map_mul,
    map_list_prod, C_1, map_one, one_mul, List.map_map]
  simp only [Function.comp_def, map_pow]

omit [Fact p.Prime] in
theorem sum_lem_42 (ω : ι → ℝ) (a : aux_sym_9450.aux_sym_87 dep) :
    aux_sym_9450.aux_sym_10383 p ω a =
      ∑ l, ω l * aux_sym_9450.aux_sym_10383 p (aux_sym_9450.aux_sym_5845 {l}) a := by
  simp only [aux_sym_9450.aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [aux_sym_9450.aux_sym_5845, Ne.symm hl])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [aux_sym_9450.aux_sym_5845, nsmul_eq_mul]
  ring

omit [Fact p.Prime] in
theorem aux_eq_lem_9894 {s a : aux_sym_9450.aux_sym_87 dep}
    (h : ∀ l, aux_sym_9450.aux_sym_10383 p (aux_sym_9450.aux_sym_5845 {l}) s =
      aux_sym_9450.aux_sym_10383 p (aux_sym_9450.aux_sym_5845 {l}) a) (ω : ι → ℝ) :
    aux_sym_9450.aux_sym_10383 p ω s = aux_sym_9450.aux_sym_10383 p ω a := by
  rw [sum_lem_42, sum_lem_42]
  simp only [h]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4409
