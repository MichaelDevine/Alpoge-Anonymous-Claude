import Proofs.MvPolynomial.MvpolyPolyFinrank14

open MvPolynomial
noncomputable section
namespace aux_sym_5167.aux_sym_9444

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

def aux_sym_5523 (U : Submodule K (MvPolynomial φ L)) (a : φ → ℕ) :
    Submodule K (Polynomial (MvPolynomial φ L)) :=
  Submodule.span K (Set.range fun v => Polynomial.C (X v ^ a v)) ⊔
    U.map ((Polynomial.monomial 1).restrictScalars K)

private theorem mvpoly_lin_indep_lem (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    LinearIndependent K (fun v => (X v ^ a v : MvPolynomial φ L)) := by
  classical
  have hinj : Function.Injective fun v => Finsupp.single v (a v) := by
    intro v w hvw
    by_contra aux_sym_8036
    have := congrArg (fun f => f v) hvw
    simp [Ne.symm aux_sym_8036] at this
    exact ha v this
  have hL : LinearIndependent L (fun v => (X v ^ a v : MvPolynomial φ L)) := by
    have := (MvPolynomial.basisMonomials φ L).linearIndependent.comp _ hinj
    convert this using 1
    funext v
    simp [X_pow_eq_monomial]
  refine hL.restrict_scalars ?_
  intro c d hcd
  simp only [Algebra.smul_def, mul_one] at hcd
  exact (algebraMap K L).injective hcd

private theorem mvpoly_poly_eq_lem_5 {U : Submodule K (MvPolynomial φ L)} {a : φ → ℕ}
    {y : Polynomial (MvPolynomial φ L)} (hy : y ∈ aux_sym_5523 U a) :
    y.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) ∧
      ∃ u ∈ U, y = Polynomial.C (y.coeff 0) + Polynomial.monomial 1 u := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hq
  have key : p = Polynomial.C (p.coeff 0) ∧
      p.coeff 0 ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    clear hy hq
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      dsimp only
      rw [Polynomial.coeff_C_zero]
      exact ⟨rfl, Submodule.subset_span ⟨v, rfl⟩⟩
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, by simpa using Submodule.add_mem _ hx.2 hy.2⟩
      rw [Polynomial.coeff_add, map_add, ← hx.1, ← hy.1]
    | smul c x _ hx =>
      refine ⟨?_, by simpa using Submodule.smul_mem _ c hx.2⟩
      rw [Polynomial.coeff_smul, ← Polynomial.smul_C, ← hx.1]
  have hc : (p + ((Polynomial.monomial 1).restrictScalars K) u).coeff 0 = p.coeff 0 := by simp
  rw [hc]
  exact ⟨key.2, u, hu, by rw [LinearMap.restrictScalars_apply, ← key.1]⟩

theorem mvpoly_poly_le_lem_33 [Infinite K] [Fintype φ] (h_step_32633 : mvpolyPolyCardDef_7)
    (hnorm : AuxNs990) (U : Submodule K (MvPolynomial φ L)) (hU : U.FG) (a : φ → ℕ) (ha : ∀ v, a v ≠ 0) :
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial φ L) (s : ℕ), (∀ v, h v ∈ U) ∧
      Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
        Submodule.span L (insert (Polynomial.monomial 1 f₀)
            (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
          Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
        ⨆ j ≤ s, Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ j := by
  classical
  let π : Polynomial (MvPolynomial φ L) →ₗ[K] MvPolynomial φ L :=
    (Polynomial.lcoeff (MvPolynomial φ L) 0).restrictScalars K
  have hπ : ∀ y, π y = y.coeff 0 := fun y => rfl
  have hli := mvpoly_lin_indep_lem (K := K) (L := L) a ha
  have h_step_27299 : ∀ v, Polynomial.C (X v ^ a v) ∈ aux_sym_5523 U a := fun v =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have h_step_50201 : (aux_sym_5523 U a).map π =
      Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (mvpoly_poly_eq_lem_5 hy).1
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨_, h_step_27299 v, by rw [hπ, Polynomial.coeff_C_zero]⟩
  have h_step_32394 : Module.finrank K (Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L))) =
      Fintype.card φ := finrank_span_eq_card hli
  have h_step_22893 : (aux_sym_5523 U a).FG := (Submodule.fg_span (Set.finite_range _)).sup (hU.map _)
  obtain ⟨V', s, h_step_29783, h_step_40361, h_step_46559, aux_sym_5406⟩ := hnorm K L (Polynomial (MvPolynomial φ L)) (MvPolynomial φ L)
    (Fintype.card φ + 1) (aux_sym_5523 U a) π (h_step_32633 L φ) h_step_22893 (by rw [h_step_50201, h_step_32394]; omega)
  have hq : ∀ v, ∃ q ∈ V', π q = X v ^ a v := fun v => by
    have : X v ^ a v ∈ V'.map π := by rw [h_step_46559, h_step_50201]; exact Submodule.subset_span ⟨v, rfl⟩
    exact Submodule.mem_map.mp this
  choose q h_step_54945 h_step_1270 using hq
  have hh : ∀ v, ∃ u ∈ U, q v = Polynomial.C (X v ^ a v) + Polynomial.monomial 1 u := fun v => by
    obtain ⟨-, u, hu, heq⟩ := mvpoly_poly_eq_lem_5 (h_step_29783 (h_step_54945 v))
    refine ⟨u, hu, ?_⟩
    rw [← h_step_1270 v, hπ]
    exact heq
  choose h h_step_36991 h_step_19629 using hh
  have : FiniteDimensional K (aux_sym_5523 U a) := Module.Finite.iff_fg.mpr h_step_22893
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le h_step_29783
  have aux_sym_5181 : Module.finrank K (LinearMap.ker (π.domRestrict V')) ≤ 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V')
    have h2 : Module.finrank K (LinearMap.range (π.domRestrict V')) = Fintype.card φ := by
      rw [LinearMap.range_domRestrict, h_step_46559, h_step_50201, h_step_32394]
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp aux_sym_5181
  have hw0 : π ((w : V') : Polynomial (MvPolynomial φ L)) = 0 := w.2
  obtain ⟨-, f₀, hf₀, hwf⟩ := mvpoly_poly_eq_lem_5 (h_step_29783 (w : V').2)
  rw [← hπ, hw0, map_zero, zero_add] at hwf
  have h_step_26873 : Submodule.span L (V' : Set (Polynomial (MvPolynomial φ L))) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
        (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) := by
    rw [Submodule.span_le]
    intro y hy
    apply Submodule.span_le_restrictScalars K L
    have hyS : π y ∈ Submodule.span K (Set.range fun v => (X v ^ a v : MvPolynomial φ L)) := by
      rw [← h_step_50201, ← h_step_46559]; exact Submodule.mem_map_of_mem hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hyS
    have hr : y - ∑ v, c v • q v ∈ V' := V'.sub_mem hy (V'.sum_mem fun v _ => V'.smul_mem _ (h_step_54945 v))
    have hrk : (⟨_, hr⟩ : V') ∈ LinearMap.ker (π.domRestrict V') := by
      rw [LinearMap.mem_ker]
      change π (y - ∑ v, c v • q v) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, h_step_1270]
      rw [hc, sub_self]
    obtain ⟨d, hd⟩ := hw ⟨_, hrk⟩
    have hd' : d • ((w : V') : Polynomial (MvPolynomial φ L)) = y - ∑ v, c v • q v :=
      congrArg (fun z : LinearMap.ker (π.domRestrict V') => ((z : V') : Polynomial (MvPolynomial φ L))) hd
    have hy' : y = d • Polynomial.monomial 1 f₀ +
        ∑ v, c v • (Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v)) := by
      rw [← hwf, hd']
      simp only [← h_step_19629]
      abel
    rw [hy']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩)))
  refine ⟨f₀, hf₀, h, s, h_step_36991, le_trans aux_sym_5406 ?_⟩
  gcongr ?_ * _ ⊔ _

end aux_sym_5167.aux_sym_9444
