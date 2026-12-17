module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802.NumberFieldMvpolyNs16
open NumberField MvPolynomial
variable (S : AuxNs1802)

theorem aux_eq_lem_3136 {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : AuxNs53 H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  classical
  set n := hx.toFinset.card with hn
  have hfix : ∀ (c : Multiplicative H) (i j : ℕ), i < j → j ≤ n → τ c ^ i • x = τ c ^ j • x →
      τ c ^ n.factorial • x = x := by
    intro c i j hij hjn he
    have hd : τ c ^ (j - i) • x = x := by
      refine smul_left_cancel (τ c ^ i) ?_
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hij.le, he]
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans hjn)
    rw [hq, pow_mul]
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 hd) q)
  have key : ∀ c : Multiplicative H, τ c ^ n.factorial • x = x := by
    intro c
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (n + 1)) (t := hx.toFinset) (f := fun j => τ c ^ j • x)
      (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (fun j _ => hx.mem_toFinset.2 ⟨c ^ j, by simp only [map_pow]⟩)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hfix c i j h hj he
    · exact hfix c j i h hi he.symm
  obtain ⟨s, hs, hm⟩ := hH n.factorial (Nat.factorial_ne_zero n) _ (Multiplicative.toAdd b).2
  have hb : b = Multiplicative.ofAdd (⟨s, hs⟩ : H) ^ n.factorial := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd]
    exact Subtype.ext (by simp [hm])
  rw [hb, map_pow]
  exact key _

theorem aux_sym_10662 (σ τ : S.E ≃ₐ[S.k] S.E) : S.aux_sym_47 (σ * τ) = S.aux_sym_47 σ * S.aux_sym_47 τ := by
  ext p
  change S.G.map S.homogeneous ((σ * τ : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) p =
    S.G.map S.homogeneous (σ : S.E →ₐ[S.k] S.E) (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E) p)
  rw [AuxNs3590.AuxNs4382.aux_eq_lem_195]
  rfl

theorem aux_sym_324 : S.aux_sym_47 1 = 1 := by
  ext p
  change S.G.map S.homogeneous ((1 : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) p = p
  exact AuxNs3590.AuxStruct13.AuxNs346.ext
    (AuxNs3590.AuxNs4382.aux_lem_17408 S.G S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 p)) (AuxNs3590.AuxStruct13.aux_lem_21389 p)

theorem ne_zero_of_alg_hom_lem_14 (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.AuxStruct13 S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.aux_sym_47 σ ^ j) p = p := by
  classical
  have aux_sym_5406 : ∀ j : ℕ, S.aux_sym_47 σ ^ j = S.aux_sym_47 (σ ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, aux_sym_324]
    | succ j ih => rw [pow_succ, pow_succ, aux_sym_10662, ih]
  set x := p.1.rep with hx
  have hfin : (Set.pi Set.univ fun l => (minpoly S.k (x l)).rootSet S.E).Finite :=
    Set.Finite.pi fun l => Polynomial.rootSet_finite _ _
  have hmem : ∀ j : ℕ, (fun l => (σ ^ j) (x l)) ∈ Set.pi Set.univ fun l => (minpoly S.k (x l)).rootSet S.E := by
    intro j l _
    have hint : IsIntegral S.k (x l) := Algebra.IsIntegral.isIntegral _
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun j : ℕ => fun l => (σ ^ j) (x l)) hmem hfin
  refine ⟨j - i, (Nat.sub_pos_of_lt hij).ne', ?_⟩
  have hx' : (fun l => ((σ ^ (j - i) : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) (x l)) = x := funext fun l => by
    have hl := congrFun he l
    apply (σ ^ i).injective
    change (σ ^ i) ((σ ^ (j - i)) (x l)) = (σ ^ i) (x l)
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
    exact hl.symm
  rw [aux_sym_5406]
  change S.G.map S.homogeneous ((σ ^ (j - i) : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E) p = p
  have h := AuxNs3590.AuxNs4382.aux_lem_17408 S.G S.homogeneous ((σ ^ (j - i) : S.E ≃ₐ[S.k] S.E) : S.E →ₐ[S.k] S.E)
    (AuxNs3590.AuxStruct13.aux_lem_21389 p)
  rw [← hx, hx'] at h
  exact AuxNs3590.AuxStruct13.AuxNs346.ext h (AuxNs3590.AuxStruct13.aux_lem_21389 p)

theorem aux_iff_lem_1041 (O : ValuationSubring S.E) {p : S.G.AuxStruct13 S.E} {x} (h : p.AuxNs346 x) :
    S.Integral O p ↔ AuxNs5239 S.ω.Λ O x := by
  constructor
  · rintro ⟨y, hy, h_step_33697, o, ho, aux_sym_6589⟩
    obtain ⟨u, hu, rfl⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h hy
    have hy0 : (u • x) o ≠ 0 := fun h0 => by simp [h0] at aux_sym_6589
    have hx0 : x o ≠ 0 := fun h0 => hy0 (by simp [h0])
    refine ⟨o, ho, hx0, fun l => ?_⟩
    have hq : x l / x o = (u • x) l / (u • x) o := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_mul_left _ _ hu]
    rw [hq, ← O.valuation_le_one_iff, map_div₀, aux_sym_6589, div_one, O.valuation_le_one_iff]
    exact h_step_33697 l
  · rintro ⟨o, ho, hx0, hxl⟩
    refine ⟨(x o)⁻¹ • x, AuxNs3590.AuxStruct13.AuxNs346.smul h (inv_ne_zero hx0), fun l => ?_, o, ho, ?_⟩
    · simpa [div_eq_inv_mul] using hxl l
    · simp [inv_mul_cancel₀ hx0]

theorem AuxNs3413.aux_ne_zero_lem_470 {H₀ H : AddSubgroup (S.G.AuxStruct13 S.E)} (h : S.AuxNs3413 H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  obtain ⟨-, hfi, -⟩ := h
  refine ⟨(H₀.addSubgroupOf H).index, hfi.index_ne_zero, fun p hp => ?_⟩
  have := AddSubgroup.nsmul_index_mem (H₀.addSubgroupOf H) (⟨p, hp⟩ : H)
  rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at this

end AuxNs3019.AuxNs3294.AuxNs1802.NumberFieldMvpolyNs16
