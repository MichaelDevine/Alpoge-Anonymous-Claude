module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
variable {p : ℕ} [Fact p.Prime]

abbrev IsMultiplicativeSpectrumPoint (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (ArtinGaloisStruct14 p)
abbrev poly_eq_lem_2 (d : ArtinGaloisStruct14 p) : IsMultiplicativeSpectrumPoint p := span (ZMod p) {d}
abbrev artinGaloisDef_50 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : IsMultiplicativeSpectrumPoint p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : IsMultiplicativeSpectrumPoint p := artinGaloisDef_50 p (Finset.range n)

theorem supp_iff_lem_66 {s : Finset ℕ} {v : ArtinGaloisStruct14 p} : v ∈ artinGaloisDef_50 p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem matrix_linear_iff_lem_1042 {n : ℕ} {v : ArtinGaloisStruct14 p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [supp_iff_lem_66]
theorem zmod_eq_lem_512 (i : ℕ) (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (artinGaloisDef_50 p s) := by
  rw [artinGaloisDef_50, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem matrix_linear_eq_lem_12368 : artinGaloisDef_50 p ∅ = ⊥ := by simp [artinGaloisDef_50]
theorem supp_iff_lem_44 (i : ℕ) (s : Finset ℕ) : artinGaloisDef_50 p (insert i s) = poly_eq_lem_2 (e p i) ⊔ artinGaloisDef_50 p s := by
  rw [artinGaloisDef_50, artinGaloisDef_50, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem matrix_linear_iff_lem_382 {i : ℕ} {s : Finset ℕ} : e p i ∈ artinGaloisDef_50 p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => supp_iff_lem_66.2 fun j hj => ?_⟩
  · simpa [e] using supp_iff_lem_66.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem matrix_linear_eventually_lem_140 (s : Finset ℕ) (i : ℕ) : artinGaloisDef_50 p s ⊓ LinearMap.ker (IsZmodEventuallyPred p i) = artinGaloisDef_50 p (s.erase i) := by
  ext v
  simp only [mem_inf, supp_iff_lem_66, LinearMap.mem_ker, zmod_eq_lem_512, Finset.mem_erase]
  grind

theorem supp_eventually_lem_4 (v : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine matrix_linear_iff_lem_1042.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem matrix_linear_eventually_of_zmod_lem_6 (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => supp_eventually_lem_4 v] with n hn using span_le.2 hn

theorem finrank_zmod_eq_lem_4 {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(poly_eq_lem_2 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (poly_eq_lem_2 d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem matrix_linear_eq_lem_4916 {B : IsMultiplicativeSpectrumPoint p} {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    poly_eq_lem_2 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v core_arithmetic_eq_lem_15176 => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem core_arithmetic_eq_lem_15176 (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrank_zmod_eq_lem_8 {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrank_zmod_eq_lem_4 (d := d) fun h' => h (mem_inf.1 h').2, matrix_linear_eq_lem_4916 hd h]
theorem matrix_linear_eq_lem_13008 {C : IsMultiplicativeSpectrumPoint p} {u v : ArtinGaloisStruct14 p} (hu : u ∉ C) (core_arithmetic_eq_lem_15176 : v ∉ poly_eq_lem_2 u ⊔ C) : u ∉ poly_eq_lem_2 v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine core_arithmetic_eq_lem_15176 (((poly_eq_lem_2 u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem matrix_linear_prop_of_zmod_lem_4 {P : IsMultiplicativeSpectrumPoint p → Prop} {C B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (poly_eq_lem_2 d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (ArtinGaloisStruct14 p), (t : Set (ArtinGaloisStruct14 p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (ArtinGaloisStruct14 p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem sum_exists_lem_64 {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} (hd : d ∉ B) :
    ∃ φ : PolynomialRingsNs232 p, MatrixLinearNs2146 p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((matrix_linear_eventually_of_zmod_lem_6 B).and (supp_eventually_lem_4 d)).exists
  let φ : PolynomialRingsNs232 p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v core_arithmetic_eq_lem_15176 => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, core_arithmetic_eq_lem_15176⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, core_arithmetic_eq_lem_15176⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB core_arithmetic_eq_lem_15176), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem core_arithmetic_eq_lem_15176), mul_zero]
theorem matrix_linear_eventually_of_zmod_lem {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} (hd : d ∉ B) : ∃ g : MatrixLinearNs2728 p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (primeDef_232 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := sum_exists_lem_64 hd
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [matrix_linear_eventually_of_zmod_lem_6 (B.map (g⁻¹).1.toLinearMap)] with n hn v core_arithmetic_eq_lem_15176
  have log_eventually_lem_8 : v n = 0 := matrix_linear_iff_lem_1042.1 (hn core_arithmetic_eq_lem_15176) n le_rfl
  have sum_ne_zero_of_abs_lem : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := core_arithmetic_eq_lem_15176
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem core_arithmetic_le_lem_1182 {u v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hu : u ∉ poly_eq_lem_2 v) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' core_arithmetic_eq_lem_15176).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 _ ind
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def artin_galois_exists_of_submodule_lem (B : IsMultiplicativeSpectrumPoint p) : Subgroup (MatrixLinearNs2728 p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem matrix_linear_eventually_lem_126 (g : MatrixLinearNs2728 p) : ∀ᶠ n in atTop, g ∈ artin_galois_exists_of_submodule_lem (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (MatrixLinearNs2728.matrix_linear_eventually_lem_62 g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine matrix_linear_iff_lem_1042.trans (.trans (forall₂_congr fun i hi => ?_) matrix_linear_iff_lem_1042.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, zmod_eq_lem_512] at this
  rw [this]
theorem matrix_linear_eq_lem_388 {B : IsMultiplicativeSpectrumPoint p} {g : MatrixLinearNs2728 p} (hg : g ∈ artin_galois_exists_of_submodule_lem B) (φ : PolynomialRingsNs232 p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (IsAbsZmodEqPred2 g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem matrix_linear_eq_lem_8888 {B : IsMultiplicativeSpectrumPoint p} {g : MatrixLinearNs2728 p} (hg : g ∈ artin_galois_exists_of_submodule_lem B) : B.map g.1.toLinearMap = B := by
  simpa using matrix_linear_eq_lem_388 hg 0

end PlacedTensorLiouville.MatrixLinearNs370.Top
