module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14Part2

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
variable {p : ℕ} [Fact p.Prime]

abbrev IsMultiplicativeSpectrumPoint (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (ArtinGaloisStruct14 p)
abbrev poly_eq_lem_2 (d : ArtinGaloisStruct14 p) : IsMultiplicativeSpectrumPoint p := span (ZMod p) {d}
abbrev artinGaloisDef_50 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : IsMultiplicativeSpectrumPoint p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : IsMultiplicativeSpectrumPoint p := artinGaloisDef_50 p (Finset.range n)

theorem supp_iff_lem_66 {s : Finset ℕ} {v : ArtinGaloisStruct14 p} : v ∈ artinGaloisDef_50 p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem matrix_linear_iff_lem_1042 {n : ℕ} {v : ArtinGaloisStruct14 p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [supp_iff_lem_66]
theorem zmod_eq_lem_512 (i : ℕ) (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (artinGaloisDef_50 p s) := by
  rw [artinGaloisDef_50, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem matrix_linear_eq_lem_12368 : artinGaloisDef_50 p ∅ = ⊥ := by rw [artinGaloisDef_50, Finset.coe_empty, Finsupp.supported_empty]
theorem supp_iff_lem_44 (i : ℕ) (s : Finset ℕ) :
    artinGaloisDef_50 p (insert i s) = poly_eq_lem_2 (e p i) ⊔ artinGaloisDef_50 p s := by
  rw [artinGaloisDef_50, artinGaloisDef_50, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem matrix_linear_iff_lem_382 {i : ℕ} {s : Finset ℕ} : e p i ∈ artinGaloisDef_50 p s ↔ i ∈ s := by
  simp [supp_iff_lem_66, e, Finsupp.single_apply]; grind
theorem matrix_linear_eventually_lem_140 (s : Finset ℕ) (i : ℕ) :
    artinGaloisDef_50 p s ⊓ LinearMap.ker (IsZmodEventuallyPred p i) = artinGaloisDef_50 p (s.erase i) := by
  ext v; simp [supp_iff_lem_66, zmod_eq_lem_512]; grind
theorem supp_eventually_lem_4 (v : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    matrix_linear_iff_lem_1042.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem matrix_linear_eventually_of_zmod_lem_6 (B : IsMultiplicativeSpectrumPoint p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => supp_eventually_lem_4 v] with n hn
  exact hS ▸ span_le.2 fun v core_arithmetic_eq_lem_15176 => hn v core_arithmetic_eq_lem_15176

theorem finrank_zmod_eq_lem_4 {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(poly_eq_lem_2 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (poly_eq_lem_2 d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem matrix_linear_eq_lem_4916 {B : IsMultiplicativeSpectrumPoint p} {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    poly_eq_lem_2 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v core_arithmetic_eq_lem_15176 => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem core_arithmetic_eq_lem_15176 (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem finrank_zmod_eq_lem_8 {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_zmod_eq_lem_4 (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [matrix_linear_eq_lem_4916 hd h] at this
theorem matrix_linear_eq_lem_13008 {C : IsMultiplicativeSpectrumPoint p} {u v : ArtinGaloisStruct14 p} (hu : u ∉ C) (core_arithmetic_eq_lem_15176 : v ∉ poly_eq_lem_2 u ⊔ C) :
    u ∉ poly_eq_lem_2 v ⊔ C := fun h => core_arithmetic_eq_lem_15176 <| by
  have key (w : ArtinGaloisStruct14 p) : poly_eq_lem_2 w ⊔ C = span (ZMod p) (insert w (C : Set (ArtinGaloisStruct14 p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem matrix_linear_prop_of_zmod_lem_4 {P : IsMultiplicativeSpectrumPoint p → Prop} {C B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (poly_eq_lem_2 d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, h_step_hyp_38314, h_le_hyp_12744⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 h_step_hyp_38314) hD
    have h2 := finrank_zmod_eq_lem_4 h_le_hyp_12744
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(poly_eq_lem_2 d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD h_step_hyp_38314 h_le_hyp_12744 hP) (by rw [h2] at h3 ⊢; omega)

theorem sum_exists_lem_64 {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} (hd : d ∉ B) :
    ∃ φ : PolynomialRingsNs232 p, MatrixLinearNs2146 p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have h_mem_hyp_2074 : span (ZMod p) (Set.range fun i => (b i : ArtinGaloisStruct14 p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : ArtinGaloisStruct14 p) :
      Fin (finrank (ZMod p) B + 1) → ArtinGaloisStruct14 p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [h_mem_hyp_2074]⟩
  obtain ⟨φ, hφ, h⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : ArtinGaloisStruct14 p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v core_arithmetic_eq_lem_15176 => hB (by rwa [h_mem_hyp_2074])⟩
theorem matrix_linear_eventually_of_zmod_lem {B : IsMultiplicativeSpectrumPoint p} [FiniteDimensional (ZMod p) B] {d : ArtinGaloisStruct14 p} (hd : d ∉ B) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (primeDef_232 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h_diff_hyp_44, h_step_hyp_34598⟩ := sum_exists_lem_64 hd
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d] ![φ] (by simpa using hφ) (by simpa using h_diff_hyp_44)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [matrix_linear_eventually_of_zmod_lem_6 (B.map (g⁻¹).1.toLinearMap)] with n hn v core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 core_arithmetic_eq_lem_15176
    exact (hg.2 ▸ h_step_hyp_34598 w hw : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) w = 0)
  have h_eq_hyp_8526 : v n = 0 := matrix_linear_iff_lem_1042.1 (hn core_arithmetic_eq_lem_15176) n le_rfl
  ext j; simp [primeDef_232, IsMatrixLinearEventuallyPred18, Equiv.swap_apply_def]; grind
theorem core_arithmetic_le_lem_1182 {u v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hu : u ∉ poly_eq_lem_2 v) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, h_sum_hyp_218⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using core_arithmetic_eq_lem_15176,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 _ φ hφ h_sum_hyp_218
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def artin_galois_exists_of_submodule_lem (B : IsMultiplicativeSpectrumPoint p) : Subgroup (MatrixLinearNs2728 p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem matrix_linear_eventually_lem_84 (g : MatrixLinearNs2728 p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [matrix_linear_eventually_of_zmod_lem_6 ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, artinGaloisDef_50, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with convexMeasureDef_912 | convexMeasureDef_912
  · exact hn (mem_map_of_mem (matrix_linear_iff_lem_382.2 (Finset.mem_range.2 convexMeasureDef_912)))
  · rw [hN i convexMeasureDef_912]; exact matrix_linear_iff_lem_382.2 hi
theorem matrix_linear_eventually_lem_126 (g : MatrixLinearNs2728 p) : ∀ᶠ n in atTop, g ∈ artin_galois_exists_of_submodule_lem (A p n) := by
  filter_upwards [matrix_linear_eventually_lem_84 g, matrix_linear_eventually_lem_84 g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun core_arithmetic_eq_lem_15176 => g.1.symm_apply_apply v ▸ h₂ core_arithmetic_eq_lem_15176, fun core_arithmetic_eq_lem_15176 => h₁ core_arithmetic_eq_lem_15176⟩
theorem matrix_linear_eq_lem_8888 {B : IsMultiplicativeSpectrumPoint p} {g : MatrixLinearNs2728 p} (hg : g ∈ artin_galois_exists_of_submodule_lem B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v core_arithmetic_eq_lem_15176 =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using core_arithmetic_eq_lem_15176), by simp⟩
theorem matrix_linear_eq_lem_388 {B : IsMultiplicativeSpectrumPoint p} {g : MatrixLinearNs2728 p} (hg : g ∈ artin_galois_exists_of_submodule_lem B) (φ : PolynomialRingsNs232 p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (IsAbsZmodEqPred2 g φ) := by
  rw [map_inf _ g.1.injective, matrix_linear_eq_lem_8888 hg, map_equiv_eq_comap_symm, IsAbsZmodEqPred2, LinearMap.ker_comp]

end PlacedTensorLiouville.MatrixLinearNs370.Top
