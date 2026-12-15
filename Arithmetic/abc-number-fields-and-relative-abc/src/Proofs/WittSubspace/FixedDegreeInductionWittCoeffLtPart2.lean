import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace WittSubspaceInductionNs

private theorem witt_coeff_lt_lem_4 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_coeff_le_lem_2 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_coeff_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with IsConvexMeasureExistsPred82
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, IsConvexMeasureExistsPred82, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_coeff_le_lem_2, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      add_zero,
      witt_coeff_le_lem_2, witt_coeff_le_lem_2]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, witt_coeff_lt_lem_4]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [witt_coeff_lt_lem_4]; simp only [hn, ↓reduceIte]

section h_step_hyp_10940
variable {V K : Type} [Field K]

private theorem coeff_eq_zero_of_mvpoly_poly_lem_70 {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (core_arithmetic_eq_lem_15176 : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact core_arithmetic_eq_lem_15176 (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))

private theorem coeff_eq_of_mvpoly_poly_lem_74 {s : Set V} {v : V} (core_arithmetic_eq_lem_15176 : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have h_abs_hyp_36 : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply coeff_eq_zero_of_mvpoly_poly_lem_70 hQ core_arithmetic_eq_lem_15176
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]

end h_step_hyp_10940

section h_step_hyp_37038
variable {V K : Type} [Field K]

private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)

private theorem coeff_eq_of_mvpoly_poly_lem_256 {s : Set V} {v : V} (core_arithmetic_eq_lem_15176 : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (h_step_hyp_22064 : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, coeff_eq_of_mvpoly_poly_lem_74 core_arithmetic_eq_lem_15176 h_step_hyp_22064 (hf b hb _) (hk b hb) hb']

private theorem supp_abs_lt_of_mvpoly_poly_lem (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    exact supported_mono (fun w (hw : key w < key u) => lt_trans hw hu) (hσ u)
  exact this ⟨P, hP, rfl⟩

end h_step_hyp_37038

section Induction
variable {V K : Type} [Field K]

private theorem witt_subspace_eq_lem_3288 (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_302 (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · exact core_arithmetic_eq_zero_lem_46
    obtain ⟨b, polynomial_rings_eq_lem_496⟩ := ne_zero_iff.mp core_arithmetic_eq_zero_lem_46
    have h_ne_zero_hyp_44 : b ∈ f.support := mem_support_iff.mpr polynomial_rings_eq_lem_496
    exact base f τ (by simpa using hf) (by have := (hb b h_ne_zero_hyp_44).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono (fun w (hw : key w < N + (n + 1)) => ?_) hf) hb hσ
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hex
    by_contra core_arithmetic_eq_zero_lem_46
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, core_arithmetic_eq_lem_15176]
    set k := f.support.sup (fun b => b v) with h_step_hyp_5224
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have h_step_hyp_25874 : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ h_le_hyp_2642 => by
      have := hG σ h_le_hyp_2642 v
      rwa [core_arithmetic_eq_lem_15176] at this
    have h_step_hyp_18768 : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans core_arithmetic_eq_lem_15176.symm))
      change key u < N + n
      omega
    have h_supp_mem_hyp_44 : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ h_le_hyp_2642 P hP =>
      supp_abs_lt_of_mvpoly_poly_lem key σ (hG σ h_le_hyp_2642) (N + n) hP
    have h_supp_mem_hyp_70 : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => h_step_hyp_18768 b (Finset.mem_filter.mp hb).1 _
    have coreArithmeticDef_2274 : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := coeff_eq_of_mvpoly_poly_lem_256 (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => h_step_hyp_18768 b hb c) hk hb'
      simpa using this
    have witt_subspace_eq_zero_lem_174 : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (coeff_eq_zero_of_mvpoly_poly_lem_70 hP hvs h)
    have coeff_ne_zero_of_val_lem : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact core_arithmetic_eq_zero_lem_46
      obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496, h_step_hyp_17440⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := coreArithmeticDef_2274 (matrix_linear_eq_lem_4104.erase v) (Finsupp.erase_same)
      rw [h0, h_step_hyp_5224, h_step_hyp_17440, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp polynomial_rings_eq_lem_496) (by simpa using h1)
    have h_step_hyp_25444 : ω' v = ω v := hω v (by omega)
    refine coeff_ne_zero_of_val_lem (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using h_supp_mem_hyp_70) ?_ ?_)
    · intro b' hb'
      have h_eq_hyp_3232 := witt_subspace_eq_zero_lem_174 _ h_supp_mem_hyp_70 b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, coreArithmeticDef_2274 b' h_eq_hyp_3232]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [witt_subspace_eq_lem_3288, witt_subspace_eq_lem_3288, h_step_hyp_25444] at h1
      constructor
      · omega
      · omega
    · intro σ h_le_hyp_2642 c hc
      have hσ' := h_supp_mem_hyp_44 σ h_le_hyp_2642 _ h_supp_mem_hyp_70
      have h_exp_le_hyp_16 := witt_subspace_eq_zero_lem_174 _ hσ' c hc
      have h1 := coeff_eq_of_mvpoly_poly_lem_256 hvs σ (h_step_hyp_25874 σ h_le_hyp_2642) (fun b hb c => h_supp_mem_hyp_44 σ h_le_hyp_2642 _ (h_step_hyp_18768 b hb c)) hk h_exp_le_hyp_16
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ h_le_hyp_2642 _ hC
      rw [witt_subspace_eq_lem_3288] at h2
      omega
end Induction

section Witt
variable {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_eq_lem_60 {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]

private theorem coeff_mem_of_witt_lem_20 {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (IsConvexMeasureExistsPred82 : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, IsConvexMeasureExistsPred82 i⟩
  have h_witt_hyp_30 : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have h_mem_hyp_2948 : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← h_witt_hyp_30, ← h_mem_hyp_2948, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2

variable {K ι : Type} [Field K] {m : ℕ}

private def wittSubspaceDef_60 (l : ι) : ConvexMeasureNs106 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

private def matrix_linear_prop_lem_16 (a : ι → ℕ) : (CoreArithmeticNs16 K fun _ : ι => m + 1) →ₐ[K] CoreArithmeticNs16 K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ K l)

omit [Fact p.Prime] in
private theorem witt_coeff_le_lem_6 (l : ι) (i : ℕ) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) else 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_subspace_prop_lem_926 (a : ι → ℕ) (u : ConvexMeasureNs106 fun _ : ι => m + 1) :
    matrix_linear_prop_lem_16 (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ K u.1.1).coeff u.1.2 := by
  simp only [matrix_linear_prop_lem_16, ev]
  exact aeval_X _ _

private theorem witt_subspace_prop_lem_904 (a : ι → ℕ) (u : ConvexMeasureNs106 fun _ : ι => m + 1) :
    matrix_linear_prop_lem_16 (p := p) (K := K) a (X u) - X u ∈
      supported K {w : ConvexMeasureNs106 fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := witt_subspace_prop_lem_926 (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : ConvexMeasureNs106 fun _ : ι => m + 1 | w.1.2 < j}
  rw [witt_coeff_eq_of_prime_lem]
  convert coeff_mem_of_witt_lem_20 (supported K {w : ConvexMeasureNs106 fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)))
    (Z := WittVector.init j (threeSiteGhzOrWittVar p _ K l)) ?_ ?_ j
    using 1
  · rw [witt_coeff_le_lem_6, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (CoreArithmeticNs16 K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [witt_coeff_lt_lem_4, witt_coeff_le_lem_6]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : ConvexMeasureNs106 fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _

private theorem witt_subspace_prop_lem_982 (a : ι → ℕ) (l : ι) :
    matrix_linear_prop_lem_16 (p := p) (K := K) (m := m) a (X (wittSubspaceDef_60 l)) = C (a l : K) + X (wittSubspaceDef_60 l) := by
  rw [witt_subspace_prop_lem_926]
  change ((a l : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, witt_coeff_eq_lem_60, witt_coeff_le_lem_6,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl

end Witt

section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}

private def injDef_112 (v : ConvexMeasureNs106 fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)

private theorem inj_eq_lem_300 : Function.Injective (injDef_112 (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [injDef_112] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have h_step_hyp_38906 : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst h_step_hyp_38906
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl

private theorem witt_subspace_eq_zero_lem_22 {v : ConvexMeasureNs106 fun _ : ι => m + 1}
    (h : injDef_112 v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [injDef_112] at h
  omega

private theorem witt_subspace_le_lem_144 (v : ConvexMeasureNs106 fun _ : ι => m + 1) : injDef_112 v < card ι + card ι * m := by
  have core_arithmetic_eq_lem_15176 : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_15176
  simp only [injDef_112]
  rw [mul_comm (card ι) m]
  omega

omit [Fintype ι] in
private theorem inj_eq_lem_60 : Function.Injective (wittSubspaceDef_60 (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.1) h
  simpa [wittSubspaceDef_60] using this

omit [Fact p.Prime] [Fintype ι] in
private theorem deg_eq_lem_98 (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain wittSubspaceDef_60 b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [wittSubspaceDef_60, Finsupp.degree_apply, Finsupp.sum]

end Base

section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}

private def measurableDef_6 (B : ℕ) : Set ((CoreArithmeticNs16 K fun _ : ι => m + 1) →ₐ[K] CoreArithmeticNs16 K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = matrix_linear_prop_lem_16 (p := p) a}

private theorem witt_subspace_prop_of_supp_abs_lem (h_eq_hyp_3728 : MvpolyPolyCardStruct46) {B d : ℕ} (h_eq_hyp_7758 : B < p) (hB : 2 * card ι * d < B)
    (f : CoreArithmeticNs16 K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | injDef_112 w < card ι})
    (hτ : p ^ m < 2 * τ)
    (IsPolyCoeffNatDegLePred6 : ∀ b ∈ f.support,
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (h_step_hyp_30152 : ∀ σ ∈ measurableDef_6 (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (ConvexMeasureNs106 fun _ : ι => m + 1)) ⊆ Set.range (wittSubspaceDef_60 (m := m)) := by
    intro w hw
    have hk : injDef_112 w < card ι := (mem_supported.mp hf) hw
    have h0 := witt_subspace_eq_zero_lem_22 hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (wittSubspaceDef_60 (m := m))
    (inj_eq_lem_60 (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have h_card_hyp_82 : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 h_eq_hyp_7758
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 h_eq_hyp_7758
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine h_eq_hyp_3728 K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (wittSubspaceDef_60 (m := m)) b ∈ (rename (wittSubspaceDef_60 (m := m)) g).support := by
      rw [support_rename_of_injective (inj_eq_lem_60 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := IsPolyCoeffNatDegLePred6 _ hb'
    rw [deg_eq_lem_98] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [h_card_hyp_82]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have h_mem_hyp_3572 : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using h_mem_hyp_3572
    have hcomp : (matrix_linear_prop_lem_16 (p := p) (K := K) (m := m) a').comp (rename (wittSubspaceDef_60 (m := m))) =
        (rename (wittSubspaceDef_60 (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, witt_subspace_prop_lem_982,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (wittSubspaceDef_60 (m := m)) b ∈
        (matrix_linear_prop_lem_16 (p := p) (K := K) (m := m) a' (rename (wittSubspaceDef_60 (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (inj_eq_lem_60 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := h_step_hyp_30152 _ ⟨a', ha', rfl⟩ _ hmem
    rwa [deg_eq_lem_98] at this

end Main

end WittSubspaceInductionNs

open WittSubspaceInductionNs in
theorem witt_subspace_eq_lem_2292 : WittSubspaceInductionNs := by
  intro h_eq_hyp_3728 p _ m B d K ι _ _ _ f h_eq_hyp_7758 hB hf h_step_hyp_30152
  classical
  refine witt_subspace_prop_of_mvpoly_poly_lem_302 (injDef_112 (ι := ι) (m := m)) inj_eq_lem_300 (card ι)
    (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (measurableDef_6 (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v core_arithmetic_eq_lem_15176
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [injDef_112, h0, zero_mul, zero_add] at core_arithmetic_eq_lem_15176
      exact absurd core_arithmetic_eq_lem_15176 (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (witt_subspace_prop_lem_904 a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change injDef_112 w < injDef_112 u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold injDef_112
    omega
  · intro g τ hg hτ IsPolyCoeffNatDegLePred6 hg'
    exact witt_subspace_prop_of_supp_abs_lem h_eq_hyp_3728 h_eq_hyp_7758 hB g τ hg hτ IsPolyCoeffNatDegLePred6 hg'
  · rw [mem_supported]
    intro w _
    exact witt_subspace_le_lem_144 w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact h_step_hyp_30152 a ha c hc

end Arithmetic2.FixedDegree
