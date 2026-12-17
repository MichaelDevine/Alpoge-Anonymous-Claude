import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.PowerSeriesLaurentNs2

open aux_sym_5167.aux_sym_7962 aux_sym_5167.aux_sym_7962.AuxNs3968 aux_sym_5167.aux_sym_7962.AuxNs3697

private theorem coeff_of_laurent_lem_2 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem aux_lem_4782 {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    aux_sym_42 p (y + z) = aux_sym_42 p y + aux_sym_42 p z := by
  unfold aux_sym_42
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (coeff_of_laurent_lem_2 p y) (coeff_of_laurent_lem_2 p z)

private theorem aux_eq_lem_9193 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    aux_sym_42 p (c • y) = c * aux_sym_42 p y := by
  unfold aux_sym_42
  rw [mul_finsum' _ _ (coeff_of_laurent_lem_2 p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem aux_lem_17322 {R : Type} [CommRing R] (p : ℕ → R) : aux_sym_42 p 0 = 0 := by
  simp [aux_sym_42]

private theorem coeff_eq_of_laurent_lem_9 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have aux_sym_1561 : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) aux_sym_1561
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def aux_sym_367 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem alg_hom_coeff_eq_of_laurent_lem {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (aux_sym_367 F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem laurent_alg_hom_eq_lem_6 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem laurent_alg_hom_eq_lem_20 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    aux_sym_367 F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [alg_hom_coeff_eq_of_laurent_lem, AuxNs3968.laurent_alg_hom_eq_lem_28, laurent_alg_hom_eq_lem_6]
  by_cases h : n = 0 <;> simp [h]

private theorem laurent_alg_hom_eq_lem_8 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [laurent_alg_hom_eq_lem_6, AuxNs3968.laurent_alg_hom_eq_lem_28]

theorem laurent_alg_hom_exists_of_subalgebra_lem_3 (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : AuxStruct209 F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.AuxNs91) (hΦ : auxDef_8378 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, aux_decl_954 C (p i)) (h_step_18708 : ∀ i (a : A), χ i a = aux_sym_42 (p i) (Φ a))
    (D : aux_sym_126 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.AuxNs91)
    (hiso : ((⟨C, p⟩ : aux_sym_126 F g n).map (algebraMap F E)).AuxNs199 D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v ι μ := by
  have hS := aux_sym_5141.cells.aux_sym_10313
  have hΨ : (C.map (algebraMap F E)).AuxNs199 D.toAuxStruct209 1 Ψ := hiso.1
  set h_step_24683 : Eˣ := Units.mk0 μ hμ with h_step_3850
  have h_step_35181 : ∀ n : ℤ, ((h_step_24683 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_step_3850, Units.val_mk0]
  obtain ⟨σ, hσ, h_step_34771⟩ := ((hS.aux_sym_7914 E).2 h_step_24683).1
  let ρ : A →+* E⸨X⸩ := (aux_sym_367 F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (aux_sym_367 F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, laurent_alg_hom_eq_lem_20, laurent_alg_hom_eq_lem_8,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  have h_step_50201 := ((hS.aux_sym_9134 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have h_step_43532 : ∀ i, aux_decl_954 (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((aux_sym_2087 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have h_step_5910 : ∀ i (a : A), algebraMap F E (χ i a) = aux_sym_42 (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [h_step_18708]
    exact (((aux_sym_2087 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have h_step_50466 : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = aux_sym_42 (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, h_step_5910]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, aux_lem_17322]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', h_step_40871⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), aux_lem_4782, hci, h_step_40871]
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), AuxNs3968.eq_of_laurent_alg_hom_lem_27, AuxNs3968.eq_of_laurent_alg_hom_lem_27, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), aux_eq_lem_9193, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, h_step_40022⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (aux_sym_367 F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [alg_hom_coeff_eq_of_laurent_lem, h1 m hm, map_zero]
    obtain ⟨h3, h_step_27707⟩ := hΨ.1 n _ h2
    obtain ⟨h4, h_step_16828⟩ := hσ n _ h3
    have aux_sym_1515 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (aux_sym_367 F E (Φ f.1)))).coeff n = _
      rw [h_step_16828, h_step_27707, alg_hom_coeff_eq_of_laurent_lem, h_step_40022, h_step_35181]
      simp
    have aux_sym_8036 : (ι f).coeff n ≠ 0 := by
      rw [aux_sym_1515]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := coeff_eq_of_laurent_lem_9 (fun m hm => by rw [hι]; exact h4 m hm) aux_sym_8036
    refine ⟨ho, ?_⟩
    rw [hl, aux_sym_1515, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have h_step_16576 : AuxNs2916 k (D.f k) := (hS.aux_sym_9134 E g D.toAuxStruct209 hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_step_16956 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at h_step_16956
      obtain ⟨a, ha, h_step_6138⟩ := Subalgebra.mem_map.1 h_step_16956
      refine ⟨⟨a, ha⟩, ?_⟩
      show aux_sym_367 F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_step_6138]
      rfl
    have h_step_9918 := ((hS.aux_sym_9134 E g _ h_step_50201).1 y).1 hy
    have h_step_42386 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_step_9918]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := h_step_50466 y h_step_42386
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_step_34771, h_step_35181, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have h_step_10138 : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), h_step_10138, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have aux_sym_8976 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_step_16576.2 m hm, mul_zero, mul_zero]
    have aux_sym_3753 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_step_16576.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := coeff_eq_of_laurent_lem_9 aux_sym_8976 (by rw [aux_sym_3753]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, aux_sym_3753], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [aux_sym_8976 m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, AuxStruct209.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have aux_sym_1515 : aux_sym_42 (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((aux_sym_2087 E g _ h_step_50201).2 _ (h_step_43532 i)).2.2.2.2.2 D.toAuxStruct209 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((aux_sym_2087 E g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← aux_sym_1515, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.PowerSeriesLaurentNs2
