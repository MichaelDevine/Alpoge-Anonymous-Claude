import Proofs.General.AuxLemmas912

noncomputable section

open NumberField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968

private lemma submodule_mem_of_laurent_lem_3 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) (aux_sym_3753 : C.f 0 = 1)
    (hmul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span R (Set.range C.f) := by
  have hleft : ∀ i, ∀ z ∈ Submodule.span R (Set.range C.f), C.f i * z ∈ Submodule.span R (Set.range C.f) := by
    intro i z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hmul i j
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ _ hz
  have hclosed : ∀ x ∈ Submodule.span R (Set.range C.f), ∀ z ∈ Submodule.span R (Set.range C.f),
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x hx z hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hleft i z hz
    | zero => simp
    | add x x' _ _ hx hx' =>
      rw [add_mul]
      exact Submodule.add_mem _ hx hx'
    | smul r x _ hx =>
      rw [laurent_alg_hom_eq_lem_5, mul_assoc, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ _ hx
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [← mul_one (algebraMap R R⸨X⸩ r), ← laurent_alg_hom_eq_lem_5, ← aux_sym_3753]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
  | mul x z _ _ hx hz => exact hclosed x hx z hz

private lemma of_laurent_coeff_lem_4 {K : Type} [Field K] {y : K⸨X⸩} {n : ℤ} (hlt : ∀ m < n, y.coeff m = 0)
    (hn : y.coeff n ≠ 0) : y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.mp fun h => ?_)
  exact HahnSeries.coeff_order_eq_zero.not.mpr hy (hlt _ h)

variable {F : Type} [Field F] (O : Subring F)

private lemma laurent_alg_hom_eq_lem_27 (r : O) : algebraMap O F⸨X⸩ r = HahnSeries.single 0 (r : F) := by
  rw [HahnSeries.algebraMap_apply']
  ext n
  simp [PowerSeries.algebraMap_apply, HahnSeries.coeff_single]
  rfl

local instance : @IsScalarTower O F F⸨X⸩ _ (Algebra.toSMul : SMul F F⸨X⸩) (Algebra.toSMul : SMul O F⸨X⸩) :=
  IsScalarTower.of_algebraMap_eq (R := O) (S := F) (A := F⸨X⸩) fun r => by rw [laurent_alg_hom_eq_lem_27, laurent_alg_hom_eq_lem_28]; rfl

private def aux_sym_362 : O⸨X⸩ →ₐ[O] F⸨X⸩ where
  toFun x := x.map O.subtype
  map_one' := by
    ext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' _ _ := HahnSeries.map_mul (f := (O.subtype : O →+* F).toNonUnitalRingHom)
  map_zero' := by
    ext n
    simp
  map_add' _ _ := by
    ext n
    simp
  commutes' r := by
    rw [laurent_alg_hom_eq_lem_27, laurent_alg_hom_eq_lem_28]
    ext n
    by_cases hn : n = 0 <;> simp [hn]

private lemma aux_injective_lem_362 : Function.Injective (aux_sym_362 O) := fun x y h => by
  ext n
  exact congrArg (fun z : F⸨X⸩ => z.coeff n) h

private lemma eq_of_laurent_lem_10 (r : O) (x : O⸨X⸩) : aux_sym_362 O (r • x) = (r : F) • aux_sym_362 O x := by
  ext n
  change ((r • x).coeff n : F) = (r : F) • ((x.coeff n : O) : F)
  simp

private lemma submodule_mem_of_laurent_lem_2 {f : ℕ → O⸨X⸩} {x : O⸨X⸩} (hx : x ∈ Submodule.span O (Set.range f)) :
    aux_sym_362 O x ∈ Submodule.span F (Set.range fun j => aux_sym_362 O (f j)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [eq_of_laurent_lem_10]
    exact Submodule.smul_mem _ _ hy

variable {O} {g : ℕ} (D : AuxStruct209 O g)

private lemma submodule_mem_of_laurent_lem (hD : D.AuxNs91) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ Submodule.span F (Set.range (D.map O.subtype).f) := by
  refine submodule_mem_of_laurent_lem_3 _ ?_ (fun i j => ?_) hy
  · change aux_sym_362 O (D.f 0) = 1
    rw [hD.one, map_one]
  · have h := submodule_mem_of_laurent_lem_2 O (hD.mul i j)
    rw [map_mul] at h
    exact h

private lemma mem_of_laurent_lem_5 {y : F⸨X⸩} (hy : y ∈ D.ring.map (aux_sym_362 O)) : y ∈ (D.map O.subtype).ring := by
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hy
  clear hy
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O F F⸨X⸩]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z _ _ hx hz =>
    rw [map_mul]
    exact mul_mem hx hz

private lemma coeff_iff_of_laurent_lem_3 (hD : D.AuxNs91) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ D.ring.map (aux_sym_362 O) ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro h n
    obtain ⟨z, -, rfl⟩ := Subalgebra.mem_map.mp h
    exact (z.coeff n).2
  · intro hint
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (submodule_mem_of_laurent_lem D hD hy)
    have hc : ∀ j ∉ D.aux_sym_7455, (c.sum fun i a => a • (D.map O.subtype).f i).coeff (-(j : ℤ)) = c j := by
      intro j hj
      rw [Finsupp.sum, HahnSeries.coeff_sum, Finset.sum_eq_single j]
      · change c j • ((D.f j).coeff (-(j : ℤ)) : F) = c j
        simp [hD.aux_sym_8234 j hj j hj]
      · intro i _ hij
        change c i • ((D.f i).coeff (-(j : ℤ)) : F) = 0
        by_cases hi : i ∈ D.aux_sym_7455
        · rw [hD.zero i hi]
          simp
        · simp [hD.aux_sym_8234 i hi j hj, Ne.symm hij]
      · intro hj'
        simp [Finsupp.notMem_support_iff.mp hj']
    rw [Finsupp.sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ D.aux_sym_7455
    · change c i • aux_sym_362 O (D.f i) ∈ _
      rw [hD.zero i hi, map_zero, smul_zero]
      exact zero_mem _
    · have hci : c i ∈ O := hc i hi ▸ hint _
      refine Subalgebra.mem_map.mpr ⟨(⟨c i, hci⟩ : O) • D.f i,
        mem_of_laurent_subalgebra_lem_7 _ _ (Algebra.subset_adjoin ⟨i, rfl⟩), ?_⟩
      rw [eq_of_laurent_lem_10]
      rfl

private lemma of_laurent_alg_hom_lem_12 (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) (μ : Fˣ)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hD : D.AuxNs91) (hΦ : auxDef_8378 μ Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring) (aux_sym_4595 : Algebra.Smooth O D.ring) :
    AuxNs919 g A w := by
  let ι : A →ₐ[F] F⸨X⸩ := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val
  have hι : Function.Injective ι := Φ.injective.comp Subtype.val_injective
  let P : Subalgebra O F⸨X⸩ := D.ring.map (aux_sym_362 O)
  let B : Subalgebra O A := P.comap (ι.restrictScalars O)
  have hAD : ∀ y, y ∈ (D.map O.subtype).ring ↔ ∃ a : A, ι a = y := by
    intro y
    rw [← hA, Subalgebra.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩
  have hB : ∀ a : A, a ∈ B ↔ ι a ∈ P := fun a => Iff.rfl
  refine ⟨ι, μ, O, B, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, fun f => ?_, ?_, ?_⟩
  · by_cases hf : (f : F⸨X⸩) = 0
    · have h0 : ι f = 0 := by
        change Φ f = 0
        rw [hf, map_zero]
      simp [h0, hf]
    · have h := hΦ (f : F⸨X⸩).order f (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
      have hlead : (f : F⸨X⸩).coeff (f : F⸨X⸩).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf
      have h_step_26621 : (ι f).order = (f : F⸨X⸩).order :=
        of_laurent_coeff_lem_4 (y := Φ f) h.1 (by rw [h.2]; exact mul_ne_zero (Units.ne_zero _) hlead)
      refine ⟨h_step_26621, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_26621]
      change (Φ f).coeff _ = _
      rw [h.2, Units.val_zpow_eq_zpow_val, Algebra.algebraMap_self, RingHom.id_apply]
  · have h_step_5822 : k ∉ D.aux_sym_7455 := fun hk' => by
      have := (hD.range k hk').2
      have := hk.1
      omega
    have hlt : ∀ n : ℤ, n < -(k : ℤ) → ((D.map O.subtype).f k).coeff n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ D.aux_sym_7455 := fun h => by
        have := (hD.range m h).2
        have := hk.1
        omega
      change (((D.f k).coeff (-(m : ℤ)) : O) : F) = 0
      rw [hD.aux_sym_8234 k h_step_5822 m hm]
      split_ifs with aux_sym_1068
      · omega
      · rfl
    have aux_sym_6640 : ((D.map O.subtype).f k).coeff (-(k : ℤ)) = 1 := by
      change (((D.f k).coeff (-(k : ℤ)) : O) : F) = 1
      simp [hD.aux_sym_8234 k h_step_5822 k h_step_5822]
    have h_step_23349 : ((D.map O.subtype).f k).order = -(k : ℤ) :=
      of_laurent_coeff_lem_4 hlt (by rw [aux_sym_6640]; exact one_ne_zero)
    refine ⟨(D.map O.subtype).f k, Submodule.subset_span ?_, h_step_23349, ?_, fun n => (hO _).mp ((D.f k).coeff n).2⟩
    · exact (hAD _).mp (Algebra.subset_adjoin ⟨k, rfl⟩)
    · rw [HahnSeries.leadingCoeff_eq, h_step_23349, aux_sym_6640]
  · rw [hB, coeff_iff_of_laurent_lem_3 D hD ((hAD _).mpr ⟨f, rfl⟩)]
    exact forall_congr' fun n => hO _
  · have key : ∀ y ∈ Submodule.span F (Set.range (D.map O.subtype).f),
        ∃ a ∈ Submodule.span F (B : Set A), ι a = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        obtain ⟨b, hb⟩ := (hAD _).mp (Algebra.subset_adjoin ⟨j, rfl⟩ :
          (D.map O.subtype).f j ∈ (D.map O.subtype).ring)
        refine ⟨b, Submodule.subset_span ((hB b).mpr ?_), hb⟩
        rw [hb]
        exact Subalgebra.mem_map.mpr ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero ι⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, rfl⟩ := hz
        exact ⟨a + b, add_mem ha hb, map_add ι a b⟩
      | smul c y _ hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        refine ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← laurent_alg_hom_eq_lem_5]
    rw [eq_top_iff]
    rintro a -
    obtain ⟨a', ha', he⟩ := key (ι a) (submodule_mem_of_laurent_lem D hD ((hAD _).mpr ⟨a, rfl⟩))
    rwa [hι he] at ha'
  · have hP : B.map (ι.restrictScalars O) = P := by
      ext y
      constructor
      · intro hy
        obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hy
        exact hb
      · intro hy
        obtain ⟨a, rfl⟩ := (hAD y).mp (mem_of_laurent_lem_5 D hy)
        exact Subalgebra.mem_map.mpr ⟨a, hy, rfl⟩
    let e₁ : D.ring ≃ₐ[O] P := Subalgebra.equivMapOfInjective D.ring (aux_sym_362 O) (aux_injective_lem_362 O)
    let e₂ : B ≃ₐ[O] B.map (ι.restrictScalars O) := Subalgebra.equivMapOfInjective B _ hι
    exact Algebra.Smooth.of_equiv ((e₁.trans (Subalgebra.equivOfEq _ _ hP.symm)).trans e₂.symm)

theorem aux_lem_18463 : auxDef_6074 := by
  intro _ aux_sym_2370 F _ _ g A w O D μ Φ hg hO h_step_41736 hD h_step_5468 hΦ hA
  have aux_sym_1515 : ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rw [hO, hO, map_inv₀]
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring F, V.toSubring = O := ⟨{ O with mem_or_inv_mem' := aux_sym_1515 }, rfl⟩
  have : IsIntegrallyClosed O := by
    rw [← hV]
    infer_instance
  have hunit : IsUnit (small g : O) := by
    have aux_sym_8036 : ((small g : ℕ) : F) ≠ 0 := fun h => by
      rw [h, map_zero] at h_step_41736
      exact zero_ne_one h_step_41736
    refine isUnit_iff_exists_inv.mpr ⟨⟨((small g : ℕ) : F)⁻¹, (hO _).mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_step_41736, inv_one]
    · simp [aux_sym_8036]
  exact of_laurent_alg_hom_lem_12 D A w.1 μ Φ hO hD hΦ hA (aux_sym_2370 O g D hg hunit hD h_step_5468)

end aux_sym_5167.aux_sym_7962.AuxNs1513
