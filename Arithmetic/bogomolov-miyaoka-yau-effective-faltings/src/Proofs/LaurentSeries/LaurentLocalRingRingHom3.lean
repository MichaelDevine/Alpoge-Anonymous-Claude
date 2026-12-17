import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentLocalRingNs3

open aux_sym_5167.aux_sym_7962.AuxNs3968

def laurentRingHomDef_3 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem eq_of_laurent_ring_hom_lem_22 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) :
    laurentRingHomDef_3 ρ y = y.map ρ := rfl

theorem laurent_eq_of_ring_hom_lem_2 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) :
    laurentRingHomDef_3 ρ (HahnSeries.single 0 c) = HahnSeries.single 0 (ρ c) := by
  ext n
  simp [eq_of_laurent_ring_hom_lem_22, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem le_of_laurent_coeff_lem_2 {R : Type} [CommRing R] {y : R⸨X⸩} {m : ℤ} (h : ∀ n < m, y.coeff n = 0) :
    (m : WithTop ℤ) ≤ y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy, WithTop.coe_le_coe]
  by_contra hlt
  exact (mt HahnSeries.coeff_order_eq_zero.mp hy) (h _ (lt_of_not_ge hlt))

theorem of_laurent_lem_22 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) :
    AuxNs2916 (a + b) (y * z) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; exact zero_ne_one hy.1
  have h_step_18726 : z ≠ 0 := fun h => by simp [h] at hz; exact zero_ne_one hz.1
  have hyo : y.order = -(a : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp hy0) (hy.2 _ (lt_of_not_ge h)))
  have h_step_49849 : z.order = -(b : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hz.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp h_step_18726) (hz.2 _ (lt_of_not_ge h)))
  constructor
  · have := HahnSeries.coeff_mul_order_add_order y z
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hyo, h_step_49849, hy.1, hz.1, one_mul] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    calc (n : WithTop ℤ) < ((-(a : ℤ) + -(b : ℤ) : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_lt_coe]; push_cast at hn; omega
      _ = ((-(a : ℤ) : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) := by push_cast; rfl
      _ ≤ y.orderTop + z.orderTop := add_le_add (le_of_laurent_coeff_lem_2 hy.2) (le_of_laurent_coeff_lem_2 hz.2)
      _ ≤ (y * z).orderTop := HahnSeries.orderTop_add_le_mul

theorem aux_eq_lem_5312 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (hρ : Function.Injective ρ)
    {y : S⸨X⸩} (hy : AuxNs381 ρ.range y) : ∃ y₀ : R⸨X⸩, y₀.map ρ = y := by
  choose c hc using hy
  have hsupp : Function.support c ⊆ y.support := by
    intro n hn h
    apply hn
    apply hρ
    rw [hc n, map_zero]
    exact h
  refine ⟨⟨c, y.isPWO_support.mono hsupp⟩, ?_⟩
  ext n
  exact hc n

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]

def aux_decl_260 (A : Subalgebra K K⸨X⸩) : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  carrier := {z | ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z}
  mul_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y * y', ?_, ?_⟩
    · rw [← eq_of_laurent_ring_hom_lem_22, map_mul]
      exact A.mul_mem hy hy'
    · rw [← eq_of_laurent_ring_hom_lem_22, map_mul]
      rfl
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y + y', ?_, ?_⟩
    · rw [← eq_of_laurent_ring_hom_lem_22, map_add]
      exact A.add_mem hy hy'
    · rw [← eq_of_laurent_ring_hom_lem_22, map_add]
      rfl
  algebraMap_mem' := by
    intro c
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨HahnSeries.single 0 c, ?_, ?_⟩
    · rw [← eq_of_laurent_ring_hom_lem_22, laurent_eq_of_ring_hom_lem_2, ← laurent_alg_hom_eq_lem_28]
      exact A.algebraMap_mem _
    · rw [← eq_of_laurent_ring_hom_lem_22, laurent_eq_of_ring_hom_lem_2, laurent_alg_hom_eq_lem_28]

theorem laurent_alg_hom_iff_of_subalgebra_lem {A : Subalgebra K K⸨X⸩} {z : (ResidueField O)⸨X⸩} :
    z ∈ aux_decl_260 (O := O) A ↔ ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z := Iff.rfl

variable [IsFractionRing O K]

theorem aux_lem_5575 {g : ℕ} (C : AuxStruct209 K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, AuxNs2916 j y ∧ AuxNs381 (algebraMap O K).range y)
    (m : ℕ) (hm : 2 * g ≤ m) : ∃ u : O⸨X⸩, u.map (algebraMap O K) ∈ C.ring ∧ AuxNs2916 m u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases h_step_12318 : m ≤ 4 * g
  · obtain ⟨y, hyA, h_step_50446, h_step_33697⟩ := hy m ⟨hm, h_step_12318⟩
    obtain ⟨u, rfl⟩ := aux_eq_lem_5312 (algebraMap O K) (IsFractionRing.injective O K) h_step_33697
    refine ⟨u, hyA, ?_, ?_⟩
    · apply IsFractionRing.injective O K
      simpa using h_step_50446.1
    · intro n hn
      apply IsFractionRing.injective O K
      simpa using h_step_50446.2 n hn
  · obtain ⟨u, hu, hum⟩ := ih (m - 2 * g) (by omega) (by omega)
    obtain ⟨v, aux_sym_6589, hvm⟩ := ih (2 * g) (by omega) le_rfl
    refine ⟨u * v, ?_, ?_⟩
    · rw [← eq_of_laurent_ring_hom_lem_22, map_mul]
      exact C.ring.mul_mem hu aux_sym_6589
    · have := of_laurent_lem_22 hum hvm
      rwa [Nat.sub_add_cancel (by omega)] at this

theorem laurent_alg_hom_eq_zero_lem_2 {g : ℕ} (C : AuxStruct209 K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, AuxNs2916 j y ∧ AuxNs381 (algebraMap O K).range y)
    {z : (ResidueField O)⸨X⸩} (hz : z ∈ aux_decl_260 (O := O) C.ring) (N : ℕ) (hN : 2 * g ≤ N + 1)
    (h_step_46842 : ∀ n < -(N : ℤ), z.coeff n = 0) :
    ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = z ∧ ∀ n < -(N : ℤ), y.coeff n = 0 := by
  obtain ⟨y₀, h_step_39050, rfl⟩ := hz
  suffices H : ∀ (d : ℕ) (y : O⸨X⸩), y.map (algebraMap O K) ∈ C.ring →
      y.map (residue O) = y₀.map (residue O) → (∀ n < -((N + d : ℕ) : ℤ), y.coeff n = 0) →
      ∃ y' : O⸨X⸩, y'.map (algebraMap O K) ∈ C.ring ∧ y'.map (residue O) = y₀.map (residue O) ∧
        ∀ n < -(N : ℤ), y'.coeff n = 0 by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ n < -((N + d : ℕ) : ℤ), y₀.coeff n = 0 := by
      refine ⟨(-y₀.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
      push_cast at hn
      omega
    exact H d y₀ h_step_39050 rfl hd
  intro d
  induction d with
  | zero =>
    intro y hyA hyr h_step_33282
    exact ⟨y, hyA, hyr, by simpa using h_step_33282⟩
  | succ d ih =>
    intro y hyA hyr h_step_33282
    obtain ⟨u, h_step_33724, hum⟩ := aux_lem_5575 C hg hy (N + (d + 1)) (by omega)
    have hc : residue O (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) = 0 := by
      have := congrArg (fun w => w.coeff (-((N + (d + 1) : ℕ) : ℤ))) hyr
      simp only [HahnSeries.map_coeff] at this
      rw [this]
      exact h_step_46842 _ (by push_cast; omega)
    refine ih (y - HahnSeries.single 0 (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) * u) ?_ ?_ ?_
    · rw [← eq_of_laurent_ring_hom_lem_22, map_sub, map_mul, laurent_eq_of_ring_hom_lem_2, ← laurent_alg_hom_eq_lem_28]
      exact C.ring.sub_mem hyA (C.ring.mul_mem (C.ring.algebraMap_mem _) h_step_33724)
    · rw [← eq_of_laurent_ring_hom_lem_22, map_sub, map_mul, laurent_eq_of_ring_hom_lem_2, hc, HahnSeries.single_eq_zero,
        zero_mul, sub_zero]
      exact hyr
    · intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_zero_mul]
      rcases lt_or_eq_of_le (show n ≤ -((N + (d + 1) : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
      · rw [h_step_33282 n h, hum.2 n h, mul_zero, sub_zero]
      · rw [h, hum.1, mul_one, sub_self]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentLocalRingNs3
