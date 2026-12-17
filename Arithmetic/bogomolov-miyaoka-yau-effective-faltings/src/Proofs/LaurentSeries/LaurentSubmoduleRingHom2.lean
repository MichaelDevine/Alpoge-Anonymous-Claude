import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def aux_sym_367 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem eq_of_laurent_ring_hom_lem_2 (ρ : R →+* R') (y : R⸨X⸩) : aux_sym_367 ρ y = y.map ρ := rfl

theorem aux_eq_lem_256 (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem eq_of_ring_hom_lem_282 (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem of_ring_hom_lem_76 (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem aux_lem_266 {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem coeff_ne_zero_of_laurent_lem_7 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem aux_eq_lem_3068 (ρ : R →+* R') (C : AuxStruct209 R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).aux_sym_71 i (y.map ρ) = ρ (C.aux_sym_71 i y) := by
  simp only [AuxStruct209.aux_sym_71, map_sub, HahnSeries.map_coeff, AuxStruct209.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (coeff_ne_zero_of_laurent_lem_7 y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem of_ring_hom_lem_74 (ρ : R →+* R') (C : AuxStruct209 R g) : (C.map ρ).aux_sym_211 = ρ C.aux_sym_211 := by
  rw [AuxStruct209.aux_sym_211, AuxStruct209.aux_sym_211, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.aux_sym_71 C.top _)
  rw [← aux_eq_lem_3068]
  rw [← eq_of_laurent_ring_hom_lem_2, map_mul, map_mul, eq_of_laurent_ring_hom_lem_2, eq_of_laurent_ring_hom_lem_2, eq_of_laurent_ring_hom_lem_2,
    eq_of_ring_hom_lem_282, of_ring_hom_lem_76, ρ.map_one]
  rfl

theorem aux_mem_lem_1580 (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← eq_of_laurent_ring_hom_lem_2, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← eq_of_laurent_ring_hom_lem_2, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [aux_eq_lem_256]; exact Submodule.smul_mem _ _ hx

theorem of_ring_hom_lem_37 (ρ : R →+* R') {C : AuxStruct209 R g} (hC : C.AuxNs91) : (C.map ρ).AuxNs91 where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← eq_of_laurent_ring_hom_lem_2, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← eq_of_laurent_ring_hom_lem_2, map_zero]
  aux_sym_8234 j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.aux_sym_8234 j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := aux_mem_lem_1580 ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← eq_of_laurent_ring_hom_lem_2, ← eq_of_laurent_ring_hom_lem_2, ← map_mul]
    exact h

theorem of_ring_hom_lem_84 (ρ : R →+* R') {C : AuxStruct209 R g} (h : C.AuxNs285) : (C.map ρ).AuxNs285 := by
  refine ⟨?_, fun k hk h_step_5822 => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, eq_of_ring_hom_lem_282, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk h_step_5822)).trans (map_zero ρ)

theorem mem_of_laurent_ring_hom_lem_4 (ρ : R →+* R') {C : AuxStruct209 R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [laurent_alg_hom_eq_lem_28, eq_of_ring_hom_lem_282, ← laurent_alg_hom_eq_lem_28]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← eq_of_laurent_ring_hom_lem_2, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← eq_of_laurent_ring_hom_lem_2, map_mul]; exact mul_mem hx hz

theorem aux_lem_110 (ρ : R →+* R') {C C' : AuxStruct209 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.AuxNs199 C' μ Φ) (h_step_43071 : auxDef_8378 (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).AuxNs199 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨h_step_43071, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, AuxStruct209.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply mem_of_laurent_ring_hom_lem_4
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [AuxStruct209.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, h_step_52459⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, mem_of_laurent_ring_hom_lem_4 ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) h_step_52459

open Classical in
def aux_decl_258 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem eq_of_laurent_ring_hom_lem_17 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (aux_decl_258 ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem eq_of_ring_hom_coeff_lem_3 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : AuxStruct209 R g} (hC : C.AuxNs91) (h_step_31253 : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : AuxStruct209 R₀ g, C₀.AuxNs91 ∧ C₀.map ρ = C ∧ (C.AuxNs285 → C₀.AuxNs285) ∧ (C.AuxNs124 → C₀.AuxNs124) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [AuxStruct209.c] using hc j (n + j)
  let C₀ : AuxStruct209 R₀ g := ⟨C.aux_sym_7455, fun j => aux_decl_258 ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => eq_of_laurent_ring_hom_lem_17 ρ (hrange j)
  have hinj := aux_lem_266 hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have aux_sym_5060 : C₀.map ρ = C := by
    show AuxStruct209.mk C.aux_sym_7455 (fun j => (aux_decl_258 ρ (C.f j)).map ρ) = C
    simp only [eq_of_laurent_ring_hom_lem_17 ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, aux_sym_5060, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← eq_of_laurent_ring_hom_lem_2, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← eq_of_laurent_ring_hom_lem_2, map_zero]
  · apply hρ
    rw [hcoeff, hC.aux_sym_8234 j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← eq_of_laurent_ring_hom_lem_2, map_mul, eq_of_laurent_ring_hom_lem_2, eq_of_laurent_ring_hom_lem_2, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (coeff_ne_zero_of_laurent_lem_7 P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have h_step_55503 : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← eq_of_laurent_ring_hom_lem_2, ← eq_of_laurent_ring_hom_lem_2, map_finsum (aux_sym_367 ρ) hfin]
      simp only [eq_of_laurent_ring_hom_lem_2, aux_eq_lem_256, hf]
      rw [hP, (h_step_31253 _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [h_step_55503, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk h_step_5822 => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, eq_of_ring_hom_lem_282, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk h_step_5822
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end aux_sym_5167.aux_sym_7962.AuxNs3968.BaseChange
