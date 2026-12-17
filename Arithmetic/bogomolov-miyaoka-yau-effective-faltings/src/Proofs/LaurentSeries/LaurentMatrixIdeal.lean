import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open aux_sym_5167.aux_sym_7962.AuxNs3968

variable {R : Type} [CommRing R]

private def laurentIdealDef (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | AuxNs381 (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem iff_of_laurent_ideal_lem {J : Ideal R} {y : R⸨X⸩} : y ∈ laurentIdealDef J ↔ AuxNs381 (J : Set R) y :=
  Iff.rfl

private theorem mem_of_laurent_ideal_lem_2 {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ laurentIdealDef I)
    (hy : y ∈ laurentIdealDef J) : x * y ∈ laurentIdealDef (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem coeff_ne_zero_of_laurent_lem_8 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem sum_mem_of_ideal_lem_2 {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem coeff_of_laurent_lem_8 (C : AuxStruct209 R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (coeff_ne_zero_of_laurent_lem_8 y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem aux_eq_lem_7285 (C : AuxStruct209 R g) (i : ℕ) (x y : R⸨X⸩) :
    C.aux_sym_71 i (x + y) = C.aux_sym_71 i x + C.aux_sym_71 i y := by
  unfold AuxStruct209.aux_sym_71
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (coeff_of_laurent_lem_8 C i x) (coeff_of_laurent_lem_8 C i y)]
  ring

private theorem aux_eq_lem_5749 (C : AuxStruct209 R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.aux_sym_71 i (a • y) = a * C.aux_sym_71 i y := by
  unfold AuxStruct209.aux_sym_71
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (coeff_of_laurent_lem_8 C i y)]
  ring

private theorem mem_of_laurent_ideal_lem_4 (C : AuxStruct209 R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : AuxNs381 (J : Set R) y) :
    C.aux_sym_71 i y ∈ J := by
  unfold AuxStruct209.aux_sym_71
  exact J.sub_mem (hy _) (sum_mem_of_ideal_lem_2 fun _ => J.mul_mem_right _ (hy _))

private def laurentDef_8 (C : AuxStruct209 R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.aux_sym_71 i) (aux_eq_lem_7285 C i)

private theorem aux_lem_21159 (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem coeff_eq_zero_lem_45 (C : AuxStruct209 R g) (hC : C.AuxNs91) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases aux_sym_3898 : h ∈ C.aux_sym_7455
  · rw [hC.zero h aux_sym_3898]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.aux_sym_7455 := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.aux_sym_8234 h aux_sym_3898 i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem aux_lem_18870 (C : AuxStruct209 R g) (hC : C.AuxNs91)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : AuxNs2916 (2 * g) (C.aux_sym_262 b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, coeff_eq_zero_lem_45 C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem mem_of_ideal_lem_51 (C : AuxStruct209 R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.aux_sym_262 b - single (-(2 * g : ℕ) : ℤ) 1 ∈ laurentIdealDef I := by
  rw [iff_of_laurent_ideal_lem]
  intro n
  rw [AuxStruct209.aux_sym_262, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem mem_of_laurent_ideal_lem (hS : AuxNs347) (C : AuxStruct209 R g) (hg : 0 < g)
    (h_step_41736 : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ)
    (h_step_10210 : Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ laurentIdealDef I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', h_step_43071, h_step_9153⟩ := (((hS.aux_sym_7914 R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at h_step_43071
  have h_step_13455 : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.aux_sym_262 b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← h_step_13455]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using mem_of_ideal_lem_51 C h2g hb n)
  have hmonic : AuxNs2916 (2 * g) ((C.aux_sym_262 b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (aux_lem_21159 hg h_step_41736).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.aux_sym_262 b).map ρ) (by omega) hunit hmonic).unique
      ⟨h_step_43071, by rw [h_step_9153, h_step_10210, h_step_13455]⟩ ⟨(hS.aux_sym_7914 (R ⧸ I)).1, hy0⟩
  have aux_sym_5060 : (Φ y).map ρ = y.map ρ := by rw [← h_step_9153, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) aux_sym_5060
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem of_laurent_ideal_lem_2 (C : AuxStruct209 R g) (hC : C.AuxNs91) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ laurentIdealDef I) : IsUnit (C.laurentMatrixDetDef Φ C.aux_sym_7455) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.aux_sym_7455}.Infinite := C.aux_sym_7455.finite_toSet.infinite_compl
  have aux_sym_6395 : ρ (C.laurentMatrixDetDef Φ C.aux_sym_7455) = ρ 1 := by
    unfold AuxStruct209.laurentMatrixDetDef
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a)) (-(Nat.nth (· ∉ C.aux_sym_7455) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.aux_sym_8234 _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have aux_sym_8036 : Nat.nth (· ∉ C.aux_sym_7455) a' ≠ Nat.nth (· ∉ C.aux_sym_7455) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [aux_sym_8036, h]
  have hmem : C.laurentMatrixDetDef Φ C.aux_sym_7455 - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 aux_sym_6395)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem mem_of_laurent_ideal_lem_3 (hS : AuxNs347) (C C' : AuxStruct209 R g) (hC : C.AuxNs91) (hC' : C'.AuxNs91)
    (h_step_26686 : C'.aux_sym_7455 = C.aux_sym_7455) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.AuxNs199 C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ laurentIdealDef I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have aux_sym_5060 : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, h_step_23167⟩ := (hS.aux_sym_9134 R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.aux_sym_9134 R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have h_step_6588 : auxDef_8378 (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.aux_sym_7914 (R ⧸ I)).1
  have h_step_35653 := (h_step_23167 C' 1 Φ AlgEquiv.refl hC' hiso h_step_6588 fun y => (aux_sym_5060 y).symm).2
  have h_step_26377 : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← h_step_35653]
    ext z
    simp
  have heq := (hS.aux_sym_9134 (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [AuxStruct209.map, h_step_26686]) h_step_26377
  have := congrArg (fun D : AuxStruct209 (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [AuxStruct209.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem sum_mem_of_laurent_ideal_lem (hS : AuxNs347) (C : AuxStruct209 R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ)
    (h_step_14701 : ∀ y, Φ y - y ∈ laurentIdealDef I) (h_step_10210 : Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      laurentIdealDef (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set aux_sym_4684 := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.aux_sym_262 b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [AuxStruct209.aux_sym_262, h2g]
  have aux_sym_5944 := ((((hS.aux_sym_7914 R).2 1).2 Φ hΦ).2.2.2 I (h_step_14701 (single 1 1)) (C.aux_sym_262 b)).2
  rw [h_step_10210, hy0, map_add] at aux_sym_5944
  have hB : B ∈ laurentIdealDef I := (laurentIdealDef I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ laurentIdealDef I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have h_step_47461 : ε * LaurentSeries.derivative R B ∈ laurentIdealDef (I ^ 2) := by
    rw [sq]
    exact mem_of_laurent_ideal_lem_2 (h_step_14701 _) hB'
  have aux_sym_4289 : single (2 * g + 1 : ℤ) 1 * aux_sym_4684 = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [aux_sym_4684, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (aux_sym_4684 + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * aux_sym_4289
  rw [key]
  exact (laurentIdealDef (I ^ 2)).add_mem ((laurentIdealDef (I ^ 2)).mul_mem_left _ aux_sym_5944)
    ((laurentIdealDef (I ^ 2)).mul_mem_left _ h_step_47461)

private theorem coeff_mem_of_laurent_ideal_lem (hS : AuxNs347) (C C' : AuxStruct209 R g) (hC : C.AuxNs91) (hC' : C'.AuxNs91)
    (h_step_26686 : C'.aux_sym_7455 = C.aux_sym_7455) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.AuxNs199 C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ laurentIdealDef I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.aux_sym_71 C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (coeff_ne_zero_of_laurent_lem_8 x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have aux_sym_4200 := ((hS.aux_sym_9134 R g C' hC').1 y).1 hy
  have h_step_36023 : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (coeff_ne_zero_of_laurent_lem_8 y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← aux_sym_4200]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.aux_sym_7455
      · simp [hC.zero k hk, hC'.zero k (h_step_26686 ▸ hk)]
      · simp [hC.aux_sym_8234 k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.aux_sym_7455
      · simp [hC'.zero l (h_step_26686 ▸ hlg)]
      by_cases hk : k ∈ C.aux_sym_7455
      · simp [hC.zero k hk]
      · simp [hC.aux_sym_8234 k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := mem_of_laurent_ideal_lem_3 hS C C' hC hC' h_step_26686 hiso hΦ l ((l : ℤ) - t)
    simpa only [AuxStruct209.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    sum_mem_of_ideal_lem_2 fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.aux_sym_71 t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold AuxStruct209.aux_sym_71
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * h_step_36023 - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem aux_lem_8038 : auxDef_8763 := by
  intro hS R _ g C I b hg h_step_41736 hC h2g hI h_step_32617 h_step_43765
  obtain ⟨Φ, ⟨hΦ, h_step_10210⟩, -⟩ :=
    hS.root R (2 * g) (C.aux_sym_262 b) (by omega) (aux_lem_21159 hg h_step_41736) (aux_lem_18870 C hC h2g b)
  have h_step_14701 := mem_of_laurent_ideal_lem hS C hg h_step_41736 h2g h_step_32617 hΦ h_step_10210
  obtain ⟨C', hC', h_step_26686, hiso⟩ :=
    (hS.move R g C 1 Φ C.aux_sym_7455 hC hΦ ⟨hC.card, hC.range⟩).1 (of_laurent_ideal_lem_2 C hC hI h_step_14701)
  refine ⟨C', ⟨h_step_43765, hC', h_step_26686, Φ, hiso, h_step_10210⟩, mem_of_laurent_ideal_lem_3 hS C C' hC hC' h_step_26686 hiso h_step_14701, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [AuxStruct209.top, h_step_26686]
  set k := C.top + 2 * g - h
  set P := laurentDef_8 C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := coeff_mem_of_laurent_ideal_lem hS C C' hC hC' h_step_26686 hiso h_step_14701 k
  have h2 := sum_mem_of_laurent_ideal_lem hS C h2g h_step_32617 hΦ h_step_14701 h_step_10210
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    mem_of_laurent_ideal_lem_4 C C.top ((((hS.aux_sym_7914 R).2 1).2 Φ hΦ).2.2.2 I (h_step_14701 (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    mem_of_laurent_ideal_lem_4 C C.top ((laurentIdealDef (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.aux_sym_71 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5]; ring]
    exact aux_eq_lem_5749 C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.aux_sym_71 C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold AuxStruct209.aux_decl_124
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.aux_sym_71 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.aux_sym_71 C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.aux_sym_71 C.top (Φ (C.f k) - C.f k) - C.aux_sym_71 C.top (ε * d)) +
      ((2 * g : ℕ) • C.aux_sym_71 C.top (ε * d) -
        ∑ h', b h' * C.aux_sym_71 C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
