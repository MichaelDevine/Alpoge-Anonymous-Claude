module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma abelian_heights_mem_of_prime_lem_10 {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have h_lt_hyp_808 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, h_lt_hyp_808, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma abelian_heights_iff_of_prime_lem_6 {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have absDef_164 : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, absDef_164⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at absDef_164
    exact h0 absDef_164.symm

open Classical in
private lemma abelian_heights_eq_of_prime_lem_44 {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : abelianHeightsDef_502 W p Q = abelianHeightsDef_502 W p P := by
  classical
  have h_norm_sum_le_hyp_2 : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (abelian_heights_mem_of_prime_lem_10 hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [abelian_heights_iff_of_prime_lem_6 hp hQ, abelian_heights_iff_of_prime_lem_6 hp hP, h_norm_sum_le_hyp_2]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl artin_galois_exists_lem_838
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) artin_galois_exists_lem_838
  unfold abelianHeightsDef_502
  congr 2
  rw [← Finset.prod_image (f := fun R => twoCubic W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => twoCubic W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma abelian_heights_eq_lem_368 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    (schemesCurvesDef_452 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [schemesCurvesDef_452, Affine.Point.map_some]

private lemma abelian_heights_eq_lem_206 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (twoCubic (W.baseChange (AlgebraicClosure F)) x) =
      twoCubic (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [twoCubic, WeierstrassCurve.baseChange, map_ofNat]

private lemma abelian_heights_eq_lem_860 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma abelian_heights_eq_lem_1650 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : SchemesCurvesStruct92 W) :
    σ (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p P) =
      abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (schemesCurvesDef_452 W σ P) := by
  unfold abelianHeightsDef_502
  rw [map_div₀, map_pow, map_pow, map_prod, abelian_heights_eq_lem_860]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [abelian_heights_eq_lem_206, ← abelian_heights_eq_lem_368, map_nsmul]

open Classical in
private lemma inj_prop_lem_46 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (schemesCurvesDef_452 W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem abelian_heights_eq_lem_1986 : PrimeStruct74 := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨h_step_hyp_30152, val_fld_5822, h_step_hyp_4030⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (abelianHeightsDef_502 _ p (T 0) + abelianHeightsDef_502 _ p (T 1)) =
          abelianHeightsDef_502 _ p (T 0) + abelianHeightsDef_502 _ p (T 1) ∧
        σ (abelianHeightsDef_502 _ p (T 0) * abelianHeightsDef_502 _ p (T 1)) =
          abelianHeightsDef_502 _ p (T 0) * abelianHeightsDef_502 _ p (T 1) := by
    intro σ
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := h_step_hyp_4030 σ 0
    obtain ⟨mvpolyPolyDef_950, hj1⟩ := h_step_hyp_4030 σ 1
    have h_le_hyp_14824 : ∀ i, addOrderOf (schemesCurvesDef_452 W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (schemesCurvesDef_452 W σ) (inj_prop_lem_46 W σ), h_step_hyp_30152]
    have h0 : σ (abelianHeightsDef_502 _ p (T 0)) = abelianHeightsDef_502 _ p (T ideal_zmod_eventually_lem) := by
      rw [abelian_heights_eq_lem_1650]
      exact abelian_heights_eq_of_prime_lem_44 _ hp (h_step_hyp_30152 ideal_zmod_eventually_lem) (h_le_hyp_14824 0) hj0
    have h1 : σ (abelianHeightsDef_502 _ p (T 1)) = abelianHeightsDef_502 _ p (T mvpolyPolyDef_950) := by
      rw [abelian_heights_eq_lem_1650]
      exact abelian_heights_eq_of_prime_lem_44 _ hp (h_step_hyp_30152 mvpolyPolyDef_950) (h_le_hyp_14824 1) hj1
    have coeff_ne_zero_of_val_lem : ideal_zmod_eventually_lem ≠ mvpolyPolyDef_950 := by
      rintro rfl
      apply val_fld_5822
      have hA := abelian_heights_mem_of_prime_lem_10 hp (h_le_hyp_14824 0) (h_step_hyp_30152 ideal_zmod_eventually_lem) hj0
      have hB : schemesCurvesDef_452 W σ (T 1) ∈ AddSubgroup.zmultiples (schemesCurvesDef_452 W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, inj_prop_lem_46 W σ hm⟩
    have hcases : (ideal_zmod_eventually_lem = 0 ∧ mvpolyPolyDef_950 = 1) ∨ (ideal_zmod_eventually_lem = 1 ∧ mvpolyPolyDef_950 = 0) := by
      fin_cases ideal_zmod_eventually_lem <;> fin_cases mvpolyPolyDef_950 <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end Corollaries
