module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

private lemma mem_of_prime_lem_62 {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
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
  have h_step_20161 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, h_step_20161, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma finset_iff_of_prime_lem {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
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
    have aux_sym_3024 : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, aux_sym_3024⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at aux_sym_3024
    exact h0 aux_sym_3024.symm

open Classical in
private lemma eq_of_weierstrass_prime_lem_13 {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : weierstrassFinsetProdDef W p Q = weierstrassFinsetProdDef W p P := by
  classical
  have h_step_9658 : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (mem_of_prime_lem_62 hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [finset_iff_of_prime_lem hp hQ, finset_iff_of_prime_lem hp hP, h_step_9658]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl aux_sym_8910
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) aux_sym_8910
  unfold weierstrassFinsetProdDef
  congr 2
  rw [← Finset.prod_image (f := fun R => aux_sym_6085 W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => aux_sym_6085 W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma eq_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    (aux_sym_5431 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [aux_sym_5431, Affine.Point.map_some]

private lemma of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (aux_sym_6085 (W.baseChange (AlgebraicClosure F)) x) =
      aux_sym_6085 (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [aux_sym_6085, WeierstrassCurve.baseChange, map_ofNat]

private lemma eq_of_weierstrass_alg_hom_lem_6 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma of_weierstrass_alg_hom_lem_3 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : auxDef_4766 W) :
    σ (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p P) =
      weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (aux_sym_5431 W σ P) := by
  unfold weierstrassFinsetProdDef
  rw [map_div₀, map_pow, map_pow, map_prod, eq_of_weierstrass_alg_hom_lem_6]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [of_weierstrass_alg_hom_lem, ← eq_of_weierstrass_alg_hom_lem, map_nsmul]

open Classical in
private lemma aux_sym_2254 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (aux_sym_5431 W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem aux_lem_20316 : weierstrassNumberFieldPrimeDef_11 := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨h_step_26621, aux_sym_9572, h_step_3546⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (weierstrassFinsetProdDef _ p (T 0) + weierstrassFinsetProdDef _ p (T 1)) =
          weierstrassFinsetProdDef _ p (T 0) + weierstrassFinsetProdDef _ p (T 1) ∧
        σ (weierstrassFinsetProdDef _ p (T 0) * weierstrassFinsetProdDef _ p (T 1)) =
          weierstrassFinsetProdDef _ p (T 0) * weierstrassFinsetProdDef _ p (T 1) := by
    intro σ
    obtain ⟨aux_sym_3336, hj0⟩ := h_step_3546 σ 0
    obtain ⟨aux_sym_7167, hj1⟩ := h_step_3546 σ 1
    have h_step_53778 : ∀ i, addOrderOf (aux_sym_5431 W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (aux_sym_5431 W σ) (aux_sym_2254 W σ), h_step_26621]
    have h0 : σ (weierstrassFinsetProdDef _ p (T 0)) = weierstrassFinsetProdDef _ p (T aux_sym_3336) := by
      rw [of_weierstrass_alg_hom_lem_3]
      exact eq_of_weierstrass_prime_lem_13 _ hp (h_step_26621 aux_sym_3336) (h_step_53778 0) hj0
    have h1 : σ (weierstrassFinsetProdDef _ p (T 1)) = weierstrassFinsetProdDef _ p (T aux_sym_7167) := by
      rw [of_weierstrass_alg_hom_lem_3]
      exact eq_of_weierstrass_prime_lem_13 _ hp (h_step_26621 aux_sym_7167) (h_step_53778 1) hj1
    have aux_sym_8036 : aux_sym_3336 ≠ aux_sym_7167 := by
      rintro rfl
      apply aux_sym_9572
      have hA := mem_of_prime_lem_62 hp (h_step_53778 0) (h_step_26621 aux_sym_3336) hj0
      have hB : aux_sym_5431 W σ (T 1) ∈ AddSubgroup.zmultiples (aux_sym_5431 W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, aux_sym_2254 W σ hm⟩
    have hcases : (aux_sym_3336 = 0 ∧ aux_sym_7167 = 1) ∨ (aux_sym_3336 = 1 ∧ aux_sym_7167 = 0) := by
      fin_cases aux_sym_3336 <;> fin_cases aux_sym_7167 <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end AuxNs3019
