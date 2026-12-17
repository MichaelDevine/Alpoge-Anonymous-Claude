import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.General.AuxLeLemmas155
import Proofs.NumberField.NumberFieldPlaceMvpoly144

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section h_step_20493
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def aux_sym_8158 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) a

private def polyAlgHomAevalDef_11 (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    AuxStruct4 K dep →ₐ[K] Polynomial (AuxStruct4 K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def aux_sym_174 (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    aux_sym_3628 p ν (AuxStruct4 K fun _ : ν ⊕ ν => m + 1) :=
  fun i => aux_sym_3790 p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + aux_sym_3790 p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def auxDef_7381 (m : ℕ) (K σ ν : Type) [Field K] :
    (AuxStruct4 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] AuxStruct4 (AuxStruct4 K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem aux_eq_lem_10467 [Fact p.Prime] {κ : Type} (a : aux_sym_87 fun _ : κ => m + 1) :
    aux_sym_377 p 1 a * (p : ℝ) ^ m = aux_sym_8158 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_apply, aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have aux_sym_6589 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem aux_le_lem_2124 {κ : Type} {t k : ℕ} {M : AuxStruct4 K fun _ : κ => m + 1}
    (hM : M ∈ submoduleDef_52 p (fun _ : κ => m + 1) K 1 t ⊓ submoduleDef_45 p (fun _ : κ => m + 1) K 1 k)
    {a : aux_sym_87 fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ aux_sym_8158 p _ a ∧ aux_sym_8158 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ aux_sym_377 p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : aux_sym_377 p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := aux_eq_lem_10467 (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem aux_mem_lem_447 {κ : Type} {k : ℕ} {a : aux_sym_87 fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ aux_sym_8158 p _ a) (h2 : aux_sym_8158 p _ a ≤ k * p ^ m) :
    monomial a c ∈ submoduleDef_52 p (fun _ : κ => m + 1) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := aux_eq_lem_10467 (p := p) a
  have h_step_48525 : (1 : ℝ) * (p : ℝ) ^ m ≤ aux_sym_377 p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : aux_sym_377 p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h_step_48525 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem poly_lem_85 {κ : Type} {dep : κ → ℕ} (b : aux_sym_87 dep) (c : K) :
    polyAlgHomAevalDef_11 p K dep (monomial b c) =
      Polynomial.monomial (aux_sym_8158 p dep b) (monomial b c) := by
  classical
  rw [polyAlgHomAevalDef_11, aeval_monomial, monomial_eq, aux_sym_8158, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_eq_lem_51 {κ : Type} {dep : κ → ℕ} (P : AuxStruct4 K dep) (e : ℕ)
    (a : aux_sym_87 dep) :
    ((polyAlgHomAevalDef_11 p K dep P).coeff e).coeff a = if aux_sym_8158 p dep a =
        e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [poly_lem_85, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : aux_sym_8158 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem witt_poly_lem_2 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (polyAlgHomAevalDef_11 p K dep).toRingHom (aux_sym_3790 p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (aux_sym_3790 p dep K l) := by
  ext n
  rw [aux_sym_6310.witt_coeff_eq_lem_31, WittVector.map_coeff, WittVector.map_coeff]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyAlgHomAevalDef_11]
    erw [aeval_X]
  · simp

private theorem coeff_lem_74 {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : aux_sym_384 dep => p ^ v.1.2)
      ((aux_sym_3790 p dep K l + aux_sym_3790 p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : polyAlgHomAevalDef_11 p K dep ((aux_sym_3790 p dep K l + aux_sym_3790 p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((aux_sym_3790 p dep K l + aux_sym_3790 p dep K l').coeff j) := by
    have h := WittVector.map_coeff (polyAlgHomAevalDef_11 p K dep).toRingHom (aux_sym_3790 p dep K l + aux_sym_3790 p dep K l') j
    rw [map_add, witt_poly_lem_2, witt_poly_lem_2, ← mul_add, ← map_add,
      aux_sym_6310.witt_coeff_eq_lem_31, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := coeff_eq_lem_51 (p := p) ((aux_sym_3790 p dep K l + aux_sym_3790 p dep K l').coeff j)
    (aux_sym_8158 p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra aux_sym_8036
  rw [if_neg fun h' => aux_sym_8036 (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem aux_lem_26379 {ν : Type} (a : aux_sym_87 fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : aux_sym_384 fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (aux_sym_174 p m K ν) (monomial a c)) (aux_sym_8158 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, aux_sym_8158, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (coeff_lem_74 _ _ _ _).pow _

private theorem aux_eq_lem_2575 {ν : Type} {M : AuxNs536 K (m + 1) ν}
    {b : aux_sym_87 fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (aux_sym_174 p m K ν) M).support) :
    ∃ a ∈ M.support, aux_sym_8158 p _ b = aux_sym_8158 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, aux_lem_26379 a _ aux_sym_8036⟩

private theorem sum_eq_lem_263 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : aux_sym_87 fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1) (a : aux_sym_87 fun _ : ν => m + 1),
      auxDef_7381 m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      aux_sym_8158 p _ b = aux_sym_8158 p _ a + ∑ i, aux_sym_8248 p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [aux_sym_8158, aux_sym_8248]⟩ ?_
  rintro ⟨⟨i | i, j⟩, aux_sym_6589⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), aux_sym_6589⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, auxDef_7381]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [aux_sym_8158, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), aux_sym_6589⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, auxDef_7381]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [aux_sym_8158, aux_sym_8248, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : aux_sym_384 (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), aux_sym_6589⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem sum_eq_lem_184 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : aux_sym_87 fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1) (a : aux_sym_87 fun _ : ν => m + 1),
      auxDef_7381 m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      aux_sym_8158 p _ b = aux_sym_8158 p _ a + ∑ i, aux_sym_8248 p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := sum_eq_lem_263 (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : AuxStruct4 K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem coeff_mem_of_sum_lem {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : AuxNs536 K (m + 1) ν}
    (hM : M ∈ submoduleDef_52 p (fun _ : ν => m + 1) K 1 t ⊓ submoduleDef_45 p (fun _ : ν => m + 1) K 1 k)
    (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, aux_sym_8248 p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (auxDef_7381 m K σ ν (ev K _ (aux_sym_174 p m K ν) M)).coeff I ∈
      submoduleDef_52 p (fun _ : ν => m + 1) K 1 1 ⊓ submoduleDef_45 p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (aux_sym_174 p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := sum_eq_lem_184 (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with h_step_41930
  · subst h_step_41930
    obtain ⟨a', ha', hwa⟩ := aux_eq_lem_2575 (p := p) hb
    obtain ⟨h1, h2⟩ := aux_le_lem_2124 hM ha'
    have e1 : aux_sym_8158 p _ a + ∑ i, aux_sym_8248 p I' (Sum.inr i) = aux_sym_8158 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, aux_sym_8248 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact aux_mem_lem_447 _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem coeff_eq_of_witt_lem_23 {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have h_step_40749 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, h_step_40749])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end h_step_20493

theorem aux_lem_1902 : wittPrimeCoeffDef_12 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (AuxStruct4 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] AuxStruct4 S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (auxDef_7381 m K σ ν) with hχ
  have h_step_55675 : ∀ v : aux_sym_384 fun _ : ν => m + 1,
      χ ((aux_sym_174 p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((aux_sym_174 p m K ν i).coeff j) =
      (WittVector.map C (r i) + aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((aux_sym_174 p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (aux_sym_174 p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, aux_sym_174, map_add]
    refine coeff_eq_of_witt_lem_23 j (fun j' h_step_6263 => ?_) (fun j' h_step_6263 => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [aux_sym_3790, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, auxDef_7381]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [aux_sym_3790, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, auxDef_7381]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (aux_sym_174 p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext h_step_55675]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (coeff_mem_of_sum_lem hM I hI)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs4852

private lemma le_of_submodule_lem_27 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma le_of_witt_prime_lem (hS : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    submoduleDef_114 p K n w a * submoduleDef_114 p K n w b ≤ submoduleDef_114 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma le_of_witt_submodule_lem (hS : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * submoduleDef_114 p K n w a * submoduleDef_114 p K n w b ≤ A * submoduleDef_114 p K n w c := by
  rw [mul_assoc]
  exact le_of_submodule_lem_27 le_rfl ((le_of_witt_prime_lem hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma le_of_witt_submodule_lem_4 (hS : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * submoduleDef_114 p K n w a ⊔ R ≤ (A ⊔ R) * submoduleDef_114 p K n w a := by
  refine sup_le (le_of_submodule_lem_27 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma of_witt_lem_48 (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : AuxNs1362 p K n w c a) (hc : c ≤ c') : AuxNs1362 p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma aux_le_lem_5462 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma aux_le_lem_10586 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := aux_le_lem_5462 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end AuxNs4852

open AuxNs4852 in
theorem aux_lem_31449 : AuxNs4852 := by
  intro hS hU hW hTop hCS h_step_10328 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk h_step_16022
    hj₁ h_step_25307
  set R := wittMvpolySubmoduleDef_19 p m k ρ z
  set J := submoduleDef_114 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_step_48230 : ∀ I' : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, aux_sym_8248 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_step_10328 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_step_25307 (j + 1) (by omega) (by omega)) I' hI' hn
      exact le_of_submodule_lem_27 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have h_step_36960 : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [h_step_36960, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_step_16022 hI' hn
      have hcs : P.aux_sym_900 z (j : ℕ) = P.aux_sym_900 z s := by rw [h_step_36960]
      rw [hcs]
      have h' := le_of_submodule_lem_27 (le_of_witt_submodule_lem_4 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine le_of_witt_submodule_lem hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ aux_sym_8248 p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ submoduleDef_45 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.aux_sym_1567.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, AuxNs1362 p K (m + 1) w (g : ℝ) (P.aux_sym_288 z j l a) := by
      intro l a
      unfold aux_sym_3711.aux_sym_288
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact of_witt_lem_48 hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact of_witt_lem_48 hS h (by positivity)
    have hcols : ∀ l a, AuxNs1362 p K (m + 1) w ((g + g : ℕ) : ℝ) (P.aux_sym_900 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_step_27836 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.aux_sym_7090
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.aux_sym_900 z j) w _ I i (by omega)
          (by have := hc.size; have := hc.fld_477; omega) h_step_27836 hQ hc.aux_sym_3509
      hcols h_step_16022 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := le_of_submodule_lem_27 (le_of_submodule_lem_27 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine le_of_witt_submodule_lem hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_step_24382 := hc.degree_lt
    exact_mod_cast aux_le_lem_10586 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := aux_le_lem_5462 ha4 hba
      refine Submodule.mem_sup_right (le_of_submodule_lem_27 le_rfl (hmono ?_) (h_step_48230 I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have h_step_44622 : AuxNs1402 p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        le_of_submodule_lem_27 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_step_16022 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk h_step_44622 h_step_48230 hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.aux_sym_201 z (some j) f)).1
      have hb := aux_le_lem_5462 ha4 hba
      refine sup_le_sup (le_of_submodule_lem_27 le_rfl (hE ?_)) (le_of_witt_submodule_lem hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

namespace AuxNs5530

theorem aux_le_lem_8808 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    auxDef_11820 d n L ≤ auxDef_11820 d n L' := by
  unfold auxDef_11820 auxDef_4299
  gcongr

end AuxNs5530

theorem aux_decl_993 : AuxNs5530 := by
  intro d n s
  induction s with
  | zero => intro L; simp [aux_sym_8960]
  | succ s ih =>
    intro L
    have hL : L + auxDef_10055 d + s * auxDef_10055 d = L + (s + 1) * auxDef_10055 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (AuxNs5530.aux_le_lem_8808 d n (by omega))
    · simpa [hL] using ih (L + auxDef_10055 d)

end aux_sym_5167.AuxNs1036
