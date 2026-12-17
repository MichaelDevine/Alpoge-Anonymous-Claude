import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs6742

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aux_sym_189 : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

theorem aux_lem_136 (j : K →ₐ[k] k⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 ha) ((map_ne_zero j).2 hb)]

theorem aux_lem_108 (j : K →ₐ[k] k⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n * (j a).order := by
  rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]

theorem aux_eq_lem_15486 (j : K →ₐ[k] k⸨X⸩) {a : K} (ha : a ≠ 0) : (j a⁻¹).order = -(j a).order := by
  have h := aux_lem_136 j ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, HahnSeries.order_one] at h
  omega

theorem alg_hom_eq_zero_lem_20 (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

def auxDef_2025 (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (aux_sym_189 (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : f ≠ 0 := by
        rintro rfl
        rw [map_zero, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j f⁻¹).order
      rw [aux_eq_lem_15486 j hf]
      omega

theorem iff_of_laurent_alg_hom_lem_4 (j : K →ₐ[k] k⸨X⸩) (f : K) : f ∈ auxDef_2025 j ↔ 0 ≤ (j f).order := Iff.rfl

theorem aux_sym_10118 (A : Subalgebra k K) (b : K) :
    IsIntegral A b ↔ ∀ P : ValuationSubring K, (A : Set K) ⊆ P → b ∈ P := by
  have h := iInf_valuationSubring_superset (K := K) (s := (A : Set K))
  have hc : Subring.closure (A : Set K) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have key : IsIntegral A b ↔ b ∈ (integralClosure A.toSubring K).toSubring := Iff.rfl
  rw [key, ← h, Subring.mem_iInf]
  exact ⟨fun H P hP => H ⟨P, hP⟩, fun H V => H V.1 V.2⟩

theorem alg_hom_iff_lem_64 (φ b : K) : IsIntegral (Algebra.adjoin k {φ}) b ↔
    ∀ P : ValuationSubring K, (∀ c, algebraMap k K c ∈ P) → φ ∈ P → b ∈ P := by
  rw [aux_sym_10118]
  constructor
  · intro H P hk hφ
    apply H P
    let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := hk }
    have hS : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
    exact fun x hx => hS hx
  · intro H P hP
    exact H P (fun c => hP (Subalgebra.algebraMap_mem _ c)) (hP (Algebra.subset_adjoin rfl))

theorem iff_of_laurent_alg_hom_lem_8 {i j : K →ₐ[k] k⸨X⸩} {h : K} : laurentAlgHomDef_12 i j h ↔ laurentAlgHomDef_12 j i h :=
  ⟨fun H P hk hj hi => H P hk hi hj, fun H P hk hj hi => H P hk hi hj⟩

theorem ne_zero_of_laurent_alg_hom_lem {i j : K →ₐ[k] k⸨X⸩} {e : ℕ} {f : K} (hd : laurentAlgHomDef_6 i j e f) :
    f ≠ 0 := by
  obtain ⟨-, -, he, hi, -, -, -⟩ := hd
  rintro rfl
  rw [map_zero, HahnSeries.order_zero] at hi
  omega

theorem of_laurent_alg_hom_lem_24 {i j : K →ₐ[k] k⸨X⸩} {e : ℕ} {f : K} (hd : laurentAlgHomDef_6 i j e f) :
    laurentAlgHomDef_6 j i e f⁻¹ := by
  have hf := ne_zero_of_laurent_alg_hom_lem hd
  obtain ⟨ht, hs, he, hi, hj, ho, ho'⟩ := hd
  refine ⟨hs, ht, he, ?_, ?_, iff_of_laurent_alg_hom_lem_8.1 ho', ?_⟩
  · rw [aux_eq_lem_15486 j hf, hj, neg_neg]
  · rw [aux_eq_lem_15486 i hf, hi]
  · rw [inv_inv]
    exact iff_of_laurent_alg_hom_lem_8.1 ho

theorem aux_iff_lem_122 (P : ValuationSubring K) {a : K} {n : ℕ} (hn : 0 < n) : a ^ n ∈ P ↔ a ∈ P := by
  refine ⟨fun h => ?_, fun h => P.pow_mem h n⟩
  by_contra ha
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ P.zero_mem)
  have hinv : a⁻¹ ∈ P := (P.mem_or_inv_mem a).resolve_left ha
  apply ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : a = a ^ (m + 1) * a⁻¹ ^ m := by
    rw [pow_succ, inv_pow, mul_comm (a ^ m), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0),
      mul_one]
  rw [e]
  exact mul_mem h (P.pow_mem hinv _)

theorem iff_of_laurent_alg_hom_lem_5 {i j : K →ₐ[k] k⸨X⸩} {u a : K} {n : ℕ} (hn : 0 < n) (hu : laurentAlgHomDef_12 i j u)
    (hu' : laurentAlgHomDef_12 i j u⁻¹) (hu0 : u ≠ 0) : laurentAlgHomDef_12 i j (a ^ n * u) ↔ laurentAlgHomDef_12 i j a := by
  constructor
  · intro H P hk h1 h2
    have e : a ^ n = a ^ n * u * u⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    rw [← aux_iff_lem_122 P hn, e]
    exact mul_mem (H P hk h1 h2) (hu' P hk h1 h2)
  · intro H P hk h1 h2
    exact mul_mem (P.pow_mem (H P hk h1 h2) n) (hu P hk h1 h2)

theorem aux_sym_3266 (n : ℕ) (hn : 0 < n) (s t : ℤ) : 0 ≤ (n : ℤ) * s + t ↔ -(t / n) ≤ s := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [neg_le, Int.le_ediv_iff_mul_le hn']
  constructor <;> intro h <;> linarith

theorem aux_iff_lem_1050 {i j : K →ₐ[k] k⸨X⸩} {u a : K} {n : ℕ} (hn : 0 < n) (hu : laurentAlgHomDef_12 i j u)
    (hu' : laurentAlgHomDef_12 i j u⁻¹) (hu0 : u ≠ 0) :
    (laurentAlgHomDef_12 i j (a ^ n * u) ∧ 0 ≤ (i (a ^ n * u)).order) ↔
      a = 0 ∨ laurentAlgHomDef_12 i j a ∧ -((i u).order / n) ≤ (i a).order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [true_or, iff_true]
    rw [zero_pow hn.ne', zero_mul]
    exact ⟨fun P _ _ _ => P.zero_mem, by simp⟩
  · rw [iff_of_laurent_alg_hom_lem_5 hn hu hu' hu0, aux_lem_136 i (pow_ne_zero _ ha) hu0, aux_lem_108, aux_sym_3266 n hn]
    simp [ha]

end

theorem aux_iff_lem_275 {k L : Type} [Field k] [Field L] [Algebra k L] (φ x : L) (m : ℕ) :
    x ∈ aux_sym_1962 k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) x ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (x / φ ^ m) := by
  let N : Submodule k L :=
    { carrier := {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
        IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)}
      zero_mem' := ⟨isIntegral_zero, by rw [zero_div]; exact isIntegral_zero⟩
      add_mem' := by
        rintro a b ⟨aux_sym_4153, aux_sym_2090⟩ ⟨hb1, hb2⟩
        refine ⟨aux_sym_4153.add hb1, ?_⟩
        rw [add_div]
        exact aux_sym_2090.add hb2
      smul_mem' := by
        rintro c a ⟨aux_sym_4153, aux_sym_2090⟩
        refine ⟨aux_sym_4153.smul c, ?_⟩
        rw [smul_div_assoc]
        exact aux_sym_2090.smul c }
  have h : aux_sym_1962 k φ m = N := Submodule.span_eq N
  rw [h]
  rfl

theorem finset_card_eq_lem_12 (n e : ℕ) (hn : 0 < n) :
    ((Finset.range n).filter (fun l => n ∣ l * e)).card = n.gcd e := by
  obtain ⟨n', e', aux_sym_8282, hn', aux_sym_7719⟩ := Nat.exists_coprime n e
  set d := n.gcd e with hd
  have aux_sym_6653 : 0 < d := Nat.gcd_pos_of_pos_left e hn
  have h_step_47989 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, zero_mul] at hn'
      omega
    · exact h
  have key : (Finset.range n).filter (fun l => n ∣ l * e) =
      (Finset.range d).map ⟨fun q => n' * q, fun a b h => Nat.eq_of_mul_eq_mul_left h_step_47989 h⟩ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hl, hdvd⟩
      have h1 : n' ∣ l * e' := by
        rw [hn', aux_sym_7719, ← mul_assoc] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_right aux_sym_6653 hdvd
      obtain ⟨q, rfl⟩ := aux_sym_8282.dvd_of_dvd_mul_right h1
      refine ⟨q, ?_, rfl⟩
      rw [hn', mul_comm n' d] at hl
      exact Nat.lt_of_mul_lt_mul_left (a := n') (by rw [mul_comm n' d] at *; linarith)
    · rintro ⟨q, hq, rfl⟩
      show n' * q < n ∧ n ∣ n' * q * e
      refine ⟨?_, ?_⟩
      · rw [hn']
        nlinarith
      · rw [hn', aux_sym_7719]
        exact ⟨q * e', by ring⟩
  rw [key, Finset.card_map, Finset.card_range]

theorem sum_eq_lem_430 (n e : ℕ) (hn : 0 < n) :
    ∑ l : Fin n, (((l : ℕ) : ℤ) * e / n + (-(((l : ℕ) : ℤ) * e)) / n) = (n.gcd e : ℤ) - n := by
  have h_step_12338 : ∀ l : ℕ, ((l : ℤ) * e / n + (-((l : ℤ) * e)) / n) =
      -1 + (if n ∣ l * e then 1 else 0) := by
    intro l
    rw [Int.neg_ediv]
    have h : ((n : ℤ) ∣ (l : ℤ) * e) ↔ n ∣ l * e := by exact_mod_cast Int.natCast_dvd_natCast
    simp only [h, Int.sign_natCast_of_ne_zero hn.ne']
    split_ifs <;> ring
  rw [Fin.sum_univ_eq_sum_range (fun l => ((l : ℤ) * e / n + (-((l : ℤ) * e)) / n)) n]
  simp only [h_step_12338, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_boole]
  rw [finset_card_eq_lem_12 n e hn]
  simp
  ring

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_hom_iff_of_laurent_lem (hB : AuxStruct230) [PerfectField k] {g e : ℕ} (hg : auxDef_11259 k K g)
    {i j : K →ₐ[k] k⸨X⸩} {f : K} (hd : laurentAlgHomDef_6 i j e f) (b : K) :
    (∀ P : ValuationSubring K, (∀ c, algebraMap k K c ∈ P) → f ∈ P → b ∈ P) ↔
      laurentAlgHomDef_12 i j b ∧ 0 ≤ (i b).order := by
  obtain ⟨aux_sym_6565, -, he, hi, hj, ho, -⟩ := hd
  constructor
  · intro H
    refine ⟨fun P hk h1 h2 => H P hk (ho P hk h1 h2), ?_⟩
    refine H (auxDef_2025 i) (fun c => ?_) ?_
    · rw [iff_of_laurent_alg_hom_lem_4, alg_hom_eq_zero_lem_20]
    · rw [iff_of_laurent_alg_hom_lem_4, hi]
      positivity
  · rintro ⟨h_step_55938, hib⟩ P hk hf
    by_cases h1 : ∃ y ∈ P, (i y).order < 0
    · by_cases h2 : ∃ y ∈ P, (j y).order < 0
      · exact h_step_55938 P hk h1 h2
      · exfalso
        apply h2
        exact ⟨f, hf, by rw [hj]; omega⟩
    · simp only [not_exists, not_and, not_lt] at h1
      exact (hB.aux_sym_2113 k K g i hg aux_sym_6565).2 P hk h1 b hib

end

end AuxNs6742

theorem aux_lem_6515 : auxDef_2231 := by
  intro hB par two k K K' _ _ _ _ _ _ _ g g' n e f w i j hk hn hg hd hr hg'
  classical
  have := hk
  have aux_sym_1930 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (by rw [h, Nat.cast_zero]) hn
    · exact h
  have aux_sym_706 : f ≠ 0 := AuxNs6742.ne_zero_of_laurent_alg_hom_lem hd
  obtain ⟨aux_sym_6565, h_step_15035, he, hi, hj, ho, ho'⟩ := id hd
  obtain ⟨hw1, aux_sym_5848, h_step_26305⟩ := id hr
  have : Module.Finite K K' := Module.finite_of_finrank_pos (by rw [h_step_26305]; exact aux_sym_1930)
  have hint : IsIntegral K w := IsIntegral.of_finite K w
  have aux_sym_8921 : (minpoly K w).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hint, aux_sym_5848, IntermediateField.finrank_top', h_step_26305]
  have li : LinearIndependent K (fun l : Fin n => w ^ (l : ℕ)) := by
    have h := linearIndependent_pow (K := K) w
    rw [aux_sym_8921] at h
    exact h
  have : Nonempty (Fin n) := ⟨⟨0, aux_sym_1930⟩⟩
  let bas : Module.Basis (Fin n) K K' :=
    basisOfLinearIndependentOfCardEqFinrank li (by rw [Fintype.card_fin, h_step_26305])
  have aux_sym_2060 : ∀ l, bas l = w ^ (l : ℕ) := fun l =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li _) l
  let Φ : (Fin n → K) →ₗ[k] K' := (bas.equivFun.symm.toLinearMap).restrictScalars k
  have hΦ : ∀ a, Φ a = ∑ l, a l • w ^ (l : ℕ) := by
    intro a
    show bas.equivFun.symm a = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [aux_sym_2060]
  have h_step_41398 : Function.Injective Φ := bas.equivFun.symm.injective
  have h_step_44266 : ∀ x, Φ (bas.equivFun x) = x := bas.equivFun.symm_apply_apply
  have h_step_13420 : ∀ (m : ℕ) (a : Fin n → K), Φ a ∈ aux_sym_1962 k (algebraMap K K' f) m ↔
      ∀ l : Fin n, IsIntegral (Algebra.adjoin k {f}) (a l ^ n * f ^ (l : ℕ)) ∧
        IsIntegral (Algebra.adjoin k {f⁻¹}) ((a l / f ^ m) ^ n * f ^ (l : ℕ)) := by
    intro m a
    have e2 : (∑ l, a l • w ^ (l : ℕ)) / (algebraMap K K' f) ^ m =
        ∑ l, (a l / f ^ m) • w ^ (l : ℕ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_div₀, map_pow]
      ring
    rw [AuxNs6742.aux_iff_lem_275, hΦ, e2, par k K K' n f f w a hn hr,
      show (algebraMap K K' f)⁻¹ = algebraMap K K' f⁻¹ from (map_inv₀ _ _).symm,
      par k K K' n f f⁻¹ w _ hn hr]
    exact forall_and.symm
  let W : ℕ → Fin n → Submodule k K := fun m l =>
    Submodule.comap (Φ.comp (LinearMap.single k (fun _ : Fin n => K) l))
      (aux_sym_1962 k (algebraMap K K' f) m)
  have hW : ∀ m l c, c ∈ W m l ↔ IsIntegral (Algebra.adjoin k {f}) (c ^ n * f ^ (l : ℕ)) ∧
      IsIntegral (Algebra.adjoin k {f⁻¹}) ((c / f ^ m) ^ n * f ^ (l : ℕ)) := by
    intro m l c
    show Φ (Pi.single l c) ∈ aux_sym_1962 k (algebraMap K K' f) m ↔ _
    rw [h_step_13420]
    constructor
    · intro h
      simpa using h l
    · intro h l'
      by_cases hl : l' = l
      · subst hl
        simpa using h
      · rw [Pi.single_eq_of_ne hl, zero_pow aux_sym_1930.ne', zero_mul, zero_div, zero_pow aux_sym_1930.ne',
          zero_mul]
        exact ⟨isIntegral_zero, isIntegral_zero⟩
  have h_step_17946 : ∀ l : ℕ, laurentAlgHomDef_12 i j (f ^ l) ∧ laurentAlgHomDef_12 i j (f ^ l)⁻¹ := fun l =>
    ⟨fun P hk h1 h2 => pow_mem (ho P hk h1 h2) l,
      fun P hk h1 h2 => by rw [← inv_pow]; exact pow_mem (ho' P hk h1 h2) l⟩
  let aux_sym_2424 : ℕ → ℕ → K := fun m l => f ^ l * ((f ^ m)⁻¹) ^ n
  have hu₂ : ∀ m l, laurentAlgHomDef_12 j i (aux_sym_2424 m l) ∧ laurentAlgHomDef_12 j i (aux_sym_2424 m l)⁻¹ ∧ aux_sym_2424 m l ≠ 0 := by
    intro m l
    refine ⟨fun P hk h1 h2 => ?_, fun P hk h1 h2 => ?_, ?_⟩
    · have a := ho P hk h2 h1
      have b := ho' P hk h2 h1
      exact mul_mem (pow_mem a l) (pow_mem (by rw [← inv_pow]; exact pow_mem b m) n)
    · have a := ho P hk h2 h1
      have b := ho' P hk h2 h1
      have aux_sym_755 : (aux_sym_2424 m l)⁻¹ = f⁻¹ ^ l * (f ^ m) ^ n := by
        simp only [aux_sym_2424, mul_inv, inv_pow, inv_inv]
      rw [aux_sym_755]
      exact mul_mem (pow_mem b l) (pow_mem (pow_mem a m) n)
    · exact mul_ne_zero (pow_ne_zero _ aux_sym_706) (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ aux_sym_706)))
  have hI1 : ∀ (l : ℕ) c, IsIntegral (Algebra.adjoin k {f}) (c ^ n * f ^ l) ↔
      c = 0 ∨ laurentAlgHomDef_12 i j c ∧ -((i (f ^ l)).order / n) ≤ (i c).order := by
    intro l c
    rw [AuxNs6742.alg_hom_iff_lem_64, AuxNs6742.alg_hom_iff_of_laurent_lem hB hg hd]
    exact AuxNs6742.aux_iff_lem_1050 aux_sym_1930 (h_step_17946 l).1 (h_step_17946 l).2 (pow_ne_zero _ aux_sym_706)
  have hI2 : ∀ (m l : ℕ) c, IsIntegral (Algebra.adjoin k {f⁻¹}) ((c / f ^ m) ^ n * f ^ l) ↔
      c = 0 ∨ laurentAlgHomDef_12 i j c ∧ -((j (aux_sym_2424 m l)).order / n) ≤ (j c).order := by
    intro m l c
    have aux_sym_7858 : (c / f ^ m) ^ n * f ^ l = c ^ n * aux_sym_2424 m l := by
      simp only [aux_sym_2424]
      rw [div_pow, div_eq_mul_inv, inv_pow]
      ring
    rw [aux_sym_7858, AuxNs6742.alg_hom_iff_lem_64, AuxNs6742.alg_hom_iff_of_laurent_lem hB hg (AuxNs6742.of_laurent_alg_hom_lem_24 hd),
      AuxNs6742.aux_iff_lem_1050 aux_sym_1930 (hu₂ m l).1 (hu₂ m l).2.1 (hu₂ m l).2.2,
      AuxNs6742.iff_of_laurent_alg_hom_lem_8 (i := j)]
  have h_step_29859 : ∀ m (l : Fin n) c, c ∈ W m l ↔ c = 0 ∨ laurentAlgHomDef_12 i j c ∧
      -((i (f ^ (l : ℕ))).order / n) ≤ (i c).order ∧
        -((j (aux_sym_2424 m l)).order / n) ≤ (j c).order := by
    intro m l c
    rw [hW, hI1, hI2]
    tauto
  have hα : ∀ l : ℕ, (i (f ^ l)).order = (l : ℤ) * e := by
    intro l
    rw [AuxNs6742.aux_lem_108, hi]
  have hβ : ∀ m l : ℕ, (j (aux_sym_2424 m l)).order / n = (-((l : ℤ) * e)) / n + m * e := by
    intro m l
    have h : (j (aux_sym_2424 m l)).order = -((l : ℤ) * e) + n * (m * e) := by
      simp only [aux_sym_2424]
      rw [AuxNs6742.aux_lem_136 j (pow_ne_zero _ aux_sym_706)
          (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ aux_sym_706))),
        AuxNs6742.aux_lem_108, AuxNs6742.aux_lem_108, AuxNs6742.aux_eq_lem_15486 j (pow_ne_zero _ aux_sym_706),
        AuxNs6742.aux_lem_108, hj]
      ring
    rw [h, Int.add_mul_ediv_left _ _ (by exact_mod_cast aux_sym_1930.ne')]
  have aux_sym_398 : ∀ l : Fin n, ∀ᶠ m : ℕ in atTop, FiniteDimensional k (W m l) ∧
      (finrank k (W m l) : ℤ) + g =
        ((l : ℕ) : ℤ) * e / n + ((-(((l : ℕ) : ℤ) * e)) / n + m * e) + 1 := by
    intro l
    obtain ⟨B, hB'⟩ := Filter.eventually_atTop.1 (two k K g j hg h_step_15035 i e f hd
      (((l : ℕ) : ℤ) * e / n))
    refine Filter.eventually_atTop.2 ⟨(B - (-(((l : ℕ) : ℤ) * e)) / n).toNat, fun m hm => ?_⟩
    have hm' : B ≤ (-(((l : ℕ) : ℤ) * e)) / n + m * e := by
      have h1 := Int.self_le_toNat (B - (-(((l : ℕ) : ℤ) * e)) / n)
      have h2 : ((B - (-(((l : ℕ) : ℤ) * e)) / n).toNat : ℤ) ≤ m := by exact_mod_cast hm
      have h3 : (m : ℤ) ≤ m * e := by
        have : (1 : ℤ) ≤ e := by exact_mod_cast he
        nlinarith
      linarith
    refine hB' _ hm' (W m l) fun c => ?_
    rw [h_step_29859, hα, hβ]
  have hnc : algebraMap K K' f ∉ (algebraMap k K').range := by
    rintro ⟨c, hc⟩
    rw [IsScalarTower.algebraMap_apply k K K'] at hc
    have h := (algebraMap K K').injective hc
    have h2 := AuxNs6742.alg_hom_eq_zero_lem_20 i c
    rw [h, hi] at h2
    omega
  obtain ⟨-, -, h_step_33668⟩ := hg'.2 _ hnc
  have hdim : ∀ m, (∀ l, FiniteDimensional k (W m l)) →
      finrank k (aux_sym_1962 k (algebraMap K K' f) m) = ∑ l, finrank k (W m l) := by
    intro m hfin
    let Ψ : (∀ l, W m l) →ₗ[k] K' :=
      Φ.comp (LinearMap.pi fun l => (W m l).subtype.comp (LinearMap.proj l))
    have hΨ : ∀ a, Ψ a = Φ (fun l => (a l : K)) := fun a => rfl
    have hinj : Function.Injective Ψ := by
      intro a b hab
      rw [hΨ, hΨ] at hab
      funext l
      exact Subtype.ext (congrFun (h_step_41398 hab) l)
    have hrange : LinearMap.range Ψ = aux_sym_1962 k (algebraMap K K' f) m := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        rw [hΨ, h_step_13420]
        exact fun l => (hW m l _).1 (a l).2
      · intro hx
        refine ⟨fun l => ⟨bas.equivFun x l,
          (hW m l _).2 (((h_step_13420 m _).1 (by rw [h_step_44266]; exact hx)) l)⟩, ?_⟩
        rw [hΨ]
        exact h_step_44266 x
    have : ∀ l, Module.Finite k (W m l) := hfin
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all.2 aux_sym_398).and h_step_33668)
  set D := finrank k⟮algebraMap K K' f⟯ K' with hD
  set S : ℤ := ∑ l : Fin n, (((l : ℕ) : ℤ) * e / n + (-(((l : ℕ) : ℤ) * e)) / n) with h_step_38171
  have hS : S = (n.gcd e : ℤ) - n := AuxNs6742.sum_eq_lem_430 n e aux_sym_1930
  have hE : ∀ m, N ≤ m → S + n * ((m : ℤ) * e + 1 - g) + g' = m * D + 1 := by
    intro m hm
    obtain ⟨h1, h2⟩ := hN m hm
    have hl : ∀ l : Fin n, (finrank k (W m l) : ℤ) =
        (((l : ℕ) : ℤ) * e / n + (-(((l : ℕ) : ℤ) * e)) / n) + ((m : ℤ) * e + 1 - g) := by
      intro l
      linarith [(h1 l).2]
    have h3 : (finrank k (aux_sym_1962 k (algebraMap K K' f) m) : ℤ) + g' = m * D + 1 := by
      exact_mod_cast h2
    rw [hdim m fun l => (h1 l).1] at h3
    push_cast at h3
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [h_step_38171]
    linarith
  have aux_sym_5432 := hE N le_rfl
  have aux_sym_10280 := hE (N + 1) (Nat.le_succ N)
  push_cast at aux_sym_10280
  have hfin : (g' : ℤ) + n.gcd e = n * g + 1 := by
    linear_combination aux_sym_5432 - (N : ℤ) * (aux_sym_10280 - aux_sym_5432) - hS
  exact_mod_cast hfin

end aux_sym_5167.aux_sym_7962.AuxNs1254
