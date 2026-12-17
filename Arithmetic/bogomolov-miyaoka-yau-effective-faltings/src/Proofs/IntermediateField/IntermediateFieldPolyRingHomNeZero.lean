import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs3965

open Polynomial IntermediateField

section Level

variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem aux_ne_zero_lem_685 {x : L} (hx : Transcendental E x) {n : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range n, c j ≠ 0) :
    ∑ j ∈ Finset.range n, algebraMap E L (c j) * x ^ j ≠ 0 := by
  obtain ⟨aux_sym_3336, hj0, hcj⟩ := hc
  intro h
  apply hx
  refine ⟨∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j, fun h0 => hcj ?_, ?_⟩
  · have := congrArg (fun P : E[X] => P.coeff aux_sym_3336) h0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, hj0] using this
  · simpa [map_sum] using h

@[reducible] def polyAevalDef_13 (x : L) : Algebra E[X] E⟮x⟯ :=
  (aeval (AdjoinSimple.gen E x)).toRingHom.toAlgebra

attribute [local instance] polyAevalDef_13

theorem alg_hom_aeval_eq_lem (x : L) (p : E[X]) :
    ((algebraMap E[X] E⟮x⟯ p : E⟮x⟯) : L) = aeval x p :=
  (aeval_algHom_apply (E⟮x⟯).val (AdjoinSimple.gen E x) p).symm

theorem aux_lem_125 {x : L} (hx : Transcendental E x) : IsFractionRing E[X] E⟮x⟯ := by
  have inj : Function.Injective (algebraMap E[X] E⟮x⟯) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra aux_sym_8036
    exact hx ⟨p, aux_sym_8036, by rw [← alg_hom_aeval_eq_lem, hp]; rfl⟩
  have : FaithfulSMul E[X] E⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine IsFractionRing.of_field E[X] E⟮x⟯ fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
  refine ⟨r, s, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, alg_hom_aeval_eq_lem, alg_hom_aeval_eq_lem]
  exact h

theorem aux_sym_1762 {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) (F : E[X][X])
    (h0 : F.coeff 0 ≠ 0) {D : ℕ} (hD : ∀ i, (F.coeff i).natDegree ≤ D)
    (hF : F.eval₂ (aeval x).toRingHom y = 0) :
    ∃ p q : E[X], q ≠ 0 ∧ p.natDegree ≤ D ∧ q.natDegree ≤ D ∧ aeval x q * y = aeval x p := by
  have := aux_lem_125 hx
  set r : E⟮x⟯ := ⟨y, hy⟩ with h_step_7004
  have hr : aeval r F = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ F (algebraMap E[X] E⟮x⟯) (E⟮x⟯).val.toRingHom r
    have h2 : (E⟮x⟯).val.toRingHom.comp (algebraMap E[X] E⟮x⟯) = (aeval x).toRingHom :=
      RingHom.ext fun p => alg_hom_aeval_eq_lem x p
    rw [h2] at h1
    show (E⟮x⟯).val.toRingHom (aeval r F) = (E⟮x⟯).val.toRingHom 0
    rw [map_zero, aeval_def]
    exact h1.trans hF
  have hnum := num_dvd_of_is_root (A := E[X]) hr
  have hden := den_dvd_of_is_root (A := E[X]) hr
  have hF0 : F ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨IsFractionRing.num E[X] r, IsFractionRing.den E[X] r,
    nonZeroDivisors.coe_ne_zero _, (natDegree_le_of_dvd hnum h0).trans (hD 0),
    (natDegree_le_of_dvd hden (leadingCoeff_ne_zero.mpr hF0)).trans (hD _), ?_⟩
  have h3 := IsFractionRing.mk'_num_den' E[X] r
  have hd : algebraMap E[X] E⟮x⟯ (IsFractionRing.den E[X] r) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den E[X] r).2
  rw [div_eq_iff hd] at h3
  have h4 := congrArg (fun z : E⟮x⟯ => (z : L)) h3
  simp only [IntermediateField.coe_mul, alg_hom_aeval_eq_lem] at h4
  rw [mul_comm, h4]

theorem clear {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) :
    ∃ F : E[X][X], F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom y = 0 := by
  have := aux_lem_125 hx
  let : Algebra E[X] L := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower E[X] E⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (alg_hom_aeval_eq_lem x p).symm
  obtain ⟨G, hG, h_step_17485⟩ := (IsFractionRing.isAlgebraic_iff E[X] E⟮x⟯ L).mpr hy
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  refine ⟨H, ?_, ?_⟩
  · rwa [map_zero, sub_zero, X_dvd_iff] at hH
  · rw [hGH, map_zero, sub_zero, map_mul, map_pow, aeval_X] at h_step_17485
    have := (mul_eq_zero.mp h_step_17485).resolve_left (pow_ne_zero _ hy0)
    rw [aeval_def] at this
    exact this

end Level

section Sums

variable {E L : Type} [Field E] [Field L] [Algebra E L]

def aux_sym_10983 (D : ℕ) (c : ℕ → E) (x : L) : L :=
  ∑ j ∈ Finset.range (D + 1), algebraMap E L (c j) * x ^ j

def aux_sym_3244 (d D : ℕ) (c : ℕ × ℕ → E) (x y : L) : L :=
  ∑ aux_sym_9412 ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1), algebraMap E L (c aux_sym_9412) * x ^ aux_sym_9412.2 * y ^ aux_sym_9412.1

theorem ne_zero_of_finset_lem_22 {x : L} (hx : Transcendental E x) {D : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range (D + 1), c j ≠ 0) : aux_sym_10983 D c x ≠ 0 :=
  aux_ne_zero_lem_685 hx hc

theorem aux_mem_lem_1914 (D : ℕ) (c : ℕ → E) (x : L) : aux_sym_10983 D c x ∈ E⟮x⟯ :=
  sum_mem fun _ _ =>
    mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self E x) _)

theorem coeff_aeval_eq_of_poly_lem_3 {D : ℕ} (p : E[X]) (hp : p.natDegree ≤ D) (x : L) :
    aeval x p = aux_sym_10983 D (fun j => p.coeff j) x := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [aux_sym_10983, Algebra.smul_def]

theorem finset_ne_zero_lem_14 {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) : ∃ (d D : ℕ) (c : ℕ × ℕ → E),
      (∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0) ∧ aux_sym_3244 d D c x y = 0 := by
  obtain ⟨F, h0, hF⟩ := clear hx hy0 hy
  have hle : ∀ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).natDegree ≤
      (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree :=
    fun i hi => Finset.le_sup (f := fun i => (F.coeff i).natDegree) hi
  refine ⟨F.natDegree, (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree,
    fun aux_sym_9412 => (F.coeff aux_sym_9412.1).coeff aux_sym_9412.2, ⟨(F.coeff 0).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle 0 (by simp))),
      leadingCoeff_ne_zero.mpr h0⟩, ?_⟩
  rw [eval₂_eq_sum_range] at hF
  rw [← hF, aux_sym_3244, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_aeval_eq_of_poly_lem_3 _ (hle i hi), aux_sym_10983,
    Finset.sum_mul]

theorem finset_ne_zero_lem_20 {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) {d D : ℕ}
    {c : ℕ × ℕ → E} (h0 : ∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0)
    (hs : aux_sym_3244 d D c x y = 0) : ∃ α β : ℕ → E,
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ aux_sym_10983 D β x * y = aux_sym_10983 D α x := by
  obtain ⟨aux_sym_3336, hj0, hc0⟩ := h0
  set s := Finset.range (d + 1) ×ˢ Finset.range (D + 1)
  set F : E[X][X] := ∑ aux_sym_9412 ∈ s, Polynomial.C (monomial aux_sym_9412.2 (c aux_sym_9412)) * Polynomial.X ^ aux_sym_9412.1 with h_step_23018
  have hcoeff : ∀ i, F.coeff i = ∑ aux_sym_9412 ∈ s, if i = aux_sym_9412.1 then monomial aux_sym_9412.2 (c aux_sym_9412) else 0 := by
    intro i
    simp only [h_step_23018, finsetSum_coeff, coeff_C_mul_X_pow]
  have hD : ∀ i, (F.coeff i).natDegree ≤ D := by
    intro i
    rw [hcoeff]
    refine natDegree_sum_le_of_forall_le _ _ fun aux_sym_9412 hij => ?_
    split_ifs
    · exact (natDegree_monomial_le _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hij).2))
    · simp
  have hF0 : F.coeff 0 ≠ 0 := by
    intro h
    apply hc0
    have h' := congrArg (fun P : E[X] => P.coeff aux_sym_3336) h
    simp only [hcoeff, finsetSum_coeff, coeff_zero] at h'
    rw [Finset.sum_eq_single (0, aux_sym_3336)] at h'
    · simpa using h'
    · rintro ⟨i, j⟩ _ aux_sym_8036
      split_ifs with hi
      · subst hi
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => (aux_sym_8036 (by simp only at h; rw [h])).elim
      · simp
    · intro hn
      exact absurd (Finset.mem_product.mpr ⟨by simp, hj0⟩) hn
  have h_step_46593 : F.eval₂ (aeval x).toRingHom y = 0 := by
    rw [← hs, h_step_23018, eval₂_finsetSum, aux_sym_3244]
    refine Finset.sum_congr rfl fun aux_sym_9412 _ => ?_
    simp [aeval_monomial]
  obtain ⟨p, q, aux_sym_2439, hp, hq, h⟩ := aux_sym_1762 hx hy F hF0 hD h_step_46593
  refine ⟨fun j => p.coeff j, fun j => q.coeff j, ⟨q.natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hq), leadingCoeff_ne_zero.mpr aux_sym_2439⟩, ?_⟩
  rw [← coeff_aeval_eq_of_poly_lem_3 q hq, ← coeff_aeval_eq_of_poly_lem_3 p hp, h]

end Sums

section Limit

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
  [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}

theorem eventually_ne_zero_lem {F : ℕ → Type} [∀ k, Field (F k)] {M : Type} [Field M]
    {f : (∀ k, F k) →+* M} (hf : ringHomEventuallyDef 𝒰 f) {w : ∀ k, F k} (h : f w ≠ 0) :
    ∀ᶠ k in 𝒰, w k ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun h' => h ((hf.2 w).mpr h')

theorem eq_of_alg_hom_lem_145 (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (D : ℕ) (c : ℕ → ∀ k, E k) (x : ∀ k, L k) :
    ℓ (fun k => aux_sym_10983 D (fun j => c j k) (x k)) = aux_sym_10983 D (fun j => e (c j)) (ℓ x) := by
  have : (fun k => aux_sym_10983 D (fun j => c j k) (x k)) =
      ∑ j ∈ Finset.range (D + 1), (fun k => algebraMap (E k) (L k) (c j k)) * x ^ j := by
    funext k
    simp [aux_sym_10983, Finset.sum_apply]
  rw [this, map_sum, aux_sym_10983]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hc]

theorem of_alg_hom_lem_75 (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (d D : ℕ) (c : ℕ × ℕ → ∀ k, E k) (x y : ∀ k, L k) :
    ℓ (fun k => aux_sym_3244 d D (fun aux_sym_9412 => c aux_sym_9412 k) (x k) (y k)) =
      aux_sym_3244 d D (fun aux_sym_9412 => e (c aux_sym_9412)) (ℓ x) (ℓ y) := by
  have : (fun k => aux_sym_3244 d D (fun aux_sym_9412 => c aux_sym_9412 k) (x k) (y k)) =
      ∑ aux_sym_9412 ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1),
        (fun k => algebraMap (E k) (L k) (c aux_sym_9412 k)) * x ^ aux_sym_9412.2 * y ^ aux_sym_9412.1 := by
    funext k
    simp [aux_sym_3244, Finset.sum_apply]
  rw [this, map_sum, aux_sym_3244]
  refine Finset.sum_congr rfl fun aux_sym_9412 _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hc]

theorem of_alg_hom_lem_139 (he : ringHomEventuallyDef 𝒰 e) (hℓ : ringHomEventuallyDef 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) : Transcendental K (ℓ x) := by
  rintro ⟨P, hP, hPx⟩
  set c : ℕ → ∀ k, E k := fun j => Function.surjInv he.1 (P.coeff j)
  have hce : ∀ j, e (c j) = P.coeff j := fun j => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => aux_sym_10983 P.natDegree (fun j => c j k) (x k)) = 0 := by
    rw [eq_of_alg_hom_lem_145 hc, ← hPx, coeff_aeval_eq_of_poly_lem_3 P le_rfl]
    simp only [hce]
  have h2 : ∀ᶠ k in 𝒰, c P.natDegree k ≠ 0 :=
    eventually_ne_zero_lem he (by rw [hce]; exact leadingCoeff_ne_zero.mpr hP)
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := (((hℓ.2 _).mp h1).and h2).exists
  exact ne_zero_of_finset_lem_22 (hx k) ⟨P.natDegree, Finset.self_mem_range_succ _, aux_sym_969⟩ aux_sym_6640

theorem mem_of_alg_hom_lem_26 (he : ringHomEventuallyDef 𝒰 e) (hℓ : ringHomEventuallyDef 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) (w : ∀ k, L k)
    (hw : ∀ k, w k ∈ (E k)⟮x k⟯) (halg : IsAlgebraic K⟮ℓ x⟯ (ℓ w)) : ℓ w ∈ K⟮ℓ x⟯ := by
  by_cases hw0 : ℓ w = 0
  · rw [hw0]
    exact zero_mem _
  have hxK := of_alg_hom_lem_139 he hℓ hc x hx
  obtain ⟨d, D, c, ⟨aux_sym_3336, hj0, hc0⟩, hs⟩ := finset_ne_zero_lem_14 hxK hw0 halg
  set a : ℕ × ℕ → ∀ k, E k := fun aux_sym_9412 => Function.surjInv he.1 (c aux_sym_9412)
  have hae : ∀ aux_sym_9412, e (a aux_sym_9412) = c aux_sym_9412 := fun aux_sym_9412 => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => aux_sym_3244 d D (fun aux_sym_9412 => a aux_sym_9412 k) (x k) (w k)) = 0 := by
    rw [of_alg_hom_lem_75 hc]
    simpa only [hae] using hs
  have h2 : ∀ᶠ k in 𝒰, a (0, aux_sym_3336) k ≠ 0 := eventually_ne_zero_lem he (by rw [hae]; exact hc0)
  have hS := ((hℓ.2 _).mp h1).and h2
  have hex : ∀ k, ∃ α β : ℕ → E k,
      (aux_sym_3244 d D (fun aux_sym_9412 => a aux_sym_9412 k) (x k) (w k) = 0 ∧ a (0, aux_sym_3336) k ≠ 0) →
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ aux_sym_10983 D β (x k) * w k = aux_sym_10983 D α (x k) := by
    intro k
    by_cases hk : aux_sym_3244 d D (fun aux_sym_9412 => a aux_sym_9412 k) (x k) (w k) = 0 ∧ a (0, aux_sym_3336) k ≠ 0
    · obtain ⟨α, β, h⟩ := finset_ne_zero_lem_20 (hx k) (hw k) ⟨aux_sym_3336, hj0, hk.2⟩ hk.1
      exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose α β hαβ using hex
  have hS' : ∀ᶠ k in 𝒰, (∃ j ∈ Finset.range (D + 1), β k j ≠ 0) ∧
      aux_sym_10983 D (β k) (x k) * w k = aux_sym_10983 D (α k) (x k) := hS.mono fun k hk => hαβ k hk
  have hq : aux_sym_10983 D (fun j => e (fun k => β k j)) (ℓ x) ≠ 0 := by
    refine ne_zero_of_finset_lem_22 hxK ?_
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have hz : ∀ᶠ k in 𝒰, ∀ j ∈ Finset.range (D + 1), β k j = 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj => (he.2 _).mp (aux_sym_3246 j hj)
    obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := (hS'.and hz).exists
    obtain ⟨j, hj, aux_sym_8036⟩ := aux_sym_6640.1
    exact aux_sym_8036 (aux_sym_969 j hj)
  have heq : aux_sym_10983 D (fun j => e (fun k => β k j)) (ℓ x) * ℓ w =
      aux_sym_10983 D (fun j => e (fun k => α k j)) (ℓ x) := by
    rw [← eq_of_alg_hom_lem_145 hc D (fun j k => β k j), ← eq_of_alg_hom_lem_145 hc D (fun j k => α k j), ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact (hℓ.2 _).mpr (hS'.mono fun k hk => sub_eq_zero.mpr hk.2)
  rw [mul_comm, ← eq_div_iff hq] at heq
  rw [heq]
  exact div_mem (aux_mem_lem_1914 _ _ _) (aux_mem_lem_1914 _ _ _)

end Limit

end AuxNs3965

theorem AuxNs3965 : auxDef_5821 := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc x hx
  exact ⟨aux_sym_5167.AuxNs2369.AuxNs409.AuxNs3965.of_alg_hom_lem_139 he hℓ hc x hx,
    fun w hw halg =>
      aux_sym_5167.AuxNs2369.AuxNs409.AuxNs3965.mem_of_alg_hom_lem_26 he hℓ hc x hx w hw halg⟩

end aux_sym_5167.AuxNs2369.AuxNs409
