import Proofs.General.AuxLemmas744
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_of_laurent_lem_9 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem sum_eq_lem_643 (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    aux_sym_42 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold aux_sym_42
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem aux_lem_17322 (p : ℕ → R) : aux_sym_42 p 0 = 0 := by
  simp [aux_sym_42]

private theorem aux_lem_4782 (p : ℕ → R) (y z : R⸨X⸩) : aux_sym_42 p (y + z) = aux_sym_42 p y + aux_sym_42 p z := by
  obtain ⟨M, hM⟩ := coeff_eq_zero_of_laurent_lem_9 y
  obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 z
  rw [sum_eq_lem_643 p y (N := M + N) fun l hl => hM l (by omega),
    sum_eq_lem_643 p z (N := M + N) fun l hl => hN l (by omega),
    sum_eq_lem_643 p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem aux_eq_lem_9193 (p : ℕ → R) (a : R) (y : R⸨X⸩) : aux_sym_42 p (a • y) = a * aux_sym_42 p y := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 y
  rw [sum_eq_lem_643 p y hN, sum_eq_lem_643 p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def laurentLinearMapDef (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := aux_sym_42 p
  map_add' := aux_lem_4782 p
  map_smul' := aux_eq_lem_9193 p

private theorem aux_eq_lem_16244 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R} (hp : ∀ j ∈ C.aux_sym_7455, p j = 0) (j : ℕ) :
    aux_sym_42 p (C.f j) = p j := by
  by_cases hj : j ∈ C.aux_sym_7455
  · rw [hC.zero j hj, hp j hj, aux_lem_17322]
  · unfold aux_sym_42
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.aux_sym_8234 j hj j hj]
      simp
    · by_cases hlg : l ∈ C.aux_sym_7455
      · rw [hp l hlg, mul_zero]
      · rw [hC.aux_sym_8234 j hj l hlg]
        simp [hl]

private theorem eq_of_laurent_submodule_lem {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R} (hp : aux_decl_954 C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    aux_sym_42 p (y * z) = aux_sym_42 p y * aux_sym_42 p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, aux_eq_lem_16244 hC hp.2.1, aux_eq_lem_16244 hC hp.2.1]
    | zero => rw [mul_zero, aux_lem_17322, mul_zero]
    | add u v _ _ hu aux_sym_6589 => rw [mul_add, aux_lem_4782, aux_lem_4782, hu, aux_sym_6589, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, aux_eq_lem_9193,
        HahnSeries.C_mul_eq_smul, aux_eq_lem_9193, hu, mul_left_comm]
  | zero => rw [zero_mul, aux_lem_17322, zero_mul]
  | add u v _ _ hu aux_sym_6589 => rw [add_mul, aux_lem_4782, aux_lem_4782, hu, aux_sym_6589, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, aux_eq_lem_9193, HahnSeries.C_mul_eq_smul,
      aux_eq_lem_9193, hu, mul_assoc]

private theorem laurent_alg_hom_eq_lem_2 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem aux_sym_1622 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R} (hp : aux_decl_954 C p) (r : R) :
    aux_sym_42 p (algebraMap R R⸨X⸩ r) = r := by
  rw [laurent_alg_hom_eq_lem_2, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, aux_eq_lem_9193, ← hC.one, aux_eq_lem_16244 hC hp.2.1, hp.1, mul_one]

private def auxDef_11006 (C : AuxStruct209 R g) (hC : C.AuxNs91) (p : ℕ → R) (hp : aux_decl_954 C p) : C.ring →ₐ[R] R where
  toFun y := aux_sym_42 p y.1
  map_one' := by
    show aux_sym_42 p (1 : R⸨X⸩) = 1
    rw [← hC.one, aux_eq_lem_16244 hC hp.2.1, hp.1]
  map_mul' y z := eq_of_laurent_submodule_lem hC hp ((LaurentSubmoduleNs5.submodule_iff_of_laurent_lem hC _).1 y.2)
    ((LaurentSubmoduleNs5.submodule_iff_of_laurent_lem hC _).1 z.2)
  map_zero' := aux_lem_17322 p
  map_add' y z := aux_lem_4782 p y.1 z.1
  commutes' r := aux_sym_1622 hC hp r

private theorem eq_of_alg_hom_lem_278 {C : AuxStruct209 R g} (hC : C.AuxNs91) (χ : C.ring →ₐ[R] R) :
    ∃ p, aux_decl_954 C p ∧ ∀ y, χ y = aux_sym_42 p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = aux_sym_42 p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((LaurentSubmoduleNs5.aux_sym_8543 hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, laurent_alg_hom_eq_lem_2, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [sum_eq_lem_643 p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem finset_coeff_eq_lem_4 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R} (hp : aux_decl_954 C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : AuxNs2916 j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := LaurentSubmoduleNs5.of_laurent_lem_22 (LaurentSubmoduleNs5.aux_lem_29748 hC (j := 2 * g + 1) (by omega))
      (LaurentSubmoduleNs5.aux_lem_29748 hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, sum_eq_lem_643 p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem aux_eq_lem_15911 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p p' : ℕ → R} (hp : aux_decl_954 C p)
    (hp' : aux_decl_954 C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [finset_coeff_eq_lem_4 hC hp hj, finset_coeff_eq_lem_4 hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem aux_mem_lem_107 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R} (hp : aux_decl_954 C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [AuxStruct209.c] using hc i (n + i)
  have aux_sym_8200 : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [finset_coeff_eq_lem_4 hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (aux_sym_8200 _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem aux_eq_lem_5541 {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    aux_sym_42 (ρ ∘ p) (y.map ρ) = ρ (aux_sym_42 p y) := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 y
  rw [sum_eq_lem_643 p y hN, sum_eq_lem_643 (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem aux_lem_30006 {C : AuxStruct209 R g} {p : ℕ → R} (hp : aux_decl_954 C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : aux_decl_954 (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← aux_eq_lem_5541]
    congr 1
    exact map_mul (BaseChange.aux_sym_367 ρ) (C.f a) (C.f b)

private theorem eq_of_laurent_alg_hom_lem_4 {C C' : AuxStruct209 R g} (hC : C.AuxNs91) (hC' : C'.AuxNs91)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : aux_decl_954 C p)
    (hp' : aux_decl_954 C' p') (h : ∀ j, p j = aux_sym_42 p' (Φ (C.f j))) : ∀ y ∈ C.ring, aux_sym_42 p y = aux_sym_42 p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have h_step_26873 : ∀ {D : AuxStruct209 R g}, D.AuxNs91 → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (LaurentSubmoduleNs5.submodule_iff_of_laurent_lem hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [aux_eq_lem_16244 hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, aux_sym_1622 hC hp, aux_sym_1622 hC' hp']
  | add x z _ _ hx hz => rw [map_add, aux_lem_4782, aux_lem_4782, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, eq_of_laurent_submodule_lem hC hp (h_step_26873 hC x hx') (h_step_26873 hC z hz'),
      eq_of_laurent_submodule_lem hC' hp' (h_step_26873 hC' _ (hmem x hx')) (h_step_26873 hC' _ (hmem z hz')), hx, hz]

private theorem eq_of_laurent_alg_hom_lem_22 {C C' : AuxStruct209 R g} (hC : C.AuxNs91) (hC' : C'.AuxNs91) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.AuxNs199 C' μ Φ) {p : ℕ → R} (hp : aux_decl_954 C p) :
    (∃! p', aux_decl_954 C' p' ∧ ∀ j, p j = aux_sym_42 p' (Φ (C.f j))) ∧
      ∀ p', aux_decl_954 C' p' → (∀ j, p j = aux_sym_42 p' (Φ (C.f j))) → ∀ y ∈ C.ring, aux_sym_42 p y = aux_sym_42 p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', aux_sym_6589⟩ := eq_of_alg_hom_lem_278 hC' ((auxDef_11006 C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, aux_sym_42 p x = aux_sym_42 p' (Φ x) := fun x hx => by
    rw [← aux_sym_6589 ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => eq_of_laurent_alg_hom_lem_4 hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), aux_eq_lem_16244 hC hp.2.1]
  · have h_step_43093 := eq_of_laurent_alg_hom_lem_4 hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, h_step_52459⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at h_step_52459
    rw [← aux_eq_lem_16244 hC' hp''.2.1, ← aux_eq_lem_16244 hC' hp'.2.1, ← h_step_52459, ← h_step_43093 y hy, key y hy]

theorem aux_lem_4389 : auxDef_11838 := by
  intro _ R _ g C hC
  exact ⟨eq_of_alg_hom_lem_278 hC, fun p hp => ⟨⟨auxDef_11006 C hC p hp, fun _ => rfl⟩, aux_eq_lem_16244 hC hp.2.1,
    fun _ hp' h => aux_eq_lem_15911 hC hp hp' h, fun S hc h => aux_mem_lem_107 hC hp S hc h,
    fun _ _ ρ => ⟨aux_lem_30006 hp ρ, fun y => aux_eq_lem_5541 ρ p y⟩,
    fun _ _ _ hC' hiso => eq_of_laurent_alg_hom_lem_22 hC hC' hiso hp⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
