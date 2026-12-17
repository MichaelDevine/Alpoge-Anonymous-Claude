import Proofs.Valuation.ValuationFinrankSubmoduleMem

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs974
open aux_sym_6463.V Module IsLocalRing ValuationFinrankNs4 Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_lem_32079 (φ : F) (P : aux_sym_360 k F) : (aux_sym_3308 k φ)⁻ P = max (-P.aux_sym_61 φ) 0 := by
  rw [← aux_eq_lem_1001]; rfl

theorem aux_eq_zero_lem_1402 {φ : F} {P : aux_sym_360 k F} (h : P.1 φ ≤ 1) : (aux_sym_3308 k φ)⁻ P = 0 := by
  have := (P.aux_lem_29087 φ).2 h
  rw [aux_lem_32079]; omega

theorem aux_le_lem_397 {φ : F} {P : aux_sym_360 k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (aux_sym_3308 k φ)⁻ P := by
  have := mt (P.aux_lem_29087 φ).1 h
  rw [aux_lem_32079]; omega

theorem eventually_mem_lem {φ y : F} (h : ∀ P : aux_sym_360 k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ aux_sym_2217 (n • (aux_sym_3308 k φ)⁻) := by
  obtain ⟨E, aux_sym_5432, hE⟩ := aux_le_lem_9124 (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (aux_sym_3308 k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [aux_eq_zero_lem_1402 s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (aux_le_lem_397 s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem eventually_filter_le_lem_58 {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((aux_sym_3308 k φ)⁻ + n • (aux_sym_3308 k φ)⁻).degree := by
  have := aux_lem_9664 h
  have : (1 : ℤ) ≤ (aux_sym_3308 k φ)⁻.degree := by
    rw [finrank_eq_lem_58 h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem aux_lem_20505 [CharZero k] (aux_sym_5952 : AuxNs1114) (D : aux_sym_4569 k F) (A : Finset (aux_sym_360 k F)) {P : aux_sym_360 k F} (hP : P ∉ A)
    (hd : 2 * (aux_sym_2928 k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ aux_sym_2217 D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, aux_sym_283 R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, card_sum_eq_of_finset_lem_8, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, aux_sym_283 R - aux_sym_283 P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (aux_sym_5952 k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (aux_sym_5952 k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : aux_sym_2217 (D - ∑ R ∈ insert P A, aux_sym_283 R) ≤
      aux_sym_2217 (D - ∑ R ∈ insert P A, aux_sym_283 R - aux_sym_283 P) => by
    have := Submodule.finrank_mono le
    unfold aux_sym_284 at e1 e2
    omega
  refine ⟨y, aux_le_lem_9854 (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, sum_eq_of_finset_lem_91]; split_ifs <;> omega
  · rw [exp_eq_lem_103 h1 h2, Finsupp.sub_apply, sum_eq_of_finset_lem_91, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := exp_iff_lem_10.1 h1 R
    rwa [Finsupp.sub_apply, sum_eq_of_finset_lem_91, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem aux_lem_5070 {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ aux_decl_367 W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem alg_hom_mem_lem_27 {a : K} (h : a ∈ W) : algebraMap K L a ∈ aux_decl_367 W f U :=
  (U.mem_or_inv_mem f).elim (fun e => aux_lem_5070 (.inl rfl) e (alg_hom_mem_of_subring_lem h))
    fun e => aux_lem_5070 (.inr rfl) e (alg_hom_mem_of_subring_lem h)

end aux_sym_5167.AuxNs99.AuxNs974
