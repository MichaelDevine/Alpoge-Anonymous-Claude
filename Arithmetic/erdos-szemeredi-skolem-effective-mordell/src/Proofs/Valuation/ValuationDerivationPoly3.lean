module
public import Proofs.Valuation.ValuationPolySubmoduleDefs
public import Proofs.Valuation.ValuationPolyAlgHom4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K]

def algHomDef_181 (a : AuxNs2295 p k) (t : K) : K :=
  algebraMap k K (coeffDef_43 a) + aux_decl_454 p (t - algebraMap k K (wittRingHomCoeffDef a)) (algebraMap k K (wittRingHomCoeffDef a))

open Classical in
def algHomDef_64 (t : K) (a : k) (f : K) : aux_sym_360 k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : AuxNs5611 p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem eq_of_alg_hom_lem_139 {φ : M.Lift} {t : A} {a : AuxNs2295 p k}
    (h : φ.aux_decl_293 (t - algebraMap (AuxNs2295 p k) A a) = 0) : φ.aux_decl_293 t = algHomDef_181 a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (AuxNs2295 p k) A a)]
  rw [φ.aux_eq_lem_7174, h, φ.alg_hom_eq_lem_136, map_sub, M.aux_sym_6228, zero_add, algHomDef_181]

theorem AuxNs6282.sum_eq_of_alg_hom_lem_6 (F : AuxNs6282 M E) (hx : auxDef_12956 k M.aux_sym_363)
    (hc : ∀ P : aux_sym_360 k K, M.expDef_55 E P) {t : A} (ht : auxDef_12956 k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → AuxNs2295 p k} (ha : Function.Injective fun i => wittRingHomCoeffDef (a i))
    (h_step_3386 : ∀ (i : ι) (P : aux_sym_360 k K), P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1 →
      M.AuxNs4408 E P (t - algebraMap (AuxNs2295 p k) A (a i)) ∧
        ((P.aux_sym_61 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) : ℤ) : k) ≠ 0)
    (h_step_52772 : ∀ P : aux_sym_360 k K, 1 < P.1 (M.red t) → M.AuxNs4408 E P t ∧ ((P.aux_sym_61 (M.red t) : ℤ) : k) ≠ 0)
    (h_step_12352 : ∀ P : aux_sym_360 k K, (∀ i, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.valuationSubalgebraDef E P ∧ aux_sym_10661 k (M.red t) P = 0)
    {h : K} (hh : h ∈ submoduleDef_147 k M.aux_sym_363 (p + 1)) :
    F.auxDef_5138 h = ∑ i, sumDef_32 k (M.red t) (algHomDef_64 (M.red t) (wittRingHomCoeffDef (a i))
      (h / aux_sym_1376 k M.aux_sym_363 (M.red t) ^ (p + 1) * algHomDef_181 (a i) (M.red t))) := by
  classical
  have h_step_23599 : ∀ i, M.red (t - algebraMap (AuxNs2295 p k) A (a i)) = M.red t - algebraMap k K (wittRingHomCoeffDef (a i)) :=
    fun i => by rw [map_sub, M.aux_sym_6228]
  have hdt : aux_sym_1376 k M.aux_sym_363 (M.red t) ≠ 0 := (aux_iff_lem_1412 hx).1 ht
  have hdi : ∀ i, aux_sym_1376 k M.aux_sym_363 (M.red (t - algebraMap (AuxNs2295 p k) A (a i))) ≠ 0 := fun i => by
    rwa [h_step_23599, map_sub, Derivation.map_algebraMap, sub_zero]
  have aux_sym_8036 : ∀ i, M.red t - algebraMap k K (wittRingHomCoeffDef (a i)) ≠ 0 := fun i h0 => hdi i (by rw [h_step_23599, h0, map_zero])
  have hconst : ∀ (P : aux_sym_360 k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : aux_sym_360 k K) (i j : ι), P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (wittRingHomCoeffDef (a i) - wittRingHomCoeffDef (a j)) =
        (M.red t - algebraMap k K (wittRingHomCoeffDef (a j))) - (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨h_step_10656, hφt⟩ := M.aux_eq_zero_lem_1342 hdt
  choose φ hφ using fun i => M.aux_eq_zero_lem_1342 (hdi i)
  obtain ⟨ψ, h_step_20690, h_step_1804⟩ : ∃ ψ : aux_sym_360 k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1) → ψ P = h_step_10656 := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1 then φ hP.choose else h_step_10656,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.AuxNs19 E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.AuxNs19 E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := h_step_3386 i P hi
      rw [← h_step_23599 i] at hb
      rw [h_step_20690 P i hi]
      exact AuxNs5611.AuxNs4408.aux_lem_561 hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [h_step_1804 P hP]
      by_cases aux_sym_7039 : 1 < P.1 (M.red t)
      · exact AuxNs5611.AuxNs4408.aux_lem_561 hx (h_step_52772 P aux_sym_7039).1 (h_step_52772 P aux_sym_7039).2 hex hφt
      · rw [not_lt] at aux_sym_7039
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le aux_sym_7039 (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, aux_sym_2075⟩ := h_step_12352 P h1 aux_sym_7039
        refine AuxNs5611.AuxNs19.of_exp_lem_20 hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : aux_sym_4569 k K => D P) (aux_eq_lem_2051 hx ht)
        simp only [Finsupp.add_apply, aux_eq_lem_1001, aux_sym_2075] at this
        rw [P.aux_eq_lem_12141 hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).aux_decl_293 t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => aux_lem_573 (aux_sym_8036 i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [h_step_1804 P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, algHomDef_64 (M.red t) (wittRingHomCoeffDef (a i))
      (h / aux_sym_1376 k M.aux_sym_363 (M.red t) ^ (p + 1) * algHomDef_181 (a i) (M.red t)) ∈ aux_sym_4330 k K := fun i =>
    aux_mem_lem_2604 ((aux_lem_573 (aux_sym_8036 i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [algHomDef_64, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.aux_lem_24189 hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (sum_eq_of_finset_lem_46 ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [algHomDef_64, hi, ↓reduceIte, h_step_20690 P i hi, eq_of_alg_hom_lem_139 (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (wittRingHomCoeffDef (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [algHomDef_64, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [h_step_1804 P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [algHomDef_64, hP i, ↓reduceIte]).symm

end aux_sym_5167.aux_sym_3096
