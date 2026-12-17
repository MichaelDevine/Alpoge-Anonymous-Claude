module
public import Proofs.Kaehler.KaehlerMvpolyMatrix

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem aux_mem_lem_843 (P : AuxNs1344 B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ aux_sym_2624 B y) : P.field E i f ∈ aux_sym_2624 B y := by
  unfold aux_sym_2624 at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact aux_le_lem_5972 B y c (P.aux_mem_lem_1688 hy E i (aux_mem_lem_2352 y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def derivationSubalgebraDerivDef (P : AuxNs1344 B ν g y) : Derivation B (aux_sym_2624 B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem deriv_eq_lem_6 (P : AuxNs1344 B ν g y) (t : aux_sym_2624 B y) :
    derivationSubalgebraDerivDef P t = fun j => P.deriv j t :=
  rfl

private abbrev auxDef_9988 (P : AuxNs1344 B ν g y) : Ω[aux_sym_2624 B y⁄B] →ₗ[aux_sym_2624 B y] Fin g → K :=
  (derivationSubalgebraDerivDef P).liftKaehlerDifferential

private theorem kaehler_deriv_eq_lem (P : AuxNs1344 B ν g y) (t : aux_sym_2624 B y) :
    auxDef_9988 P (KaehlerDifferential.D B (aux_sym_2624 B y) t) = fun j => P.deriv j t :=
  (derivationSubalgebraDerivDef P).liftKaehlerDifferential_comp_D t

private theorem aux_injective_lem_66 (P : AuxNs1344 B ν g y) (hP : kaehlerDerivSumDef_2 P) :
    Function.Injective (auxDef_9988 P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (aux_sym_2624 B y) (Set.range (KaehlerDifferential.D B (aux_sym_2624 B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, kaehler_deriv_eq_lem, deriv_eq_lem_6, Subalgebra.smul_def] using h


private theorem kaehler_sum_eq_of_submodule_lem (P : AuxNs1344 B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (aux_sym_7565 B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → aux_sym_2624 B y),
      (∀ i, (u i : K) ∈ aux_sym_7565 B y c ∧ (v i : K) ∈ aux_sym_7565 B y c) ∧
        auxDef_9988 P (∑ i, u i • KaehlerDifferential.D B (aux_sym_2624 B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, aux_le_lem_5972 B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, aux_mem_lem_344 B y (a i) c⟩,
    fun i => ⟨(f i).2, aux_mem_lem_2352 y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, deriv_eq_lem_6, Subalgebra.smul_def, ← ha]

private theorem alg_hom_deriv_eq_lem (P : AuxNs1344 B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.fld_1612 (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.sum_lem_174 E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [AuxNs1344.field]

private theorem alg_hom_eq_lem_332 (P : AuxNs1344 B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.alg_hom_fld_9]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem alg_hom_sum_eq_lem_8 (P : AuxNs1344 B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.aux_sym_9082 E k j * ∑ i, c i * P.fld_1612 (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.alg_hom_sum_eq_lem_12,
    alg_hom_eq_lem_332]
  simp

private theorem aux_eq_lem_6084 {u : B} (hu : IsUnit u) (i : Fin g) :
    auxDef_9852 u i * auxDef_9852 (↑hu.unit⁻¹ : B) i = 1 := by
  unfold auxDef_9852
  split_ifs <;> simp

theorem aux_lem_24081 : kaehlerAlgHomSumDef_3 := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := aux_injective_lem_66 P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, auxDef_9988 P ω = P.fld_1612 e := fun e =>
    have ⟨_, _, _, _, h⟩ := kaehler_sum_eq_of_submodule_lem P (P.submodule_deriv_mem_lem hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set aux_sym_6996 : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => auxDef_9852 (P.minor E) i * aux_sym_6996
  let h_step_1115 : Fin g → B := fun i => auxDef_9852 aux_sym_6996 i
  let e : Fin g → Ω[aux_sym_2624 B y⁄B] := fun i => s i • ω (E i)
  have h_step_15869 : ∀ i, auxDef_9988 P (e i) = s i • P.fld_1612 (E i) := fun i => by
    simp [e, hω]
  have h_step_12413 : ∀ i, h_step_1115 i * s i = aux_sym_6996 := fun i => by
    linear_combination aux_sym_6996 * aux_eq_lem_6084 hu i
  have aux_sym_10045 : ∀ i, s i * (P.minor E * h_step_1115 i) = 1 := fun i => by
    linear_combination auxDef_9852 (P.minor E) i * h_step_1115 i * hu.val_inv_mul +
      aux_eq_lem_6084 hu i
  let coeff : aux_sym_2624 B y → Fin g → aux_sym_2624 B y := fun v i =>
    ⟨h_step_1115 i • P.field E i v, Subalgebra.smul_mem _ (aux_mem_lem_843 P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (h_step_1115 i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (aux_sym_2624 B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [kaehler_deriv_eq_lem]
    ext j
    simp only [map_sum, LinearMap.map_smul, h_step_15869, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A aux_sym_6996 * (P.field E i v * P.fld_1612 (E i) j) := by
          rw [← Finset.mul_sum, alg_hom_deriv_eq_lem, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← h_step_12413 i, map_mul]
          ring
  have hli : LinearIndependent (aux_sym_2624 B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.aux_sym_9082 E k j * auxDef_9988 P ω j) hc
    simp only [map_sum, LinearMap.map_smul, h_step_15869, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := alg_hom_sum_eq_lem_8 P E k fun i => algebraMap (aux_sym_2624 B y) K (c i) * A (s i)
    have h2 : algebraMap (aux_sym_2624 B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (h_step_1115 k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, aux_sym_10045, map_one, mul_one] at h'
    exact Subtype.ext h'
  have aux_sym_2720 : ⊤ ≤ Submodule.span (aux_sym_2624 B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli aux_sym_2720, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (aux_sym_2624 B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli aux_sym_2720 i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, aux_eq_lem_6084,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, aux_sym_1515⟩ :=
      kaehler_sum_eq_of_submodule_lem P (Submodule.smul_of_tower_mem _ (s a) (P.submodule_deriv_mem_lem hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [h_step_15869, aux_sym_1515])

end aux_sym_5167.aux_sym_6953.AuxNs1443
