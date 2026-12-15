import Proofs.ArtinGalois.ArtinGaloisNs1542SumMem1318

namespace LinearRecurrenceNs142.LinearRecurrenceNs24

open LinearRecurrenceNatNs8 Polynomial
open ArtinGaloisNs1542

variable [Primcodable AlgebraicNumbers]

theorem computable_iff_lem_14 [ComputableTypeclass] :
    ∃ R : ℕ → List AlgebraicNumbers, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ CoreArithmeticNs1004 b := by
  classical
  obtain ⟨R, h1, h2⟩ := computable_iff_lem_16
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (computable_exists_lem_16 (r := fun _ (a : ℤ) => a ≠ 0) (computable_eq_lem_590 (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((IsLinearRecurrenceIffPred (CoreArithmeticInjNs2.computable_eq_lem_550 b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : AlgebraicNumbers)),
    computable_eq_lem_28 (computable_eq_lem_38 (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [artin_galois_iff_lem_624]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem computable_iff_lem_20 [ComputableTypeclass] : ∃ S : List AlgebraicNumbers → List AlgebraicNumbers × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ CoreArithmeticNs1004 (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := computable_iff_lem_14
  obtain ⟨b, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_exists_lem_312 (r := fun (xs : List AlgebraicNumbers) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by tac_step_14) fun xs => by simpa [h2] using abs_exists_lem_528 xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨linear_recurrence_eq_lem_500 xs, h2 _⟩⟩

theorem linear_recurrence_eq_of_computable_lem_18 (hc : IsComputableExistsPred4) {A : Type} [Primcodable A] {l l' : A → List AlgebraicNumbers} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut AlgebraicNumbers, (l a).map g = l' a :=
  computable_eq_lem_722 hc (hl.pair hl')

theorem linear_recurrence_mem_of_computable_lem [ComputableTypeclass] (hc : IsComputableExistsPred4) :
    ∃ I : List AlgebraicNumbers × List AlgebraicNumbers → List (List AlgebraicNumbers), Computable I ∧ ∀ fixed xs artinGaloisDef_1116,
      artinGaloisDef_1116 ∈ I (fixed, xs) ↔ ∃ g : RingAut AlgebraicNumbers, (∀ z ∈ fixed, g z = z) ∧ xs.map g = artinGaloisDef_1116 := by
  classical
  obtain ⟨R, h1, h2⟩ := computable_iff_lem_14
  obtain ⟨b, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_exists_lem_312 (r := fun (xs : List AlgebraicNumbers) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (computable_mem_lem_4 (r := fun (y : List AlgebraicNumbers × ℕ) z => z ∈ R y.2) (computable_mem_lem (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using abs_exists_lem_528 xs
  refine ⟨fun x => (IsLinearRecurrenceIffPred (R (b x.2)) x.2.length).filter fun artinGaloisDef_1116 =>
      decide (∃ g : RingAut AlgebraicNumbers, (x.1 ++ x.2).map g = x.1 ++ artinGaloisDef_1116),
    computable_eq_lem_38 (by fun_prop) (computable_eq_lem_722 hc
      (g := fun y : (List AlgebraicNumbers × List AlgebraicNumbers) × List AlgebraicNumbers => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs artinGaloisDef_1116 => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, artin_galois_iff_lem_828, linear_recurrence_iff_lem_106]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (artin_galois_mem_lem_904 g ((h2 _ _).1 (linear_recurrence_eq_lem_500 xs z hz)))

theorem linear_recurrence_mem_of_computable_lem_6 [ComputableTypeclass] (hc : IsComputableExistsPred4) :
    ComputablePred fun x : AlgebraicNumbers × AlgebraicNumbers => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := linear_recurrence_mem_of_computable_lem hc
  refine (computable_mem_lem_4 (r := fun (x : AlgebraicNumbers × AlgebraicNumbers) artinGaloisDef_1116 => artinGaloisDef_1116 = [x.2]) (computable_eq_lem_590 (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [artin_galois_eq_lem_5522, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem linear_recurrence_eq_of_computable_lem_8 [ComputableTypeclass] (hc : IsComputableExistsPred4) :
    ∃ I : AlgebraicNumbers × List AlgebraicNumbers → List (List AlgebraicNumbers), Computable I ∧ ∀ α xs artinGaloisDef_1116,
      artinGaloisDef_1116 ∈ I (α, xs) ↔ ∃ g : CoreArithmeticNs92 (gen α), xs.map g.1 = artinGaloisDef_1116 := by
  obtain ⟨I, h1, h2⟩ := linear_recurrence_mem_of_computable_lem hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs artinGaloisDef_1116 => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, abs_iff_lem_164.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using abs_iff_lem_164.1 g.2, b⟩⟩

end LinearRecurrenceNs142.LinearRecurrenceNs24
