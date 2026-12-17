import Proofs.Galois.GaloisIntermediateFieldPolyEq

namespace aux_sym_9224.AuxNs810

open aux_sym_7783 Polynomial
open AuxNs3469

variable [Primcodable aux_sym_4014]

theorem computable_list_iff_lem_5 [ComputableClass] :
    ∃ R : ℕ → List aux_sym_4014, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ AuxNs1833 b := by
  classical
  obtain ⟨R, h1, h2⟩ := computable_list_iff_lem_6
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (aux_lem_10112 (r := fun _ (a : ℤ) => a ≠ 0) (aux_eq_lem_7371 (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((aux_sym_6779 (aux_sym_7730.aux_sym_4728 b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : aux_sym_4014)),
    computable_of_list_lem (aux_lem_469 (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [aux_iff_lem_1572]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem computable_list_iff_lem_7 [ComputableClass] : ∃ S : List aux_sym_4014 → List aux_sym_4014 × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ AuxNs1833 (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := computable_list_iff_lem_5
  obtain ⟨b, aux_sym_5336, aux_sym_5555⟩ := aux_lem_6996 (r := fun (xs : List aux_sym_4014) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by h_step_26065) fun xs => by simpa [h2] using mem_of_list_lem_67 xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨aux_sym_5555 xs, h2 _⟩⟩

theorem eq_of_computable_list_lem (hc : listDef_9) {A : Type} [Primcodable A] {l l' : A → List aux_sym_4014} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut aux_sym_4014, (l a).map g = l' a :=
  aux_lem_18339 hc (hl.pair hl')

theorem computable_list_iff_lem_2 [ComputableClass] (hc : listDef_9) :
    ∃ I : List aux_sym_4014 × List aux_sym_4014 → List (List aux_sym_4014), Computable I ∧ ∀ fixed xs aux_sym_7479,
      aux_sym_7479 ∈ I (fixed, xs) ↔ ∃ g : RingAut aux_sym_4014, (∀ z ∈ fixed, g z = z) ∧ xs.map g = aux_sym_7479 := by
  classical
  obtain ⟨R, h1, h2⟩ := computable_list_iff_lem_5
  obtain ⟨b, aux_sym_5336, aux_sym_5555⟩ := aux_lem_6996 (r := fun (xs : List aux_sym_4014) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (mem_of_computable_list_lem (r := fun (y : List aux_sym_4014 × ℕ) z => z ∈ R y.2) (aux_mem_lem_410 (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using mem_of_list_lem_67 xs
  refine ⟨fun x => (aux_sym_6779 (R (b x.2)) x.2.length).filter fun aux_sym_7479 =>
      decide (∃ g : RingAut aux_sym_4014, (x.1 ++ x.2).map g = x.1 ++ aux_sym_7479),
    aux_lem_469 (by fun_prop) (aux_lem_18339 hc
      (g := fun y : (List aux_sym_4014 × List aux_sym_4014) × List aux_sym_4014 => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs aux_sym_7479 => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, iff_of_list_lem_10, iff_of_list_lem_9]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (aux_mem_lem_1816 g ((h2 _ _).1 (aux_sym_5555 xs z hz)))

theorem aux_mem_lem_2240 [ComputableClass] (hc : listDef_9) :
    ComputablePred fun x : aux_sym_4014 × aux_sym_4014 => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := computable_list_iff_lem_2 hc
  refine (mem_of_computable_list_lem (r := fun (x : aux_sym_4014 × aux_sym_4014) aux_sym_7479 => aux_sym_7479 = [x.2]) (aux_eq_lem_7371 (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [aux_iff_lem_1152, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem computable_list_iff_lem [ComputableClass] (hc : listDef_9) :
    ∃ I : aux_sym_4014 × List aux_sym_4014 → List (List aux_sym_4014), Computable I ∧ ∀ α xs aux_sym_7479,
      aux_sym_7479 ∈ I (α, xs) ↔ ∃ g : AuxNs181 (gen α), xs.map g.1 = aux_sym_7479 := by
  obtain ⟨I, h1, h2⟩ := computable_list_iff_lem_2 hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs aux_sym_7479 => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, aux_iff_lem_1544.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using aux_iff_lem_1544.1 g.2, b⟩⟩

end aux_sym_9224.AuxNs810
