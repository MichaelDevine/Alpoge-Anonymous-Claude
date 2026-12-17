import Proofs.General.AuxModule32

namespace AuxNs4304.aux_sym_223

open AuxNs5712 AuxNs2315 AuxNs5799 AuxNs4254

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [AuxNs345 H s x i] [AuxNs345 H s y j]
  [AuxNs345 H s z k] [AuxNs345 H s u l] [AuxNs345 H s v m] [AuxNs345 H s w n] [AuxNs1675 H fun _ => e] [AuxNs1675 H E] [AuxNs117 H C]

instance : AuxNs345 H s (auxDef_243 x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold auxDef_243
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_8590 x y z u) (max i (max j (max k l)) + 26) := .aux_lem_1835 x y z u fun _ => by
  unfold auxDef_8590
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_4748 x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold auxDef_4748
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_6428 x) (i + 12) := .aux_sym_1834 x fun _ => by
  unfold auxDef_6428
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_13897 x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold auxDef_13897
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_8071 x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold auxDef_8071
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (listSumDef_4 E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold listSumDef_4 auxDef_11806
  have : AuxNs345 H t (auxDef_13897 x y z) _ := inferInstance
  have (q) (k : AuxNs1162 H t q) := AuxNs345.aux_sym_42 (H := H) (s := t) (x := k.val) (y := auxDef_8071 x y (auxDef_13897 x y z))
    (C := fun k => AuxNs6749.bound (E k))
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_2374 E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold auxDef_2374
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_12209 x y z u) (max i (max j (max k l)) + 10) := .aux_lem_1835 x y z u fun _ => by
  unfold auxDef_12209
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_12141 x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .aux_lem_14306 x y z u v w fun _ => by
  unfold auxDef_12141
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (finsetSumDef_69 e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .aux_lem_6968 x y z u v fun t => by
  intro _ _ _ _ _
  unfold finsetSumDef_69
  extract_lets n'
  have : AuxNs345 H t n' _ := inferInstance
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (listSumDef_3 x y z u) (max i (max j (max k l)) + 19) := .aux_lem_1835 x y z u fun t => by
  intro _ _ _ _
  unfold listSumDef_3
  extract_lets B'
  have : AuxNs345 H t B' _ := inferInstance
  rw [list_sum_eq_lem_2]
  exact .aux_sym_224 inferInstance (by decide)

instance : AuxNs345 H s (auxDef_12512 e C x y z u) (max i (max j (max k l)) + 128) := .aux_lem_1835 x y z u fun t => by
  intro _ _ _ _
  unfold auxDef_12512
  extract_lets d' c'
  have : AuxNs345 H t d' _ := inferInstance
  have : AuxNs345 H t c' _ := inferInstance
  exact .aux_sym_224 inferInstance (by decide)

theorem aux_lem_33508 : AuxNs345 H s (aux_decl_733 e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    AuxNs345 H s (aux_decl_733 e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold aux_decl_733
  exact ⟨.lift₃ x y z fun _ => .aux_sym_224 inferInstance (by decide), .lift₃ x y z fun _ => .aux_sym_224 inferInstance (by decide)⟩

theorem aux_le_lem_4835 (g : aux_sym_8606 H) (a d : ℕ) : auxDef_661 e C a d ≤ aux_sym_1727 H (a + d) := by
  have ⟨_, _⟩ : AuxNs345 H (a + d) a 0 ∧ AuxNs345 H (a + d) d 0 := ⟨.aux_sym_363 le_self_add, .aux_sym_363 le_add_self⟩
  unfold auxDef_661
  extract_lets G
  have o : AuxNs345 H (a + d) G 10 := .aux_sym_224 inferInstance (by decide)
  have one : AuxNs345 H (a + d) 1 10 := .aux_sym_224 inferInstance (by decide)
  refine (AuxNs345.iterate (P := fun j (p : ℕ × ℕ) => AuxNs345 H (a + d) p.1 j ∧ AuxNs345 H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.aux_sym_5424 g inferInstance (by decide)
  have := o.aux_sym_224 l
  simpa only [max_self] using aux_lem_33508 (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end AuxNs4304.aux_sym_223
