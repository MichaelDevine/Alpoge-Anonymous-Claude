import Proofs.Finset.FinsetMod3

namespace AuxNs4304.AuxNs98.AuxNs6858

open AuxNs4304.aux_sym_223

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [AuxNs345 H s x i] [AuxNs345 H s y j]
  [AuxNs345 H s z k] [AuxNs345 H s u l] [AuxNs345 H s v m] [AuxNs1675 H E] [AuxNs117 H C]

theorem aux_lem_1389 : AuxNs345 H s (aux_decl_739 E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    AuxNs345 H s (aux_decl_739 E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    AuxNs345 H s (aux_decl_739 E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold aux_decl_739
  exact ⟨.aux_lem_6968 x y z u v fun _ => .aux_sym_224 inferInstance (by decide),
    .aux_lem_6968 x y z u v fun _ => .aux_sym_224 inferInstance (by decide),
    .aux_lem_6968 x y z u v fun _ => .aux_sym_224 inferInstance (by decide)⟩

omit [AuxNs345 H s x i] [AuxNs345 H s y j] [AuxNs345 H s z k] [AuxNs345 H s u l] [AuxNs345 H s v m] in
theorem aux_le_lem_7332 (hH : aux_sym_8606 H) (a d : ℕ) : auxDef_450 E C a d ≤ aux_sym_1727 H (a + d) := by
  have ⟨_, _⟩ : AuxNs345 H (a + d) a 0 ∧ AuxNs345 H (a + d) d 0 := ⟨.aux_sym_363 le_self_add, .aux_sym_363 le_add_self⟩
  unfold auxDef_450 aux_sym_6090
  have o : AuxNs345 H (a + d) (8 * a) 10 := .aux_sym_224 inferInstance (by decide)
  have one : AuxNs345 H (a + d) 1 10 := .aux_sym_224 inferInstance (by decide)
  have it := (AuxNs345.iterate (F := aux_decl_739 E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => AuxNs345 H (a + d) p.1 j ∧ AuxNs345 H (a + d) p.2.1 j ∧ AuxNs345 H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : AuxNs345 H (a + d) (128 * (d + 1) * ((aux_decl_739 E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .aux_sym_224 inferInstance (by omega)
    exact this.aux_sym_5424 hH inferInstance (by decide)
  · have := o.aux_sym_224 l
    obtain ⟨p₁, p₂, p₃⟩ := aux_lem_1389 (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.aux_sym_224 (by omega), p₂.aux_sym_224 (by omega), p₃.aux_sym_224 (by omega)⟩

end AuxNs4304.AuxNs98.AuxNs6858
