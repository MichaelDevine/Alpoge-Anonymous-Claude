import Proofs.CoreArithmetic.ConvexMeasureNs2232

namespace CoreArithmeticNs2522.AbelianHeightsNs4.ConvexMeasureNs2232

open CoreArithmeticNs2522.Closed2

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j]
  [CoreArithmeticNs172 H s z k] [CoreArithmeticNs172 H s u l] [CoreArithmeticNs172 H s v m] [CoreArithmeticNs908 H E] [CoreArithmeticNs64 H C]

theorem core_arithmetic_prop_lem_180 : CoreArithmeticNs172 H s (witt_subspace_prop_lem_522 E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    CoreArithmeticNs172 H s (witt_subspace_prop_lem_522 E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    CoreArithmeticNs172 H s (witt_subspace_prop_lem_522 E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold witt_subspace_prop_lem_522
  exact ⟨.core_arithmetic_prop_lem_824 x y z u v fun _ => .core_arithmetic_le_lem_78 inferInstance (by decide),
    .core_arithmetic_prop_lem_824 x y z u v fun _ => .core_arithmetic_le_lem_78 inferInstance (by decide),
    .core_arithmetic_prop_lem_824 x y z u v fun _ => .core_arithmetic_le_lem_78 inferInstance (by decide)⟩

omit [CoreArithmeticNs172 H s x i] [CoreArithmeticNs172 H s y j] [CoreArithmeticNs172 H s z k] [CoreArithmeticNs172 H s u l] [CoreArithmeticNs172 H s v m] in
theorem core_arithmetic_le_lem_4734 (hH : CoreArithmeticNs3170 H) (a d : ℕ) : abelianHeightsDef_26 E C a d ≤ jump H (a + d) := by
  have ⟨_, _⟩ : CoreArithmeticNs172 H (a + d) a 0 ∧ CoreArithmeticNs172 H (a + d) d 0 := ⟨.ArtinGaloisStruct12 le_self_add, .ArtinGaloisStruct12 le_add_self⟩
  unfold abelianHeightsDef_26 abelianHeightsDef_484
  have o : CoreArithmeticNs172 H (a + d) (8 * a) 10 := .core_arithmetic_le_lem_78 inferInstance (by decide)
  have one : CoreArithmeticNs172 H (a + d) 1 10 := .core_arithmetic_le_lem_78 inferInstance (by decide)
  have it := (CoreArithmeticNs172.iterate (F := witt_subspace_prop_lem_522 E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => CoreArithmeticNs172 H (a + d) p.1 j ∧ CoreArithmeticNs172 H (a + d) p.2.1 j ∧ CoreArithmeticNs172 H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : CoreArithmeticNs172 H (a + d) (128 * (d + 1) * ((witt_subspace_prop_lem_522 E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .core_arithmetic_le_lem_78 inferInstance (by omega)
    exact this.core_arithmetic_le_lem_3312 hH inferInstance (by decide)
  · have := o.core_arithmetic_le_lem_78 l
    obtain ⟨p₁, p₂, p₃⟩ := core_arithmetic_prop_lem_180 (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.core_arithmetic_le_lem_78 (by omega), p₂.core_arithmetic_le_lem_78 (by omega), p₃.core_arithmetic_le_lem_78 (by omega)⟩

end CoreArithmeticNs2522.AbelianHeightsNs4.ConvexMeasureNs2232
