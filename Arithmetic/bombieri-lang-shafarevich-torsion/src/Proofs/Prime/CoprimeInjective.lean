module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

private theorem injective_of_coprime_lem {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (auxDef_13416 (g := g) hM k) := by
  intro c c' h
  simp only [auxDef_13416, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have aux_sym_3024 : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) aux_sym_3024
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem aux_lem_23465 : coprimeDef_21 := by
  intro g M hM k hk
  have hfin : Finite (aux_sym_10374 g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (injective_of_coprime_lem hM hk)), fun _ => rfl⟩

end aux_sym_5167.aux_sym_6953
