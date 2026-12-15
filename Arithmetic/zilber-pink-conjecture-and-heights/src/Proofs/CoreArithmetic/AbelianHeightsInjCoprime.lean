module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

@[expose] public section

namespace Arithmetic2.AbelianHeights

private theorem inj_prop_of_coprime_lem {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (polynomialRingsDef_1190 (g := g) hM k) := by
  intro c c' h
  simp only [polynomialRingsDef_1190, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have absDef_164 : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) absDef_164
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem core_arithmetic_eq_lem_18086 : IsCoprimeExistsPred28 := by
  intro g M hM k hk
  have hfin : Finite (CoreArithmeticNs3768 g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (inj_prop_of_coprime_lem hM hk)), fun _ => rfl⟩

end Arithmetic2.AbelianHeights
