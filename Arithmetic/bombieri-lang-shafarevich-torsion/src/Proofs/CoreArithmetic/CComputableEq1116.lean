import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs170PolynomialRingsExists
set_option autoImplicit false

namespace ProjectiveVarieties.C

theorem computable_eq_lem_1116 : PolynomialRingsStruct340 → IsDiscrFinrankCardExistsPred := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.val_fld_2690 id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.val_fld_2690 _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.val_fld_2690 _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.val_fld_2690 _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => CombinatoricsGraphNs170.ideal_exists_of_prime_lem o.traceDual o.hull l p⟩
end ProjectiveVarieties.C
