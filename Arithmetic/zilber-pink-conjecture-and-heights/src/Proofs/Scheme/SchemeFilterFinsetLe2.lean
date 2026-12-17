module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
public import Foundations.Scheme.SchemeFilterContinuousEq2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxStruct18
variable {P : Type} (F : AuxStruct18 P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    aux_sym_360.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.aux_sym_342 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.aux_sym_2522 y (F.g y + 1),
    F.g y + 1, id, F.aux_lem_1186 y (by linarith) h0, h0, ?_⟩
  simp [F.aux_eq_lem_1938 y h0, mul_div_cancel₀ _ h0.ne']

theorem aux_decl_458 {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using SchemeFilterNs.AuxStruct92.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [aux_sym_360.M.AuxNs190, h₁, h₂]) 3

theorem aux_sym_1413 (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.aux_sym_336 c b, F.aux_sym_336 a e] using aux_sym_360.aux_le_lem_4459 (F.spec ![a, b, c, e]) 0 1 2 3

end AuxStruct18

end aux_sym_4249
