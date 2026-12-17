import Proofs.Metric.ZmodPrimeDist9
import Proofs.Finset.SubgroupNnrealFinset

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.AuxNs6234 aux_sym_10020

private theorem aux_eq_lem_421 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {z : W.M.F} (hz : aux_sym_34 Z z) (t : aux_sym_311 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.aux_sym_35 t.fld_1142).mono (aux_sym_10186 A Z)
  have aux_sym_403 := hz.mono (aux_sym_2975 A Z)
  have n := hy.aux_sym_3123 D t.fld_2846
  have aux_sym_10730 := hy.eqv.aux_sym_35 t.fld_2846
  exact ⟨by rw [(dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 fx aux_sym_403).2, aux_sym_7494 (y D)],
    by rw [aux_sym_7494 (x A), (dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 aux_sym_403 fx).2]⟩

private theorem dist_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {z : W.M.F} {a : ℝ} (hz : aux_sym_34 Z z) (h : distDef_23 a x y) (t : aux_sym_311 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(aux_eq_lem_421 hx hy hz (t.left Prod.fst)).1, (aux_eq_lem_421 hx hy hz t).1]
  exact (dist_le_lem_191 _ _ _).trans (h _ _ t.aux_sym_4795)

private theorem dist_le_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : aux_sym_34 Z z) (h : AuxNs1023 b y Z f z) (t : aux_sym_311 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(aux_eq_lem_421 hx hy hz (t.right f)).2, (aux_eq_lem_421 hx hy hz t).2]
  exact (dist_le_lem_191 _ _ _).trans (h _ t.fld_2846 t.aux_sym_2109)

theorem aux_lem_22454 : primeDef_141 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := aux_lem_15347 hE hi
  have aux_sym_2044 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : aux_sym_34 (aux_sym_352 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.aux_sym_35 (shift hE hi f).1).mono (aux_lem_24822 (fun q : Γ × Δ => q.1 + f q.2) (aux_sym_352 E Z))
  have aux_sym_403 := hz.mono (aux_sym_2975 E Z)
  rw [← (dist_eq_lem_62 t.aux_lem_21756 (hy.aux_sym_3123 D t.fld_2846) (hy.eqv.aux_sym_35 t.fld_2846) ((aux_lem_5172 _).1.box _ f₁ _ aux_sym_403)
    ((aux_lem_5172 _).1.box _ ((hx.aux_sym_35 hE).mono (aux_sym_10186 E Z)) _ aux_sym_403)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    dist_le_of_prime_lem_2 hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    dist_le_of_prime_lem hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    dist_le_of_prime_lem_2 hx hy hz h (t.right f)
  have s₄ := dist_le_of_prime_lem hx hy hz h' t (x := x) (A := E)
  rw [aux_sym_2044] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end aux_sym_5167.E.AuxNs6906
