import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq39
import Proofs.MvPolynomial.MvpolyMatrixDetLe39
import Proofs.MvPolynomial.MvpolyMatrixSubmodule87

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3964
open Matrix Complex aux_sym_9078 Filter Topology Metric MvPolynomial aux_sym_2832.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open AuxNs893 (auxDef_5027 mvpolyComplexDistDef_10 AuxNs34 aux_sym_9622)
open aux_sym_3620 (E)
attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

def submoduleComplexDef (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_7570 𝔥 T → aux_sym_1601 𝔥 N →
  ∃ h : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → AuxNs196 (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    aux_sym_13 𝔥 = Submodule.span ℂ (Set.range fun k => toC (aux_sym_345 (h k)))

def aux_sym_2706 (a b R : ℕ) : ℕ := aux_sym_3620.aux_sym_8248 (a + 40) (b + a + E 9 R)
theorem complex_lem_131 (cn : mvpolyComplexDistDef_10) {M R : ℕ} (aux_sym_6523 : AuxNs34 6 g M) (aux_sym_8806 : aux_sym_9622 g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (aux_sym_3628 (g + r))) (v : aux_sym_3628 (g + r) → ι → ℤ) (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ AuxNs119 (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, aux_sym_3620.AuxNs781 Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, AuxNs893.aux_sym_7087 R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (aux_sym_261 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    aux_sym_2706 (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → aux_sym_3628 (g + r)) (d : ℂ → ι → ℂ), complexDistDef_15 T ∧ aux_sym_8435 d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ mvpolyComplexDistDef_12 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (aux_sym_261 (T t))) (Q l) = 0 :=
  cn g M aux_sym_6523 r R aux_sym_8806 δ e ι L β Y S v f Q
attribute [local irreducible] aux_sym_2706

theorem complex_dist_ne_of_mvpoly_lem (G : AuxStruct184) (l : aux_sym_3875) (cn : mvpolyComplexDistDef_10) {M R₀ δ m e : ℕ} (aux_sym_6523 : AuxNs34 6 g M) (aux_sym_8806 : aux_sym_9622 g r M R₀) {𝔲 : Sub r}
    {D : AuxNs462 g r M 𝔲} (ha : D.aux_sym_9507) {W : Set (aux_sym_3628 (g + r))} {β : Type} {f : β → MvPolynomial (aux_sym_3063 g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ aux_sym_10858 g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : submoduleComplexDef (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : aux_sym_3628 (g₁ + r₁)}
    (hs : auxDef_12497 c s) {k N : ℕ} {Y : ℝ} (aux_sym_2778 : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (aux_sym_3628 (g + r))}
    (hS : ∀ p ∈ S, (auxDef_5027 p ∧ auxDef_12497 c p) ∧ p ∈ W ∧ D.aux_sym_3558 (D.aux_sym_251 p) = k ∧ ∃ 𝔥, aux_sym_7570 𝔥 (aux_sym_2836 s p) ∧ aux_sym_1601 𝔥 N ∧
      aux_sym_5170 (aux_sym_13 𝔥) (aux_sym_2836 s p) = μ ∧ aux_sym_10299 (aux_sym_13 𝔥) (aux_sym_2836 s p) = μ' ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔥 (aux_sym_2836 s T) → T ∈ D.aux_sym_251 p)
    (hC : aux_sym_2706 (Fintype.card (aux_sym_2727 (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → aux_sym_3628 (g + r), T 0 ∈ S ∧ complexDistDef_15 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, aux_sym_5787 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (𝔩 ⊓ aux_sym_2974 𝔲 (T 0)) (T 0)) (aux_sym_6188 T) := by
  classical
  obtain ⟨L, R, aux_sym_2682, hR⟩ := mvpoly_submodule_iff_lem (g₁ + g + (r₁ + r)) μ μ' (aux_sym_6975 (g₁ + g + (r₁ + r)) × aux_sym_6975 (g₁ + g + (r₁ + r)))
  have rk := (l.fld_315 (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.fld_172 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 aux_sym_6438 aux_sym_6135 using fun p hp => (hS p hp).2.2.2
  choose! H aux_sym_8407 aux_sym_6691 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, aux_sym_10990 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = aux_sym_13 (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (aux_sym_6691 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (aux_sym_261 (aux_sym_2836 s p))) (R i) = 0) →
      aux_sym_7570 (𝔥 p') (aux_sym_2836 s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', aux_sym_6438 p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (aux_sym_2727 (g₁ + g + (r₁ + r)) ⊕ AuxNs119 (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (aux_sym_261 T)) q = Sum.elim d (aux_sym_261 (aux_sym_2836 s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [aux_sym_2836, aux_sym_261]⟩, ⟨0, by simp [aux_sym_2836, aux_sym_261]⟩, ⟨0, by simp [aux_sym_2836, aux_sym_261]⟩,
      ⟨X (.inr (i, j)), by simp [aux_sym_2836, aux_sym_261]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (aux_sym_261 T)) (bind₁ q (R i)) = eval (Sum.elim d (aux_sym_261 (aux_sym_2836 s T))) (R i) := fun d T i => by
    simp only [eval_eq_lem_132, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_4986⟩ := complex_lem_131 cn aux_sym_6523 aux_sym_8806 δ e (aux_sym_2727 (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) aux_sym_2778) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (mvpoly_le_of_complex_lem_13 (aux_sym_2682 i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (aux_sym_6438 p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast aux_sym_8407 p hp x.1 x.2.1 x.2.2) aux_sym_2778⟩) hC
  clear hC cn aux_sym_8806 aux_sym_6523 aux_sym_2778 aux_sym_8407 ms dq aux_sym_2682 hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have aux_sym_9575 := fun t ht i => (ev _ _ i).symm.trans ((aux_sym_4986 t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (aux_sym_4986 t ht).1, aux_sym_6327, fun 𝔩 e1 e2 =>
    finrank_complex_of_submodule_lem_2 G c2 c1.1 aux_sym_4544 (U := aux_sym_5617 (𝔩 ⊓ aux_sym_2974 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← aux_sym_10046]; exact aux_sym_9575 0 z0 i
  obtain ⟨𝔨, g2, aux_sym_8244, aux_sym_10718⟩ := (l.fld_172 g₁ r₁ g r).2.2.1 _ _ _ g1
  have aux_sym_1654 := AuxNs462.finrank_eq_lem_9 l ha (hS _ hp).1.1.1
  have aux_sym_4651 := AuxNs462.finrank_eq_lem_9 l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at aux_sym_1654
  rw [(hS _ hp').2.2.1] at aux_sym_4651
  rw [((l.fld_256 g r _ _ e1).2.2.2.1 _ ((((l.fld_1691 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.aux_sym_9307 l)).2.2.1]
  refine ⟨mem_of_complex_dist_lem_3 l h e1 e2, aux_le_lem_7628 G l D g2 (hS _ hp').1.1.1 (fun T hT => aux_sym_6135 p' hp' T hT.1 (aux_sym_8244.le hT)) (aux_sym_4651.symm.trans aux_sym_1654)
    ((aux_sym_10718 Δ).2 (submodule_complex_le_lem_5 _ _ ?_))⟩
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((aux_sym_5336 _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (aux_sym_2836 0 Δ) (fun i => by
      rw [← aux_sym_10046]
      exact of_complex_lem_872 h s (R i) fun t ht => aux_sym_9575 t ht i) _ g1.2.2 aux_sym_5555
  rwa [aux_sym_3657, Submodule.smul_mem_iff _ (by simp)] at this

end aux_sym_2832.aux_sym_3964
