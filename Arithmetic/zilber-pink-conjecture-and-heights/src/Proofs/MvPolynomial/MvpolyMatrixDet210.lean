import Proofs.Polynomial.PolyMatrixDet67

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs3854
open Matrix aux_sym_6671 aux_sym_2281.B aux_sym_2281.AuxNs2912 B.aux_sym_7106 MvPolynomial
variable {D : AuxStruct54} {Γ Λ : Subgroup (aux_sym_5527 D.n)} {k j r : ℕ} {f : aux_sym_2504 D.L D.y₀ → ℂ} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {J J' : aux_sym_3583 D.n ℝ}
  {B B' : aux_sym_2504 D.L D.y₀}
variable (Γ k) in
def AuxNs54 : Submodule ℂ (aux_sym_2504 D.L D.y₀ → ℂ) where
  carrier := {f | AuxNs2025 D.L D.y₀ Γ k f}
  add_mem' := aux_sym_7784
  zero_mem' := aux_sym_6420
  smul_mem' := fun c f h => by
    have := aux_sym_2407 (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem aux_sym_1246 (l : Λ ≤ Γ) (h : AuxNs2025 D.L D.y₀ Γ k f) : AuxNs2025 D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem eval_of_mvpoly_complex_lem_6 (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    AuxNs2025 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (AuxNs54 Γ (k * j)).sum_mem fun m u => (AuxNs54 Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact prod_lem_54 _ fun i => aux_lem_16094 (h i) _
def AuxNs4034 (f : aux_sym_2504 D.L D.y₀ → ℂ) (J : aux_sym_3583 D.n ℝ) : Prop := ∀ B, AuxNs564 D.L D.y₀ J B → f B = 0
theorem aux_decl_340 (lv : F.aux_sym_3085) (l : Λ ≤ Γ) (g : Γ ≤ D.aux_sym_5807 1) (h : (Λ.subgroupOf (D.aux_sym_5807 1)).FiniteIndex) : AuxNs326 D.L D.y₀ Γ :=
  ⟨fun _ u => AuxStruct23.aux_decl_416 lv (g u), _, Set.finite_range fun q : D.aux_sym_5807 1 ⧸ Λ.subgroupOf (D.aux_sym_5807 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, AuxStruct23.aux_mem_lem_1826 lv u⟩ : D.aux_sym_5807 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.aux_sym_3085) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : aux_sym_4729.B.aux_sym_7322) (a : AuxNs326 D.L D.y₀ Γ) {ι : Type} (g : ι → aux_sym_2504 D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, AuxNs2025 D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, AuxNs4034 (g i) J) → ∀ i, AuxNs4034 (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (aux_sym_1793 D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, AuxNs4034 (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (aux_sym_4243 D Γ (fun γ u => AuxStruct23.aux_mem_lem_1826 lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : AuxStruct23.auxDef_9268)
include fr
theorem aux_sym_105 (u : AuxNs564 D.L D.y₀ J B) (v : AuxNs564 D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, AuxNs2025 D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, aux_sym_6643, aux_sym_3055, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', aux_sym_2416, aux_sym_9490, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k aux_sym_6643) (pow_ne_zero k aux_sym_2416), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k aux_sym_2416), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) aux_sym_9490).trans (a.wt _ _ (h J u.1).1 w' aux_sym_2416)).trans ((congrArg (f · * _) aux_sym_3055).trans (a.wt _ _ (h J u.1).1 w aux_sym_6643)).symm
variable (h : ∀ i, AuxNs2025 D.L D.y₀ Γ k (θ i))
include h
theorem complex_lem_371 (u : AuxNs564 D.L D.y₀ J B) {x} : x ∈ aux_decl_194 D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := aux_sym_105 fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem aux_lem_2680 (σ : ℂ ≃+* ℂ) (u : AuxNs564 D.L D.y₀ J B) (v : AuxNs564 D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' aux_decl_194 D.L D.y₀ θ {J} = aux_decl_194 D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, complex_lem_371 fr h u, complex_lem_371 fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end aux_sym_4729.AuxNs6148.AuxNs3854
