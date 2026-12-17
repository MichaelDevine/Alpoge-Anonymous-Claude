import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
namespace aux_sym_122
open aux_sym_9078.F

theorem of_complex_lem_625 (p2 : aux_sym_3199) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (aux_sym_1403 : AuxNs400 X θ 𝒯)
    {𝒞 : Set (Set A)} (w : aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have aux_sym_4220 : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨aux_sym_4220 a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v aux_sym_6589 nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 aux_sym_1403).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (aux_sym_6589 ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem aux_sym_8219 (p2 : aux_sym_3199) (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (alg : auxDef_9491) : G.iUnionDef_9 := by
  classical
  intro D M κ _ θ 𝒯 m0 aux_sym_9946 b
  have aux_sym_8367 := fun U y o => (alg D M κ θ 𝒯 m0 aux_sym_9946 b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact aux_sym_8367 U y o, fun W w => ?_⟩, fun W 𝒞 w => of_complex_lem_625 p2 b.model w⟩
  have aux_sym_4220 : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.aux_sym_5787 U y ∧ W ⊆ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) ∧ D.aux_sym_5355 U y = m :=
    ⟨_, ⊤, y₁, ⟨aux_sym_4220 h₁, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩, fun v h => subset_of_subgroup_lem_4 _ _ ⟨aux_sym_4220 h, L.aux_lem_29828⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.aux_sym_5807 M, ∀ x ∈ D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y', ∃ V ≤ U, D.aux_sym_5787 V x ∧
      D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y' = D.aux_sym_179 V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := aux_sym_79 lv aux_sym_6849 (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.aux_lem_24833 ((aux_sym_5791 D U y o).1 x hx.1).1 ((aux_sym_5791 D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← aux_eq_lem_15017 hx.1.2, ← aux_eq_lem_15017 hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.aux_eq_lem_7561.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.aux_eq_lem_7561.le a.2).1⟩, a.1, (L.aux_eq_lem_7561.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := of_complex_lem_625 p2 b.model w ((Set.to_countable
    {γ ∈ D.aux_sym_5807 M | (D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y').Nonempty}).image
      fun γ => aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y ∩ aux_sym_47 γ '' D.aux_sym_179 U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (aux_sym_8367 V x a).1) fun v aux_sym_6589 => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s aux_sym_6589
    obtain ⟨δ', a', x', hx', f⟩ := s' aux_sym_6589
    have m : x ∈ D.aux_sym_179 U y ∩ aux_sym_47 (δ⁻¹ * δ') '' D.aux_sym_179 U' y' :=
      ⟨hx, x', hx', by rw [aux_sym_10662, ← f, ← aux_sym_10662, inv_mul_cancel, aux_sym_324]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨h_step_8300, em⟩ := (aux_sym_5791 D U y o).1 x hx.1
  simp only [d] at c
  have q := ((aux_sym_5791 D V x a).2.1 U h_step_8300 fun v h => ⟨h.1, aux_sym_7129 le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [aux_eq_lem_15017 hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, aux_sym_6589, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset aux_sym_6589).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (aux_sym_10662 _ _ _).symm⟩
end aux_sym_122

end aux_sym_6671
