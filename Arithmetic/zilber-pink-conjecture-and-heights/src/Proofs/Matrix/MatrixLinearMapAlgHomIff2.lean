import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : aux_sym_9930 D'.n D.n ℚ} {U : aux_sym_5898 D.n}

theorem aux_iff_lem_1654 {G : aux_sym_5898 E.n} (g : AuxStruct114 e U α G) {x : aux_sym_3583 D.n aux_sym_7833} {x' : aux_sym_3583 D'.n aux_sym_7833} :
    aux_sym_297 e x x' ∈ aux_sym_10903 G ↔ x ∈ aux_sym_10903 U ∧ x' = aux_sym_7848 α *ᵥ x := by
  have k : ∀ φ : aux_sym_7833 →ₗ[ℚ] ℚ, φ ∘ aux_sym_297 e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (aux_sym_7848 α *ᵥ x) := fun φ => by
    rw [aux_lem_28665, g, eq_of_linear_map_lem_49]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(aux_lem_16450.1 b).1, (aux_lem_16450.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, aux_decl_321 fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem aux_sym_38 (m0 : aux_sym_67) (aux_sym_1771 : aux_sym_9258) (hx : auxDef_3783) (aux_sym_2096 : auxDef_9101) : finrankDef_25 := by
  rintro D D' T T' σ U α y y' u y₁ h_step_11537 v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_sym_2096 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ h_step_11537 v m').1
  have mp := (i σ _ _ fun N => aux_sym_3452 e (u N) (v N)).2 ⟨y, y', u, y₁, h_step_11537, v, m, m', rfl, rfl, fun _ _ => aux_sym_6933⟩
  obtain ⟨G', t, c, f, -, k⟩ := aux_sym_1771 E P σ _ _ _ G co mp (((aux_sym_8244 U α G g).2.2 y y₁).2 r)
  rw [aux_iff_lem_713 (P.wf _ _ _ _ mp).2.2.2.1, aux_eq_lem_7893] at c
  have c' := (aux_decl_16 (g' := aux_sym_3452 e (aux_sym_41 u') (aux_sym_41 v')) (by rw [aux_eq_lem_13952, w.i, w'.i, aux_eq_lem_6714]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (aux_iff_lem_1497.2 a)
    rw [show aux_sym_4055 (aux_sym_297 e 0 x) = aux_sym_297 e (aux_sym_4055 0) (aux_sym_4055 x) from aux_lem_28665 (algebraMap ℚ aux_sym_7833), aux_eq_lem_9546, map_zero, mulVec_zero, aux_iff_lem_1654 g,
      mulVec_zero] at this
    exact aux_lem_30062 (by rw [← w'.aux_sym_1850 (aux_sym_4055 x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ aux_sym_10903 U, aux_sym_41 u *ᵥ z ∈ aux_sym_10903 U' ∧ aux_sym_41 v *ᵥ aux_sym_7848 α *ᵥ z = aux_sym_7848 β *ᵥ aux_sym_41 u *ᵥ z := fun z a => by
    rw [← aux_iff_lem_1654 g', ← aux_eq_lem_9546]; exact c _ ((aux_iff_lem_1654 g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((aux_sym_8244 U' β G' g').2.2 _ _).1 t, (aux_iff_lem_713 w.c).2 fun z a => (s z a).1,
    (aux_sym_8244 U' β G' g').1.symm.trans (f.trans (aux_sym_8244 U α G g).1), (aux_iff_lem_1450 w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (aux_sym_297 e x (y₁ + aux_sym_4062 α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [aux_lem_4899, add_sub_cancel_left]; exact ((aux_sym_8244 U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := aux_eq_lem_12433 e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := aux_sym_6724 (aux_sym_6933 (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at n'
  have b' := b.2
  rw [aux_lem_4899, (aux_sym_8244 U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact aux_lem_6387 (w := fun N => aux_sym_3452 e (u N) (v N)) i p aux_sym_6933 ⟨_, n', q'⟩

end aux_sym_6671.aux_sym_2902.AuxStruct26
