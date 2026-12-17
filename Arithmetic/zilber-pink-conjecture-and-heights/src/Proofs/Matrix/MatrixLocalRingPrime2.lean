import Proofs.Matrix.MatrixIdealLocalRingMem
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealLocalRing15
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
open aux_sym_7836 (aux_sym_3395)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L M N N' d : ℕ} {r : aux_sym_7723 e.toLoc} {𝔞 : aux_sym_7833 r N}
  {P P' Q Q' : aux_sym_3628 e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : aux_sym_5046 e.s.N A}
theorem aux_lem_15568 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aut : aux_sym_5566.localRingSubringFinsetDef) : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxNs2621 := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( (k.aux_decl_400 ((aux_lt_lem_309 aut).aux_decl_400 (aux_lt_lem_309 aux_sym_5566.aux_lem_31256))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := aux_sym_7252 (e := e) κ.aux_sym_7314 l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.aux_sym_1573 κ.aux_sym_5994).aux_sym_105
  have w := u _ o
  have w' := u ℂ (aux_sym_7252 κ.aux_sym_7314 l j fun _ => trivial)
  rw [(v _ ⊤ (aux_sym_7252 κ.aux_sym_7314 l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (aux_sym_7252 κ.aux_sym_7314 l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (aux_lem_28096 (Λ := ⊤)).1
  have q : ∀ {δ : aux_sym_5046 e.s.N ℤ} {k k₀ : aux_sym_5046 e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (of_ring_hom_lem_48 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, mem_of_ring_hom_subring_lem j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (mem_of_ring_hom_subring_lem j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact aux_eq_lem_12856 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace AuxStruct224
variable (κ : AuxStruct224 e)
include κ
variable (aux_sym_6857 : localRingRingHomDef e)
include aux_sym_6857
end AuxStruct224
theorem aux_eq_lem_1043 (κ : AuxStruct224 e) (aux_sym_847 : auxDef_7228 (rfl : auxDef_715 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (s : 𝔞.AuxStruct23 P Q) {g} (u : g ∈ aux_sym_5566.G e.H ⊤ ⊤) :
    ∃ 𝔟 : aux_sym_7833 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AuxStruct23 (P.aux_sym_53 g) (Q.aux_sym_53 g) := by
  have w : ∀ h G, e.aux_sym_7879 ⊤ 𝔞.b h G → e.aux_sym_7879 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (aux_eq_lem_9641 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, aux_sym_2504 P h 𝔞.b → aux_sym_2504 (P.aux_sym_53 g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (aux_sym_847.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (aux_eq_lem_9641 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, aux_sym_8244, aux_sym_10718, z, k, z', k', aux_sym_1654, aux_sym_4651, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', aux_lem_30535 t g, aux_lem_30535 t' g, g1, g2, aux_sym_8244, aux_sym_10718, z, k, z', k', aux_sym_1654, aux_sym_4651, ⟨T.1, aux_lem_12185 T.2 g⟩,
    ⟨T'.1, (aux_eq_lem_9641 κ u N).symm ▸ aux_lem_12185 T'.2 g⟩, l⟩
end aux_sym_6671.aux_sym_4504.X
