import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq6
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom12
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]
theorem aux_lem_18269 (w : auxDef_6781) (el : aux_sym_8539) (aux_sym_8905 : ringHomCoprimeDef_2) (hc : ringHomDef_148) (aux_sym_4243 : ringHomDef_26) (aux_sym_4369 : auxDef_4890) : laurentRingHomDef_4 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 aux_sym_8905 <| aux_lem_13796 hc <| aux_lem_13796 aux_sym_4243 <| aux_lem_13796 aux_sym_4369 <|
    of_prime_lem_150 fun D 𝒞 p _ e _ h3 _ aux_sym_4369 _ aux_sym_4243 _ hc _ aux_sym_8905 N k M aux_sym_3979 a m U φ I _ _ n a' κ V π x' g ⟨m', h_step_36973, hm, aux_sym_4870, F⟩ O K _ _ _ ρ z pa aux_sym_6786 ke aux_sym_6129 => by
  have aux_sym_4537 : (aux_sym_6695 p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ aux_sym_6786
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, aux_sym_9412, h_step_30976⟩ := ring_hom_iff_of_laurent_lem pa aux_sym_4537 ke
  have aux_sym_5312 := aux_sym_8840 w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (aux_sym_9412.comp (injective_of_ring_hom_lem_12 (of_ring_hom_lem_176 aux_sym_5312.2.2.1 aux_sym_4537.ne_top _) aux_sym_5312.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero aux_decl_168).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := aux_sym_4243 M aux_sym_3979 a m a' m' N κ V _ x' _ F
  have aux_sym_8905 := aux_sym_8905 _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((aux_sym_8905.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.fld_1150.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ aux_sym_444 Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, aux_eq_lem_1647 o u])
  obtain ⟨T, hT, t⟩ := ((hc M aux_sym_3979 a m a' m' N κ).2 Q _ _ _ _ ((aux_sym_8905.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (h_step_30976 _).2 ⟨_, aux_sym_6129 r, rfl⟩
  obtain ⟨b, aux_sym_9404, c, aux_sym_9701, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.fld_1150.aux_sym_8474 _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = aux_sym_6886 K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (h_step_30976 _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (aux_sym_9412 (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (aux_lem_14609 (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective aux_sym_6786
  obtain ⟨ζ₁, ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := el p _ _ O η aux_decl_168 ⟨c.aux_sym_6746, c.aux_sym_7045⟩ (aux_sym_4369 M aux_sym_3979 c aux_sym_9701 M aux_sym_3979 a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, aux_lem_5485⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have aux_sym_9003 : AuxNs6498.aux_sym_3395 (1 : aux_sym_5527 D.n).1 = 1 := aux_sym_1308
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b aux_sym_9404 c aux_sym_9701 1 (one_mem _) η g₁ η' g₂ o₁ (aux_sym_9003 ▸ o₂) O z ζ₁ pa.2 aux_sym_619
  rw [aux_sym_9003, aux_eq_lem_7028, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨aux_sym_9404, h_step_36973, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (aux_lem_31527 (of_ring_hom_lem_48 (aux_lem_31527 (aux_decl_274 (aux_lem_7767 o₂).1) (aux_lem_28887 (aux_decl_274 (aux_lem_7767 o₁).1))) _) (of_ring_hom_lem_48 (aux_decl_274 aux_sym_4870) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun aux_sym_7014 (η' r)).symm))
end aux_sym_6671.aux_sym_6390
