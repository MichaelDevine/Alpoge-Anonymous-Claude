import Proofs.MvPolynomial.MvpolyMatrixIdeal33
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal5
import Proofs.Matrix.MatrixIdealRingHom7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A MvPowerSeries
open aux_sym_6424 (of_ring_hom_lem_48 aux_lem_28887 det_lem_27 aux_lem_31527 aux_lem_28096 aux_decl_667 aux_lem_25977 eq_of_ring_hom_lem_222)
open aux_sym_10933 (AuxStruct224 of_ring_hom_lem_90 aux_lem_27110 of_ring_hom_lem_25 ideal_of_prime_lem_6 aux_lem_7800 aux_exists_lem_184)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p M N L L' : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {y y' z z' : aux_sym_3583 D.n ℝ} {α β : aux_sym_5046 D.n ℚ}
  {u u' v v' κ : aux_sym_5046 D.n (aux_sym_1633 p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : AuxStruct121 e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : AuxStruct224 p e.H e.μ ⊤) (T : aux_sym_6157 u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : AuxStruct77 e e.v.σ τ')
include G
include h3
variable (fn : auxDef_5492) (aux_sym_5630 : auxDef_10135) (c : M.Coprime p) {a a' b b' : AuxStruct121 e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : aux_sym_6157 u τ' ι) (T' : aux_sym_6157 u' τ' ι') (h_step_36973 : κ ∈ aux_sym_8795 D p 3)
include fn aux_sym_5630
include c T T' h_step_36973
omit h3 G fn aux_sym_5630 c T T' h_step_36973
theorem aux_lem_18350 (fn : auxDef_5492) (aux_sym_5630 : auxDef_10135) (aux_sym_7314 : auxDef_6781) (aux_sym_6886 : powerSeriesIdealRingHomDef) (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (grp : coprimeDef_27) (aux_sym_2177 : ringHomDef_84) :
    auxDef_10864 := fun D 𝒞 g aux_sym_10991 => by
  obtain ⟨c1, -, K⟩ := aux_sym_10933.aux_lem_14530 ty nat aux_sym_7426 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_2177⟩ := aux_sym_2177 D 𝒞 g aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, ⟨k', aux_sym_9236, aux_sym_4183, aux_sym_7150⟩, st⟩ aux_sym_6792 aux_sym_5078 => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace aux_sym_2177 := fun P => (aux_sym_2177 p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ aux_decl_168 (by omega) (aux_sym_10933.aux_sym_6537 e.toAuxStruct242)
  have h3 := K.hp.2
  simp only [pow_one] at aux_sym_2177
  obtain ⟨τ', G⟩ := (aux_lem_33386 h3 fn grp).1
  have bij := (aux_sym_7314.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, aux_lem_10359 aux_sym_6886 bij 𝔞.ok⟩, rfl, rfl, ⟨_, aux_sym_7058 (.inr rfl) aux_sym_5336, aux_decl_667 aux_sym_5555 e.σ.toRingHom,
    ?_⟩, ⟨_, aux_sym_7058 (.inr rfl) aux_sym_9236, aux_decl_667 aux_sym_4183 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (aux_sym_2177 P P' aux_sym_6792).2.2.2.2 _ _ aux_sym_3657
    rwa [Matrix.map_mul] at this
  · have := (aux_sym_2177 Q Q' aux_sym_5078).2.2.2.2 _ _ aux_sym_7150
    rwa [Matrix.map_mul, aux_eq_lem_4420] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, aux_sym_9440, ma', aux_sym_1615, h_step_35739, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => aux_mem_lem_249 (aux_lem_8419 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => aux_mem_lem_249 (aux_lem_8419 o.1))
  obtain ⟨b, ι, T⟩ := ring_hom_exists_of_coprime_lem h3 G (c.pow_left 2) aux_sym_9440 m
  obtain ⟨b', ι', T'⟩ := ring_hom_exists_of_coprime_lem h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, aux_sym_7167, t1⟩ := aux_eq_lem_2673 G aux_sym_6886 K T m aux_sym_1615 t
  obtain ⟨Q₂, a2, aux_sym_4350, t2⟩ := aux_eq_lem_2673 G aux_sym_6886 K T' m' h_step_35739 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := aux_sym_13 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1
  rw [aux_eq_lem_4420, ← aux_decl_370 _ (ring_hom_eq_lem_72 q N)] at t2
  have ψ' := of_ring_hom_lem_39 h3 G fn aux_sym_5630 (c.pow_left 2) T T' (aux_lem_15787 h_step_35739 (aux_lem_17792 h3 aux_sym_1615)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.aux_decl_309 K r.aux_sym_3807.1 fun φ => of_ring_hom_lem_90 s (ty φ) (of_ring_hom_lem_25 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, aux_decl_370 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.ringHomDef_149), Matrix.map_mul (f := MvPowerSeries.map e.ringHomDef_149),
    aux_lem_25977 (det_lem_27 z), aux_eq_lem_14773 q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((aux_sym_2177 P P' aux_sym_6792).1 _ _ aux_sym_7167).1 e1, ((aux_sym_2177 Q Q' aux_sym_5078).1 _ _ aux_sym_4350).1 e2, T.m.2, T'.m.2, a1 ▸ aux_lem_15787 m.1 aux_sym_1615,
    a2 ▸ aux_lem_15787 m'.1 h_step_35739, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end aux_sym_6671.aux_sym_4504.Y
