import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem3
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNonempty
import Proofs.IntermediateField.IntermediateFieldMod7
import Proofs.MvPolynomial.MvpolyIdealAlgHom2
set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.B
open MvPolynomial aux_sym_4033 aux_sym_9099
theorem aux_sym_9099.aux_sym_3533 {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (aux_sym_123 N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : AuxNs4021 π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : auxDef_11916 O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ auxDef_11916 V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, aux_sym_10690 hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact aux_lem_166 ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem aux_lem_23734 : AlgHomStruct → auxDef_10629 → algHomDef_204 → AuxNs4333 → idealComapDef_6 → ringHomDef_183 → numberFieldIdealRingHomDef_2 := by
  intro o aux_sym_8265 _ ge aux_sym_9835 tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β aux_sym_1573 aux_sym_8178 f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((aux_sym_303 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((aux_sym_303 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.aux_sym_10284.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (aux_sym_9099.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (aux_sym_9099.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have aux_sym_6589 : v ∉ S := fun m => (o.aux_sym_10284.2 K).2 S v m ((aux_sym_303 _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, aux_sym_10448, h_step_3795, one, fx, t, hz⟩ := aux_sym_860 o.move o.fld_939 o.aux_sym_8186 (fun _ _ a => aux_sym_8725.aux_sym_5205 a) aux_sym_1573 aux_sym_6589 f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', aux_sym_8008, -, one', fx', t', hz'⟩ := aux_sym_860 o.move o.fld_939 o.aux_sym_8186 (fun _ _ a => aux_sym_8725.aux_sym_5205 a) aux_sym_8178 aux_sym_6589 f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at aux_sym_10448 aux_sym_8008
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, aux_sym_9569, fin⟩ := aux_decl_209 t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have aux_sym_3308 : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.aux_sym_10284.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (aux_sym_7164 v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (aux_sym_7164 w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := aux_decl_44 o.sat o.field o.closure o.aux_sym_8186 hj O m aux_sym_10448 one ty hz
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_44 o.sat o.field o.closure o.aux_sym_8186 hj O m' aux_sym_8008 one' ty' hz'
  obtain ⟨aux_sym_7125, h_step_20446⟩ := aux_sym_9099.aux_decl_425 o.gen o.field (aux_lem_12111 o.toAuxStruct3 o.toAuxStruct32 o.fld_2260) (aux_lem_16985 o.toAuxStruct3 o.toAuxStruct32) aux_sym_8265 m h_step_3795 (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y aux_sym_3308 ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' aux_sym_3308 ir aux_sym_8407 aux_sym_6691 aux_sym_5404
  obtain rfl := aux_sym_9835 N n d L F _ π _ y aux_sym_3308 ir a1 a2 a3 d _ y' V V' aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_7125 h_step_20446 g g'
  obtain ⟨aux_sym_6617, iA⟩ := aux_sym_9099.aux_sym_3533 ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, aux_sym_6562⟩ := aux_sym_9099.aux_sym_3533 ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (aux_sym_10745 iA aux_sym_6562) aux_sym_9569
    ((aux_sym_303 V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact aux_sym_6617 _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end aux_sym_7646.B
