import Proofs.General.AuxDefs10
import Proofs.Polynomial.PolyMatrixLocalRing
set_option autoImplicit false

namespace aux_sym_7646.D
open MvPolynomial aux_sym_4033.GaloisIntermediateFieldNs3 Matrix
attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem aux_lem_30331 : AuxStruct216 → matrixDef_31 → algHomFinsetDef_13 := by
  intro o aux_sym_7758 s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I aux_sym_4032 ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := AuxNs1054.aux_decl_224 O
  have up : ∀ G : aux_sym_6570 s N K, finsetDef_425 n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), aux_decl_78 σ p = p ∧ auxDef_4469 d (C (algebraMap K Ω u) * aux_sym_6299 p.val (map (algebraMap K Ω) G)) ∧
      comapDef_7 n d a b O (C (algebraMap K Ω u) * aux_sym_6299 p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.fld_484 s N n d a b K _).1 (((o.fld_484 s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.aux_sym_3079
    have e1 : map (algebraMap K Ω) (C (u : K) * aux_sym_6299 γ.val G) = C (algebraMap K Ω u) * aux_sym_6299 (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.aux_sym_6299 s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.aux_sym_6299 s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.fld_135 s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', h_step_34343, m', q'⟩ := up F' f'
  have aux_sym_1531 : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, aux_sym_7133⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) aux_sym_1531
  have aux_sym_7933 : l ≠ 0 := ne_zero_pow aux_sym_1531.ne' (aux_sym_7133.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := AuxNs1054.aux_sym_10448 (p⁻¹ * g * p') aux_sym_7933
  refine AuxNs1054.aux_sym_216 (fun A c => aux_sym_7758 N e Ω O A c aux_sym_4032) I aux_sym_7933 aux_sym_1531.ne' aux_sym_7133 sp h_step_34343 h1 h2 ((o.fld_1115 s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.aux_sym_6299 s N Ω _).2.2.2.1 d m).2.1, (o.aux_sym_6299 s N Ω _).2.2.1, (o.aux_sym_6299 s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.aux_sym_6299 s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, aux_sym_7133, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.fld_135 s N n d a b Ω O _ m').2.2 q').1

end aux_sym_7646.D
