import Proofs.NumberField.NumberFieldFinrankLinearMap
import Proofs.NumberField.NumberFieldMvpolyPolyLe2
set_option autoImplicit false

open AuxNs2092.K AuxNs4304 AuxNs4304.AuxNs108 in
theorem aux_sym_3085.P.aux_sym_3605 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (tr : AuxNs4304.numberFieldDef_16) (add : AuxNs4304.AuxNs108.matrixAlgHomComplexDef) (clear : AuxNs4304.AuxNs108.auxDef_132)
    (least : AuxNs4304.AuxNs108.mvpolyFinrankOptionDef) (monic : AuxNs4304.AuxNs108.numberFieldFinrankExpDef_8) : aux_sym_3085.auxDef_5469 := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, aux_sym_10513, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : aux_decl_185 M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold aux_decl_185
    rw [show aux_sym_5846 (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at aux_sym_10513
  obtain ⟨d, d0, hd⟩ := aux_sym_3085.P.NumberFieldMvpolyNs38.aux_sym_713 x hx (clear L _ x).1
  obtain ⟨m, m0, hm, aux_sym_3558⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, aux_sym_6936, h_step_43384, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : aux_sym_3085.Q)) m z.aux_sym_5808 (aux_sym_3085.P.NumberFieldMvpolyNs38.rep _ d0 aux_sym_10513)
    fun b => ⟨(hd b).1.map (algebraMap L aux_sym_3085.Q).toIntAlgHom, fun e => aux_sym_3558 b fun e' => e (congrArg Subtype.val e')⟩
  choose v aux_sym_8367 aux_sym_6589 ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => aux_sym_3085.P.NumberFieldMvpolyNs38.aux_sym_713 (v i) (aux_sym_6589 i) (clear L _ (v i)).1
  have e : ∀ i, aux_sym_282 (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : aux_sym_3085.Q)) * aux_sym_282 (v i) := fun i =>
    aux_sym_3085.P.NumberFieldMvpolyNs38.rel (algebraMap L aux_sym_3085.Q) (c i) (v i) _
  have s := fun i => aux_sym_3085.P.NumberFieldMvpolyNs38.aux_decl_321 (d := MvPolynomial.C (c i : aux_sym_3085.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (aux_sym_8367 i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (aux_sym_6119 (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (aux_sym_3085.P.NumberFieldMvpolyNs38.aux_sym_121 (G := G) le_rfl).trans (aux_sym_7488.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (aux_sym_7488.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize aux_sym_3085.aux_sym_8248 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, aux_sym_3085.P.NumberFieldMvpolyNs38.aux_lem_29 Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, aux_sym_6936, fun t a => (isIntegral_natCast n).mul (h_step_43384 t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => aux_sym_3085.P.NumberFieldMvpolyNs38.aux_decl_3 n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).aux_sym_545, aux_sym_3085.P.NumberFieldMvpolyNs38.aux_sym_3308 _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, aux_sym_3085.P.NumberFieldMvpolyNs38.aux_sym_3308 _ h3⟩
  · have := aux_sym_3085.P.NumberFieldMvpolyNs38.aux_sym_196 (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
