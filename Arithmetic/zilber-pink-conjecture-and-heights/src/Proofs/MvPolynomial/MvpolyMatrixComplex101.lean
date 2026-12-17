import Proofs.MvPolynomial.MvpolyMatrixSubmodule76

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161.H
export aux_sym_6671.aux_sym_7303 (aux_sym_1830 AuxNs173 finrankSubmoduleComplexDef_6 AuxNs188 aux_sym_10453 auxDef_3761 auxDef_502 traceSubmoduleDef auxDef_388 submoduleRingHomComplexDef_3 aux_sym_9070 AuxNs223 AuxNs2654 complexDef_293 auxDef_12252 auxDef_8730 auxDef_6616 AuxStruct302 auxDef_1129 detDef_6 auxDef_12462 linIndepComplexDef_14)
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
variable {D : AuxStruct54} {κ κ' : Type} {β β' : ℝ}
theorem of_complex_lem_276 {x : κ → ℂ} {x' : κ' → ℂ} (h : AuxNs173 β x) (l : β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j) : AuxNs173 β' x' :=
  ⟨n, h.2.imp fun _ a => ⟨a.1, fun i => (e i).elim fun j q => q ▸ aux_sym_7303.P.mono (a.2 j) l⟩⟩
theorem aux_sym_1754 : auxDef_12462 → auxDef_1129 → linIndepComplexDef_14 := fun aux_sym_10957 aux_sym_6920 D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨aux_sym_6643, aux_sym_5940⟩, h1⟩ := aux_sym_10957 D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := aux_sym_6920 η aux_sym_5940 D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : aux_sym_5800 fun W => W + (W + W ^ n ^ 2) ^ c₂ := by pb
  obtain ⟨a₂, p2⟩ : aux_sym_5800 fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, aux_sym_6643, fun D ι X t s hn b E M w B m0 aux_sym_9946 ⟨k, hk⟩ => ?_⟩
  have aux_sym_5336 : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k aux_sym_6643
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have aux_sym_1323 := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 aux_sym_9946
  obtain ⟨r, z, w', v, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := h2 D ι X t s hn b E _ _ _ w _ F (aux_sym_5190 m0 aux_sym_9946) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, aux_sym_7014, ⟨fun i => aux_iff_lem_1079.1 (aux_sym_619.1 i), fun f h => aux_sym_619.2 f (aux_iff_lem_1079.2 h)⟩, aux_sym_2634.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), aux_sym_6603, fun l y u e x v0 z0 =>
      of_complex_lem_276 (h_step_14060 l y (aux_lem_30871 u (by omega)) e (aux_lem_29261 x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this

end aux_sym_6671.aux_sym_6529.AuxNs5161.H
