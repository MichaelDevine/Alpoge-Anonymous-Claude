import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.Ideal.IdealSubringPrimeEq
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyPolyMatrixEq97

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685.AuxNs3119
open aux_sym_6671 Matrix aux_sym_4729.K aux_sym_4729.AuxNs4961 IntermediateField
open Z.AuxNs3119 (aux_sym_283 aux_sym_2030 aux_decl_233 aux_sym_297 aux_decl_247)
open Module (finrank)
theorem aux_lem_9965 : finrankComplexCardDef_2 := fun κ κ' _ _ R G p q k η B n n' g h c s => aux_eq_lem_6854 (j := 1) (k := 2) ▸ AuxNs366.aux_decl_372 κ κ' _ p q k η (aux_sym_7269 B) (aux_sym_151 n) (aux_sym_151 n') s
  ((AuxNs366.aux_lem_6471 (κ → ℂ) (κ' → ℂ) R B (by simpa [aux_decl_368, AuxNs165.ι] using n) (by simpa [aux_decl_368, AuxNs165.ι] using n') _ g () p q h).2 c).1
theorem aux_decl_271 {R r r' : ℕ} (B : aux_sym_6058 R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : aux_sym_7604 R G) (j) :
    aux_sym_7604 (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_4813 B) r' 0 := ⟨h'⟩
  have := aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g
  exact aux_lem_3209 B
theorem aux_lem_27819 : auxDef_4532 := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, aux_sym_3939, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  have aux_sym_9322 : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', aux_sym_8407, aux_sym_5404, aux_sym_6691, h1, t, t0, aux_sym_9087⟩ := aux_lem_9965 _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (aux_sym_7269 B) (aux_sym_151 (by simpa)) (aux_sym_151 (by simpa)) (aux_decl_271 B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (aux_sym_4062 α *ᵥ aux_sym_47 γ y + z) i /
      C'.θ 3 (aux_sym_4062 α *ᵥ aux_sym_47 γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, aux_sym_3389, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (aux_sym_283 ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (aux_decl_233 ⟨b, aux_sym_3389, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [aux_eq_lem_6854] at aux_sym_5404 aux_sym_9087
  replace aux_sym_9087 := fun i => (mul_assoc t (C'.θ 3 (aux_sym_4062 α *ᵥ y + z) j)⁻¹ (C'.θ 3 (aux_sym_4062 α *ᵥ y + z) i)).symm ▸ aux_sym_9087 (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans aux_sym_8407, aux_sym_5404.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (aux_sym_255 B le_rfl (aux_sym_151 aux_sym_9322)))))), ⟨mem y hy, aux_sym_6691, aux_sym_8407 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(aux_sym_9087 i).1, (aux_sym_9087 i).2.1, fun σ => ((aux_sym_9087 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_8047 (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (aux_sym_9087 i).1 (aux_sym_9087 l).1
theorem aux_lem_24648 (aux_sym_407 : auxDef_9569) : auxDef_11457 := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((aux_sym_407 Unit _ (A 1 R) (fun u => ∃ v, complexDef_366 D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (aux_sym_7269 B) (P.aux_sym_105 (aux_sym_7269 B) (k := 0)) (aux_sym_151 (by simpa)) (by
    generalize complexDef_366 D.X (C.θ 3) (C.θ 3) = G at g
    have : aux_sym_2733 (aux_sym_4813 B) (C.r 3) 0 := ⟨r⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).comp
    exact aux_lem_3209 B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, complexDef_366 D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | AuxNs30 (A 9 (A 1 R)) f}, fun P h => AuxNs924.aux_sym_2248 h.2 (aux_eq_lem_6854.trans_le (aux_le_lem_8047 (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, aux_sym_2962.K.aux_eq_lem_10476 a, b x m, mul_zero])
    exact ⟨x, m, aux_decl_233 q e⟩
  · obtain ⟨s, s0, q⟩ := aux_sym_2030 n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end aux_sym_4729.AuxNs4685.AuxNs3119
