import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly48
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs812.W
open MvPolynomial IntermediateField Set AuxNs2186.AuxNs2926
open aux_sym_9017 (ht)
open aux_sym_10583 (aux_sym_9734)
open AuxNs2186.W (aux_sym_5701 E)
theorem aux_lem_27676 {b c : ℕ → ℕ} {p q s a : ℕ} (aux_sym_3044 : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    aux_sym_5701 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : aux_sym_5701 7 (0 + 1 + 1 + 1) s a := e ▸ aux_sym_5701.add (aux_sym_5701.add aux_sym_5701.aux_decl_256 aux_sym_5701.aux_decl_256) (aux_sym_5701.mul (aux_sym_5701.aux_decl_289 aux_sym_5701.aux_decl_256) (aux_sym_5701.pow aux_sym_5701.aux_decl_256 aux_sym_5701.aux_decl_256))
  exact aux_sym_5701.aux_decl_289 (aux_sym_5701.mul (aux_sym_5701.mono (aux_sym_5701.aux_decl_289 h) (by omega)) (aux_sym_5701.aux_sym_387 (cc _) (aux_sym_5701.aux_sym_387 (aux_sym_3044 _) (aux_sym_5701.mono h (by omega)))))
theorem aux_decl_19 (aux_sym_9431 : AuxNs2186.W.auxDef_9964) (con : AuxNs2186.W.auxDef_7877) (aux_sym_9531 : AuxNs2186.auxDef_4192) (aux_sym_5103 : AuxNs2186.auxDef_3111) (aux_sym_8190 : AuxNs2186.mvpolySumDef_29) (lie : AuxNs2186.auxDef_7607) (aux_sym_5818 : AuxNs2186.auxDef_7142) (aux_sym_9785 : AuxNs2186.mvpolyAlgHomCoeffDef_2) : AuxNs2186.W.aux_sym_5197 := by
  obtain ⟨c₁, k₁, aux_sym_9431⟩ := aux_sym_9431
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => aux_sym_5701.mono (aux_lem_27676 k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, aux_sym_5436, aux_sym_7479, hh, int⟩ := aux_sym_9531 k K (Fin M) x
  have tb := aux_decl_210 aux_sym_5436 top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (aux_sym_400 tb top aux_sym_7479 hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, aux_sym_10849, hN⟩ := aux_sym_5103 k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => le_of_coeff_lem fun α => (mvpoly_coeff_le_lem_45 _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => aux_sym_9017.aux_le_lem_7029 x O _).trans_eq (by simp)
  replace aux_sym_10849 : N.totalDegree ≤ f s := aux_sym_10849.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using aux_sym_9431 (f s) k _ _ _ N cd aux_sym_10849
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => aux_sym_329 (Sc δ)
  have h_step_42882 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    aux_sym_5436.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), aux_sym_3505 k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      aux_sym_3505 k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, aux_sym_8653⟩ := aux_sym_187 (hU i).2
    rw [← hμ] at aux_sym_8653
    obtain ⟨δ, dg⟩ := (aux_sym_9785 k K fg _ ac ne _ y tb _).2.1 (aux_sym_2100 (hU i).1)
    rw [← aux_sym_8653] at dg ⊢
    obtain ⟨δ', le, h⟩ := aux_sym_168 h_step_42882 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans aux_sym_10849)⟩, r), aux_sym_307 h_step_42882 hN (im δ').le
      (fun x x' => aux_sym_8190 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, aux_sym_9412, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, aux_sym_9412, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact aux_sym_9412.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, aux_sym_9412, g, fun J => ?_⟩
  obtain ⟨φ, aux_sym_5027, h⟩ := hg J
  refine ⟨φ, aux_sym_5027, fun O b pd => ?_⟩
  have aux_sym_3417 := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O aux_sym_3417
  rwa [eq_of_mvpoly_lem_125 aux_sym_5818, eq_of_mvpoly_lem_125 aux_sym_5818, aux_eq_lem_12581, aux_eq_lem_12581, ← hh O aux_sym_3417.1] at this
end AuxNs2186.AuxNs812.W
