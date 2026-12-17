import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero13
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyPolyMatrix82
import Proofs.MvPolynomial.MvpolyMatrixSubgroup25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs2161
open aux_sym_6671 Matrix MvPolynomial aux_sym_4729.K
open aux_sym_9078 (aux_sym_5591)
open aux_sym_6529.AuxNs5161 (aux_iff_lem_1079 aux_sym_5190)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem aux_sym_624 (g : AuxStruct114 F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (AuxNs4961.up h l).trans (g.le R)
theorem complex_ne_zero_lem_61 {α : Type} [AuxNs165 ℂ α] (l : 1 ≤ R) (i) : aux_sym_7604 R fun x : α => AuxNs165.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := auxDef_12410) (P.co (P.aux_lem_13574 l) i) (P.aux_sym_2745 (b := (0 : ℂ)) fun _ => AuxNs924.aux_sym_738 l) w' x' w x (P.aux_lem_7241 e) z)
theorem of_complex_lem_681 (B : aux_sym_6058 R) {x : σ → ℂ} {y : τ → ℂ} (h : aux_sym_1633 R x) (h' : aux_sym_1633 R y) : aux_sym_1633 (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨aux_sym_3129, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 aux_sym_3129
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact aux_lem_7231 (AuxNs924.aux_lem_24486 (h _) (h' _) (P.aux_sym_105 B)) (AuxNs924.aux_le_lem_5047 B)⟩
theorem of_matrix_lem_288 {n m : ℕ} (B : aux_sym_6058 R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : AuxNs4330 R α) (h : auxDef_6426 ℝ R y) (h' : auxDef_6426 ℝ R z) :
    auxDef_6426 ℝ (A 1 (A 1 (A 1 R))) (aux_sym_4062 α *ᵥ y + z) := fun i => by
  have u : aux_sym_1701 (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := aux_lem_7231 (AuxNs924.sum_mem_of_card_lem_2 ((Finset.card_fin n).le.trans (AuxNs4961.aux_sym_151 l)) fun k _ =>
    aux_lem_7231 (AuxNs924.aux_lem_24486 (P.aux_sym_2284 (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.aux_sym_105 B)) (AuxNs924.aux_le_lem_5047 B)) (AuxNs924.aux_le_lem_5047 (AuxNs4961.aux_sym_7269 B))
  have v : aux_sym_1701 (A 1 (A 1 R)) (z i.1) := aux_lem_7231 (h' i) (AuxNs4961.aux_sym_151 (AuxNs4961.aux_sym_151 le_rfl))
  exact aux_lem_7231 (AuxNs924.aux_lem_16060 u v (P.aux_sym_105 (AuxNs4961.aux_sym_7269 (AuxNs4961.aux_sym_7269 B)))) (AuxNs924.aux_le_lem_5047 (AuxNs4961.aux_sym_7269 (AuxNs4961.aux_sym_7269 B)))
section
variable [Fintype σ] [Fintype τ]
theorem aux_sym_1897 : aux_decl_368 ℂ (σ → ℂ) = Fintype.card σ := by
  unfold aux_decl_368
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem aux_sym_8313 : aux_decl_368 ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold aux_decl_368
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem complex_ne_zero_of_card_lem (B : aux_sym_6058 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : aux_sym_7604 R C) (z : aux_sym_7604 R Z) :
    aux_sym_7604 (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := aux_sym_8313.le.trans l
  have aux_sym_1323 : aux_sym_7951 ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.aux_lem_13574 (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.aux_sym_105 B) (Sum.inl i)
  have aux_sym_1492 : aux_sym_7951 ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), AuxNs924.aux_sym_2248 (AuxNs924.aux_lem_8308 n (AuxNs924.aux_sym_10128 (P.aux_sym_105 B) _) (AuxNs924.aux_sym_10128 (P.aux_sym_105 B) _)
      (P.aux_sym_105 B)) (AuxNs924.aux_le_lem_5047 B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := aux_lem_31347 (P.aux_lem_12417 n (aux_sym_1897.le.trans ((Nat.le_add_right _ _).trans l)) (P.aux_sym_105 B) aux_sym_1323 c) (AuxNs4961.aux_sym_151 (j := 1) (AuxNs924.aux_le_lem_5047 B))
  have d2 := aux_lem_31347 (P.aux_lem_12417 (AuxNs4961.aux_sym_151 n) (AuxNs4961.aux_sym_151 (aux_sym_1897.le.trans l')) (P.aux_sym_105 (AuxNs4961.aux_sym_7269 B)) aux_sym_1492 (aux_lem_31347 z (AuxNs4961.aux_sym_151 le_rfl))) (AuxNs924.aux_le_lem_5047 (AuxNs4961.aux_sym_7269 B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => complex_ne_zero_lem_61 (α := (σ → ℂ) × (τ → ℂ)) (P.aux_sym_105 (AuxNs4961.aux_sym_7269 (AuxNs4961.aux_sym_7269 B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem aux_decl_194 (aux_sym_2072 : matrixComplexCompactDef) (aux_sym_3459 : matrixComplexCardDef) (F : ℕ → ℕ) (g : AuxStruct114 F) : auxDef_10560 F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, aux_sym_6643, aux_sym_1305, -, full⟩ := bs
  have aux_sym_9577 : aux_sym_6058 B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := aux_lem_5725 (aux_sym_5190 (D := D) l.1 l.2.1) (aux_sym_624 g (AuxNs4961.aux_sym_9569 (j := 1) aux_sym_9577 (AuxNs4961.aux_sym_151 l.2.2) (AuxNs4961.aux_sym_9569 (j := 0) aux_sym_9577 (AuxNs4961.aux_sym_151 n1) (AuxNs4961.aux_sym_2745 aux_sym_9577 (by decide)))))
  have u := aux_sym_10656 g
  have aux_sym_8753 : B ≤ F (F B) := (u _).trans (u _)
  have h_step_45198 : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have aux_sym_7296 : aux_sym_6058 (F (F B)) := le_trans aux_sym_9577 aux_sym_8753
  have e1 : W.aux_decl_190 D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans aux_sym_8753))
  have e2 : w ≤ F (F B) := le_trans (by omega) aux_sym_8753
  have aux_sym_5663 : F (F B) * (w + 1) ^ W.aux_decl_190 D * (W.aux_decl_190 D + 1) ^ W.aux_decl_190 D ≤ A (3 + 1) (F (F B)) :=
    AuxNs4961.aux_sym_255 aux_sym_7296 (AuxNs4961.aux_sym_255 (j := 2) aux_sym_7296 (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_9569 (j := 1) aux_sym_7296 (AuxNs4961.ad (j := 0) aux_sym_7296 (AuxNs4961.aux_sym_151 e2) (AuxNs4961.aux_sym_2745 aux_sym_7296 (by decide))) (AuxNs4961.aux_sym_151 e1)))
      (AuxNs4961.aux_sym_9569 (j := 2) aux_sym_7296 (AuxNs4961.ad (j := 1) aux_sym_7296 (AuxNs4961.aux_sym_151 e1) (AuxNs4961.aux_sym_2745 aux_sym_7296 (by decide))) (AuxNs4961.aux_sym_151 e1))
  have Z := aux_lem_31347 (aux_sym_3459 D (D.aux_sym_5807 M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | aux_sym_1951 D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans aux_sym_7296 ((u _).trans h_step_45198)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (aux_sym_8753.trans ((u _).trans h_step_45198))))
    ((aux_sym_624 g aux_sym_5663).trans h_step_45198) le_rfl (fun i => aux_iff_lem_1079.2 (aux_sym_1305 i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (aux_sym_2072 D M w (Fin r) θ l.1 l.2.1 aux_sym_6643 ⟨aux_sym_1305, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (aux_sym_8753.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.aux_sym_4091 (F (F (F B))) (hB.le.trans (aux_sym_8753.trans (u _))) _ _
      (aux_sym_624 g (AuxNs4961.aux_sym_255 aux_sym_7296 (AuxNs4961.aux_sym_151 e2) (hj.trans aux_sym_5663))) f (aux_lem_5725 L ((u _).trans (u _))) sf h) ((aux_sym_624 g le_rfl).trans (aux_lem_14776 g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.aux_sym_4076 y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := complex_ne_zero_lem_61 (α := Fin r → ℂ) ((P.aux_sym_105 aux_sym_9577).trans (aux_lem_14776 g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (aux_sym_2832.aux_lem_5346 q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem aux_lem_27654 (lv : aux_sym_6671.F.aux_sym_3085) (ho : AuxStruct23.complexContinuousNormDef_2) (nu : AuxStruct23.AuxNs1720) (cl : auxDef_6581) (F : ℕ → ℕ) (g : AuxStruct114 F) : complexDef_138 F :=
  fun ld cn D D' α z M' R sd h_step_1143 l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, h_step_33755, q0, aux_sym_8633, G⟩ := ld D D' α z M' R sd h_step_1143 l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, aux_sym_6643, aux_sym_1305, -, full⟩ := bs
  obtain ⟨⟨h_step_53088, b', -⟩, -, h_step_9921, -, -⟩ := bs'
  have aux_sym_2908 := aux_sym_5190 (D := D) l.1 l.2.1
  have aux_sym_4494 : Γ.relIndex (D.aux_sym_5807 M) ≠ 0 := fun e => h_step_33755.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right aux_sym_2908.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right aux_sym_2908.1 h_step_33755.2.1.ne').trans h_step_33755.2.2
  have u := aux_sym_10656 g
  have aux_sym_7431 := u R
  have aux_sym_10939 : R ≤ F (F (F R)) := aux_sym_7431.trans ((u _).trans (u _))
  have h_step_16111 : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have h_step_54870 : R ≤ F^[9] R := aux_lem_14776 g (j := 0) (by decide) R
  have B : aux_sym_6058 (F R) := le_trans sd.1 aux_sym_7431
  have aux_sym_1749 : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := AuxNs4961.aux_sym_151
  have L : aux_sym_10278.AuxNs5727 D (Γ ⊓ D.aux_sym_5807 M) (F (F R)) := ⟨inf_le_left.trans h_step_33755.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero h_step_33755.2.1.ne' aux_sym_2908.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (aux_sym_624 g (AuxNs4961.aux_sym_255 (j := 2) B (aux_sym_1749 h_step_33755.2.2) (aux_sym_2908.2.2.trans (AuxNs4961.aux_sym_9569 (j := 1) B (aux_sym_1749 (l.2.2.trans aux_sym_7431))
      (AuxNs4961.aux_sym_9569 (j := 0) B (aux_sym_1749 (sd.2.1.1.trans aux_sym_7431)) (AuxNs4961.aux_sym_2745 B (by decide)))))))⟩
  obtain ⟨d, hd, aux_sym_5663⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.aux_sym_5807 M) + w * (Γ.relIndex (D.aux_sym_5807 M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, AuxNs4961.ad B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.ad (j := 2) B (AuxNs4961.aux_sym_255 (j := 1) B (AuxNs4961.aux_sym_255 (j := 0) B (aux_sym_1749 (by omega)) (aux_sym_1749 (by omega))) (aux_sym_1749 m1))
      (AuxNs4961.aux_sym_255 (j := 1) B (aux_sym_1749 (by omega)) (AuxNs4961.aux_sym_255 (j := 0) B (aux_sym_1749 m1) (aux_sym_1749 (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact aux_sym_624 g (AuxNs4961.aux_sym_255 (j := 0) sd.1 (AuxNs4961.aux_sym_151 (by omega)) (AuxNs4961.aux_sym_151 (by omega)))
  have Z := aux_lem_31347 (cl _ (Fin r × Fin r') {y | aux_sym_1951 D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (aux_sym_4062 α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (aux_sym_10939.trans h_step_16111)) (rr.trans ((u _).trans ((u _).trans h_step_16111))) ((aux_sym_624 g aux_sym_5663).trans ((u _).trans h_step_16111))
    fun y h => (of_complex_lem_681 (le_trans sd.1 (aux_sym_10939.trans ((u _).trans (u _)))) ((v _ aux_sym_10939 y h).mono (u _)) (v' _ (aux_sym_10939.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, eq_of_matrix_lem_791 mp.lie mp.aux_sym_5619 h.1.2⟩, aux_lem_30636 (of_matrix_lem_288 (le_trans sd.1 aux_sym_10939) (sd.2.1.1.trans aux_sym_10939) (aux_sym_4876 sα aux_sym_10939) h.2 (aux_lem_30636 sz aux_sym_10939))
        (aux_sym_624 g (j := 1 + (1 + 1)) (by rw [AuxNs4961.aux_eq_lem_6854, AuxNs4961.aux_eq_lem_6854]))⟩)).mono (aux_sym_624 g le_rfl))
    ((aux_sym_624 g le_rfl).trans (aux_lem_14776 g (j := 7) (k := 9) (by decide) R))
  have E := aux_lem_31347 (complex_ne_zero_of_card_lem (le_trans sd.1 h_step_54870) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (aux_lem_14776 g (j := 1) (by decide) R)) C Z)
    ((aux_sym_624 g AuxNs4961.aux_eq_lem_6854.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (aux_lem_14776 g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := eval_mem_of_mvpoly_submodule_lem (S := submoduleSubgroupComplexDef_3 (Γ ⊓ D.aux_sym_5807 M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (aux_sym_4062 α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := aux_lem_1535 aux_sym_1305 h₁ rfl
          have a' := aux_iff_lem_1079.1 (g2 (w' * j) _ (aux_lem_1535 h_step_9921 h₂ (by ring)))
          ⟨mul_mem (s := AuxStruct23.aux_sym_5355 D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have aux_sym_5151 := hj.trans aux_sym_5663
      have := Q.aux_sym_4091 (F (F R)) (aux_sym_7431.trans (u _)) _ _ (aux_sym_624 g (AuxNs4961.ad (j := 6) B (AuxNs4961.aux_sym_255 (j := 5) B (aux_sym_1749 (by omega)) (AuxNs4961.aux_sym_255 B aux_sym_5151 (aux_sym_1749 (by omega))))
        (AuxNs4961.aux_sym_255 (j := 5) B (aux_sym_1749 (by omega)) (AuxNs4961.aux_sym_255 B (aux_sym_1749 (by omega)) aux_sym_5151)))) _ L (aux_iff_lem_1079.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((aux_sym_2832.aux_lem_5346 hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := aux_decl_16 lv ho nu (t := fun y => θ' (aux_sym_4062 α *ᵥ y + z)) (k := k * w') aux_sym_4494 aux_sym_6643 q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => aux_iff_lem_1079.1 (h.2.2 w' _ (aux_lem_1535 h_step_9921 p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, aux_sym_9724, h_step_54755⟩ := (b.sep x hx _ (AuxStruct23.aux_sym_9938 lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, AuxStruct23.aux_sym_9938 lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero aux_sym_9724), s0, by rw [h_step_54755, mul_smul, inv_smul_smul₀ aux_sym_9724]⟩
end aux_sym_4729.aux_sym_6445.AuxNs2161
