import Proofs.IntermediateField.IntermediateFieldMatrixDetLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_6650
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_5162.Q Filter Topology IntermediateField
open aux_sym_7836 (AuxNs5604 aux_sym_225)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open W (aux_sym_1830 AuxNs21 aux_sym_8415 AuxNs188)
open aux_sym_6966.Q (of_complex_lem_918 aux_le_lem_9233 aux_sym_781)
open aux_sym_4729 (aux_sym_1701)
variable {D : AuxStruct54} {C : D.AuxNs171} {k R c : ℕ}

theorem aux_lem_19802 {z : ℂ} (h : aux_sym_1701 R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def aux_sym_2733 (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.AuxNs199 D α → D.AuxNs199 D β → C.AuxNs1714 σ x x' u → C.AuxNs1714 σ (H.aux_sym_192 D α x) x'' u'' → aux_sym_5838 u u'' α β →
    ∀ i j, σ (C.θ 3 (H.aux_sym_192 D α x) i / (D.aux_sym_9256 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.aux_sym_192 D β x') i / (D.aux_sym_9256 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem eq_of_ring_hom_complex_lem_6 (cn : aux_sym_10665.auxDef_10560) (fn : auxDef_5492) (w : ∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : aux_sym_2733 C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : aux_sym_10430 D D d β) : ∃ α, aux_sym_10430 D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.aux_sym_273 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.aux_sym_273 k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ aux_sym_10665.P.aux_sym_4150
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, aux_sym_10430 D D d α ∧ aux_sym_7836.aux_sym_3395 A = (d : ℚ) • α ∧ aux_sym_2711 (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.aux_sym_273 k β (C.θ 3 · i) y / C.θ 3 y j) = Q.aux_sym_273 k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (aux_sym_79 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, aux_sym_6438⟩ := aux_sym_3262 fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.aux_sym_273, div_div]; exact z.2 τ y x x' s r β α t (aux_lem_9989 h) (aux_lem_9989 a1) s1 r1 a2 i j⟩
    have e1 := aux_sym_2902.aux_lem_1067.1 (aux_sym_6438 _ M0)
    have e2 := aux_sym_2902.aux_lem_1067.1 (i _ M0)
    simp only [Matrix.map_mul, aux_sym_2902.aux_lem_1067.1 s2, aux_sym_2902.aux_lem_1067.1 r2, aux_sym_2902.aux_lem_1067, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ aux_sym_10665.P.aux_sym_4150
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, aux_sym_10146, x, aux_sym_10046, aux_sym_4544⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := aux_sym_3679 c1 a1 c2 a2 (aux_sym_2902.aux_lem_30736 aux_sym_10146 (aux_sym_2902.aux_lem_4726 a3))
  exact ⟨x, aux_sym_10046, fun i j => by rw [aux_sym_4544, aux_eq_lem_13237 cn (w i) g a1 aux_sym_10046]⟩

theorem of_det_prime_lem_2 (aut : aux_sym_9078.F.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) (aux_sym_8675 : aux_sym_7188.complexDef_243) (fn : auxDef_5492) (aux_sym_10648 : auxDef_3111)
    (aux_sym_5344 : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      aux_sym_1830 ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D D α N ((aux_sym_9261 D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.aux_sym_8435 j ∧
        AuxNs21 D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.aux_sym_816 α y) i ^ e) (C.θ 3))
    (aux_sym_2634 : aux_sym_1701 R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) → ∃ ζ, aux_sym_1701 R ζ ∧ aux_sym_2733 C k ζ)
    (p : ℕ) [Fact p.Prime] (v : AuxNs5604 p) (j : ℕ) (l : 2 < p) : aux_sym_5258 C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, aux_sym_6643, aux_sym_3055, -, t⟩ := aux_sym_5344
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := nm' k (aux_lem_5866 wt)
  obtain ⟨f1, n1⟩ := aux_lem_19802 aux_sym_7014
  obtain ⟨f2, aux_sym_6544⟩ := aux_lem_19802 aux_sym_2634
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 aux_sym_6544)
  refine ⟨k, aux_lem_5866 wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have aux_sym_838 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := aux_sym_9569 (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have aux_sym_10729 : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.aux_sym_3091.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 aux_sym_10729
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := aux_sym_781 aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans aux_sym_10729)]
  obtain ⟨v', aux_sym_6589⟩ := aux_decl_96 v σ
  obtain ⟨α, a, aux_sym_5862⟩ := eq_of_ring_hom_complex_lem_6 cn fn (aux_lem_5866 wt) aux_sym_619 σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := aux_sym_5862 y m
  obtain ⟨x', q', e'⟩ := aux_sym_5862 y' m'
  obtain ⟨J, aux_sym_5952, t1, t2⟩ := t α (aux_sym_10091 a).1 (aux_sym_10091 a).2
  obtain ⟨A, hA⟩ := aux_sym_2926 (v := v') cn sl aux_sym_10648 wt a
  have aux_sym_6786 : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * aux_sym_225 C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := aux_lem_9971 (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (aux_le_lem_2832 v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * aux_sym_6930 C k α x v' ^ (e₀ * w) ≤ aux_sym_6930 C k α x' v' ^ (e₀ * w) := aux_decl_581 (C := C) (v := v') aux_sym_8675
    (f := fun y => J y ^ w * D.aux_sym_9256 (aux_decl_38 α) y ^ (k * (e₀ * w))) ((aux_sym_7188.K.aux_decl_241 D).mul_mem
      ((aux_sym_7188.K.aux_decl_241 D).pow_mem aux_sym_5952 _) ((aux_sym_7188.K.aux_decl_241 D).pow_mem (aux_sym_10665.P.mem_of_complex_lem_2 cn _).1 _)) (R := fun y => aux_sym_6930 C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := aux_lt_lem_213 (C := C) (k := k) (v := v') cn a m
      have aux_sym_7635 := i_sup_le_of_complex_lem v' t1 aux_sym_6643 aux_sym_3055 m
      have aux_sym_4725 := i_sup_le_of_complex_lem v' t2 aux_sym_3055 aux_sym_6643 m
      rw [aux_sym_6786 _ (W.aux_sym_816 α y) (a.2.1.2 y m)] at aux_sym_7635 aux_sym_4725
      have aux_sym_9071 := v'.ν.pos (aux_ne_zero_lem_419 cn a m).1
      have aux_sym_9878 := (aux_lem_9971 (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.aux_sym_9256 (aux_decl_38 α) y ^ (k * (e₀ * w))) * aux_sym_6930 C k α y v' ^ (e₀ * w) * aux_sym_225 C v' y ^ (e₀ * w) =
          (v'.ν (J y) * aux_sym_225 C v' (aux_sym_79 α y) ^ e₀) ^ w := by
        rw [aux_sym_6930, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, aux_sym_7635, aux_sym_4725⟩) q q'
  have r1 := aux_sym_638 (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [aux_sym_6589, ← e, σ.apply_symm_apply]
  have r2 := aux_sym_638 (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [aux_sym_6589, ← e', σ.apply_symm_apply]
  have aux_sym_1252 := aux_lt_lem_213 (C := C) (k := k) (v := v') cn a q'
  have aux_sym_7269 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans aux_sym_838) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (aux_sym_6589 d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have aux_sym_918 := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at aux_sym_7269 aux_sym_918 ⊢
  have fin : aux_sym_6930 C k α x v' ≤ P * aux_sym_6930 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 aux_sym_6643).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (aux_lt_lem_213 cn a q) _).le aux_sym_7269).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ aux_sym_918 (mul_pos e0 aux_sym_6643).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (aux_lt_lem_213 cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans aux_sym_918))
  rwa [aux_sym_6930, aux_sym_6930, ← mul_div_assoc, div_le_div_iff₀ (aux_lt_lem_7 cn h m) (aux_lt_lem_7 cn h m'), mul_assoc P] at this

end aux_sym_6671.aux_sym_5162.aux_sym_6650
