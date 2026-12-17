import Proofs.IntermediateField.IntermediateFieldMvpolyPoly159
import Proofs.Derivation.DerivationMvpolyMatrix86
import Proofs.Convex.ConvexMatrixDet2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq7

set_option autoImplicit false
noncomputable section
namespace AuxNs893.K
open MvPolynomial Finset aux_sym_9078 aux_sym_9078.aux_sym_3096 aux_sym_2832 aux_sym_2832.aux_sym_7288.aux_sym_2880 Matrix
open aux_sym_3620 (aux_sym_6058 E Le)
open aux_sym_2832.aux_sym_7288 (aux_sym_3795)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959)
open AuxNs4326 (aux_sym_7125)

variable {g r M : ℕ}

theorem ne_zero_of_complex_lem_84 (h2 : 2 ∣ M) (h : 0 < M) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (z : Fin g → ℂ) : ∃ c, aux_sym_3795 M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := aux_sym_2832.aux_sym_10572.complex_ne_zero_lem_62 hτ ((((2 * q : ℕ) : ℂ))⁻¹ • AuxNs6879.aux_sym_7755 0) z
  rw [← aux_sym_2832.aux_sym_10572.aux_sym_8482 (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := aux_sym_2832.aux_sym_10572.aux_sym_27 h (0 + (q : ℤ) • m)
  rw [aux_sym_2832.aux_sym_10572.aux_eq_lem_539]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem mvpoly_option_ne_zero_of_complex_lem_2 (h4 : 4 ∣ M) (h : 0 < M) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (h0 : ∀ c, aux_sym_2832.co M T (none, c) = aux_sym_9136 M (aux_sym_358 T) c)
    {N d : ℕ} (aux_sym_3759 : 0 < N) (hz : aux_sym_7288.aux_sym_9820 M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (aux_sym_3063 g r M) → ℂ} (S0 : S none = aux_sym_7288.aux_sym_9820 M) (S1 : ∀ k, S (some k) = s * aux_sym_2832.co M T k) (p : aux_sym_6959 r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × aux_sym_6119 g M)) ℤ, aux_sym_4958 A d (2 ^ d) ∧ aux_sym_4958 Q d (2 ^ d) ∧ aeval (S ∘ aux_sym_9805 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ aux_sym_9805 p) A) = aeval (S ∘ aux_sym_9805 p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hT.2
  have v0 : ∀ c, S (aux_sym_9805 p (some (0, c))) = s * aux_sym_9136 M (aux_sym_358 T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T o) * ex (aux_decl_238 T o)) := fun o c => by rw [S1, aux_sym_2649 hT.1]
  have v1 : ∀ c, S (aux_sym_9805 p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (aux_sym_9805 p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have aux_sym_5719 : S (aux_sym_9805 p none) = aux_sym_7288.aux_sym_9820 M := S0
  rw [show aux_sym_2814 T (some p) = aux_sym_2814 T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + aux_sym_2814 T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [aux_sym_2814, aux_sym_2814, aux_sym_2814, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [aux_sym_5049, aux_sym_2832.aux_sym_317, a, e]
    · simp [aux_sym_5049, aux_sym_2832.aux_sym_317, a]] at v3
  have x := fun o => AuxNs6879.aux_ne_zero_lem_866 (aux_decl_238 T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have aux_sym_9368 := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have aux_sym_9616 := x (some p)
  clear x v
  generalize ex (aux_decl_238 T (some p)) = aux_sym_2187, ex (aux_decl_238 T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (aux_decl_238 T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = aux_sym_1247, aux_sym_2814 T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    aux_sym_2814 T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := ne_zero_of_complex_lem_84 h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := aux_sym_2832.aux_sym_10572.aux_sym_205 h4 h hτ 0
  refine ⟨(ne_zero_of_complex_lem_84 h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a aux_sym_9616)),
    2 ^ g * aux_sym_3795 M (aux_sym_358 T) b (z - w) * (s * l1 ^ 2 * aux_sym_1247 ^ 2 / aux_sym_2187), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ aux_sym_9368)) aux_sym_9616), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := aux_sym_2832.aux_sym_10572.aux_sym_205 h4 h hτ (aux_sym_2832.aux_sym_10572.aux_sym_2291 c + aux_sym_2832.aux_sym_10572.aux_sym_2291 b + aux_sym_2832.aux_sym_10572.aux_sym_2291 q)
  obtain ⟨n, y, hy⟩ := aux_sym_2832.aux_sym_10572.aux_lem_2497 g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, aux_sym_2832.aux_sym_10572.aux_sym_2291] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((aux_sym_4958.X _).mul (aux_sym_4958.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (aux_sym_4958.aux_sym_39 univ (D := d) (B := 1) fun η _ => (((aux_sym_4958.X _).pow _).mul
      ((((aux_sym_4958.X _).mul (aux_sym_4958.X _)).mul (aux_sym_4958.X _)).mul (aux_sym_4958.X _))).mono (by have := Nat.mod_lt (n η) aux_sym_3759; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (aux_sym_6975 g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, aux_sym_5719, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * aux_sym_1247 ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem card_eq_lem_154 (n : ℕ) : 2 * Fintype.card (aux_sym_6959 n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def auxDef_3343 : Prop := ∀ g M b, aux_sym_3620.aux_sym_8606 g M b → ∀ c₀ : aux_sym_6119 g M, ∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → ∃ p ∈ aux_sym_5808 g,
  aux_sym_9136 M p c₀ ≠ 0 ∧ ∃ j : aux_sym_6959 g → aux_sym_6119 g M, AlgebraicIndependent ℚ (aux_sym_177 M c₀ p ∘ j)

theorem aux_eq_lem_29 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (r : ℕ) : ∃ T ∈ aux_sym_10858 g r, aux_sym_358 T = τ := by
  have e : aux_sym_358 ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : aux_sym_3628 (g + r)) = τ := by
    ext i j; simp [aux_sym_358]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ aux_sym_5808 g) e).mpr h⟩, e⟩

theorem aux_sym_6174 (aux_sym_7426 : auxDef_9242) (cut : aux_sym_3620.Q.mvpolyComplexFinsetDef_13) (gp : auxDef_3343) (dq : aux_sym_6091.aux_sym_8132) (aux_sym_2765 : aux_sym_2832.finrankComplexIInfDef) (cl : aux_sym_2832.aux_sym_5538) (rk : aux_sym_2832.aux_sym_8642)
    (gc : aux_sym_2832.aux_sym_5553) (aux_sym_8407 : aux_sym_2832.aux_sym_10729) : mvpolyComplexFinsetDef_9 := by
  intro g M lv r R aux_sym_8806 c₀
  classical
  have G := aux_sym_7426 g M lv
  have aux_sym_4746 := G.pure.1.1
  by_cases h0 : ∃ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ aux_sym_4958.aux_sym_62.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (aux_sym_2765 g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, aux_sym_10146⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 aux_sym_10146
  rw [(hp T₀ t1).2.2] at c1
  have M0 := aux_sym_4746.aux_sym_233
  have h4 : 4 ∣ M := aux_sym_4746.aux_sym_5190.2.1
  have aux_sym_3759 : 0 < 8 * M ^ 2 := by positivity
  have hz : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := by
    rw [aux_sym_7288.aux_sym_9820, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 aux_sym_3759.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ aux_sym_10858 g r, ∀ c, aux_sym_2832.co M T (none, c) = aux_sym_9136 M (aux_sym_358 T) c := fun T a c =>
    (((aux_sym_8407 g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := mvpoly_option_ne_zero_of_complex_lem c2 (mem_algebraicClosure_iff.2 (.of_pow aux_sym_3759 (hz ▸ isAlgebraic_one)) : aux_sym_7288.aux_sym_9820 M ∈ F.aux_sym_4014)
  have ind : ∀ {σ : Type} [Fintype σ] (k : aux_sym_3063 g r M) (j : σ → aux_sym_3063 g r M), ∀ T' ∈ aux_sym_10858 g r, aux_sym_2832.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => aux_sym_2832.co M T' (j i) / aux_sym_2832.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * aux_sym_2832.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := complex_option_exists_lem c
    refine of_mvpoly_complex_lem_29 (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / aux_sym_2832.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, aux_sym_1323, -⟩ := aux_sym_2832.aux_sym_10572.aux_sym_205 h4 M0 hT.2 0
  have aux_sym_1492 := (nu T hT q).trans_ne aux_sym_1323
  have aux_sym_4257 : aux_sym_2832.co M T ≠ 0 := fun e => aux_sym_1492 (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.aux_sym_4014 _ _ aux_sym_4257 aux_sym_4257).1 _ aux_sym_1492 _).1 c1.ge
  have aux_sym_7635 := AuxNs6287.aux_sym_7729.card_le_lem_235 (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) fun k => s * aux_sym_2832.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT aux_sym_1492 (hj.restrictScalars (algebraMap ℚ F.aux_sym_4014).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ aux_sym_4746 q _ hT.2 aux_sym_1323
  obtain ⟨T', aux_sym_838, rfl⟩ := aux_eq_lem_29 p1 r
  have aux_sym_4725 := ind (none, q) (fun i => (none, f i)) T' aux_sym_838 ((nu T' aux_sym_838 q).trans_ne p2) (by simp only [nu T' aux_sym_838]; exact hf)
  have hR := aux_sym_4746.aux_sym_7269.mono aux_sym_8806.1
  have l := fun j n (h : n ≤ 65536) => Le.aux_lem_283 (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.aux_decl_256 (j := j) h
  have g1 : g ≤ R := le_of_add_le_left aux_sym_8806.2
  have r1 : r ≤ R := le_of_add_le_right aux_sym_8806.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (aux_sym_4746.le.1.trans aux_sym_8806.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := aux_sym_3620.aux_sym_10407 hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have aux_sym_6544 := aux_sym_3620.aux_sym_10407 hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (aux_sym_4746.le.2.trans aux_sym_8806.1))).add (l 3 1 (by norm_num))).mono
  have aux_sym_1186 : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [aux_sym_3620.aux_eq_lem_9873, aux_sym_3620.aux_eq_lem_9873]; exact aux_sym_3620.aux_le_lem_9176 (by norm_num) R
  have aux_sym_9071 := aux_sym_8806.1.trans (aux_sym_3620.aux_le_lem_6896 1 R)
  have aux_sym_9878 : 65536 ≤ E 9 R := hR.E 9
  have aux_sym_6612 := aux_sym_4746.aux_sym_2024
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := mvpoly_complex_eq_zero_of_card_lem cut (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) fun k => s * aux_sym_2832.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) aux_sym_6544) fun L _ _ _ y hy => (aux_sym_9268 (g := g) (f := fun o : Option (aux_sym_6959 g) => o.elim q f)
      (by convert aux_sym_4725 using 2 with o; cases o <;> rfl) aux_sym_3759 (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (aux_sym_6612 fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, aux_lem_9291 v.2.1 aux_sym_9071, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, aux_lem_9291 v.2.1 aux_sym_9071, by
        have := v.2.2 _ hT.2 (aux_sym_2814 T o) s (s * ex (aux_decl_238 T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (aux_sym_2649 hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (mvpoly_option_ne_zero_of_complex_lem_2 h4 M0 hT (nu T hT) aux_sym_3759 hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := card_eq_lem_154 g
        have d2 := card_eq_lem_154 r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) aux_sym_7635)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((aux_sym_4958.X _).aux_sym_60 (aux_sym_4958.aux_sym_62.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.aux_sym_138, v]⟩, fun P v => ⟨aux_lem_9291 (e1 P v).1 aux_sym_1186, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := aux_sym_10146 x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (aux_sym_10858 g r) (aux_sym_2832.co M) (Subfield.closure {aux_sym_7288.aux_sym_9820 M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 aux_sym_4746.aux_sym_7594 σ (by
            rw [aux_sym_9078.aux_sym_10572.aux_eq_lem_5501, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, aux_sym_8753, aux_sym_10939⟩
    obtain ⟨b, aux_sym_3389, P, hP⟩ := aux_decl_209 aux_sym_8753
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left aux_sym_3389
    rw [hP]
    exact mul_eq_zero_of_right _ ((aux_sym_9078.aux_sym_10572.eval_lem u1 s _).trans (mul_eq_zero_of_right _ (aux_sym_10939 T hT)))
  have v : aux_sym_2832.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end AuxNs893.K
