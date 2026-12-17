import Proofs.MvPolynomial.MvpolyPolyMatrix176
import Proofs.Matrix.MatrixDetFinrank20

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs3977
open Matrix aux_sym_6671.L Filter Topology
open MvPolynomial hiding funext
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 aux_sym_1830 AuxNs173)
open aux_sym_2962.AuxNs5446 (aux_iff_lem_1971)
variable {κ A : Type} {T : ℕ} {q : MvPolynomial κ ℤ}

def aux_decl_152 (T : ℕ) (q : MvPolynomial κ ℤ) (s : ℂ) (z : κ → ℂ) : ℂ :=
  ∑ m ∈ q.support, q.coeff m * (s ^ (T - ∑ i ∈ m.support, m i) * ∏ i ∈ m.support, z i ^ m i)
section
variable (d : q.totalDegree ≤ T)
include d
theorem aux_sym_92 {m : κ →₀ ℕ} (h : m ∈ q.support) : T - ∑ i ∈ m.support, m i + ∑ i ∈ m.support, m i = T := by
  exact Nat.sub_add_cancel ((le_totalDegree h).trans d)
theorem aeval_eq_of_complex_lem (s : ℂ) {z u : κ → ℂ} (e : ∀ i, z i = s * u i) : aux_decl_152 T q s z = s ^ T * aeval u q := by
  rw [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m h => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← mul_assoc (s ^ _), ← pow_add, aux_sym_92 d h, mul_left_comm]
theorem mem_of_complex_lem_144 {𝓕 : ℕ → Set (A → ℂ)} (G : AuxStruct114 𝓕) {w : ℕ} {s : A → ℂ} {z : A → κ → ℂ} (a : s ∈ 𝓕 w) (b : ∀ i, (z · i) ∈ 𝓕 w) :
    (fun y => aux_decl_152 T q (s y) (z y)) ∈ 𝓕 (w * T) := by
  exact aux_sym_8648.aux_sym_113 G _ _ fun m h => aux_sym_8648.mul G (aux_sym_8648.aux_sym_9569 G a _) (aux_sym_8648.aux_decl_100 G _ fun i _ => aux_sym_8648.aux_sym_9569 G (b i) (m i)) (by
    rw [← Finset.mul_sum, ← mul_add, aux_sym_92 d h])
theorem card_of_complex_coeff_lem [Fintype κ] (c : ∀ m, |q.coeff m| ≤ T) {b : ℝ} {s : ℂ} {z : κ → ℂ} (a : aux_sym_1830 b s) (a' : ∀ i, aux_sym_1830 b (z i)) :
    aux_sym_1830 (((T + 1) ^ Fintype.card κ * T : ℕ) + T * b) (aux_decl_152 T q s z) := by
  classical
  refine W.aux_sym_3091.aux_sym_378 _ _ _ (fun m h => W.aux_sym_3091.mono (W.aux_sym_3091.mul (W.aux_sym_3091.pow a _) (W.aux_sym_3091.aux_decl_100 _ _ _ fun i _ => W.aux_sym_3091.pow (a' i) (m i)))
    (by rw [← Finset.sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add, aux_sym_92 d h])) (le_trans ?_
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  refine (Finset.sum_le_card_nsmul _ _ (T : ℝ) fun m _ => by exact_mod_cast c m).trans ?_
  rw [nsmul_eq_mul, ← Nat.cast_mul]
  exact Nat.cast_le.2 (Nat.mul_le_mul_right _ ((Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (T + 1))
    (fun m i => m i) (fun m h => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree q i).trans d)))) DFunLike.coe_injective.injOn).trans_eq (by simp)))
end
theorem mk {e k : ℕ} {v : (Fin e → Fin (k + 1)) → ℂ} (v0 : v ≠ 0) : ∃ P : MvPolynomial (Fin e) ℂ, P ≠ 0 ∧ P.totalDegree ≤ e * k ∧
    (∀ m, P.coeff m = 0 ∨ ∃ μ, P.coeff m = v μ) ∧ ∀ u, eval u P = ∑ μ, v μ * ∏ i, u i ^ (μ i : ℕ) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : (Fin e → Fin (k + 1)) → Fin e →₀ ℕ, ∀ μ i, j μ i = μ i :=
    ⟨fun μ => Finsupp.equivFunOnFinite.symm fun i => μ i, fun _ _ => rfl⟩
  have c : ∀ μ, (∑ ν, monomial (j ν) (v ν)).coeff (j μ) = v μ := fun μ => by
    rw [coeff_sum, Fintype.sum_eq_single μ fun ν n => (coeff_monomial _ _ _).trans (if_neg fun t => n (funext fun i =>
      Fin.ext (by rw [← hj, t, hj]))), coeff_monomial, if_pos rfl]
  refine ⟨∑ ν, monomial (j ν) (v ν), fun z => v0 (funext fun μ => by rw [← c, z]; rfl), totalDegree_finsetSum_le fun ν _ =>
    (totalDegree_monomial_le _ _).trans ?_, fun m => (em (m ∈ Set.range j)).symm.imp (fun n => ?_) ?_, fun u => ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (Finset.sum_le_card_nsmul _ _ k fun i _ => (hj ν i).trans_le (ν i).is_le).trans_eq (by simp)
  · exact (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun ν _ => (coeff_monomial _ _ _).trans (if_neg fun t => n ⟨ν, t⟩))
  · rintro ⟨μ, rfl⟩; exact ⟨μ, c μ⟩
  · simp only [map_sum, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hj]
theorem aux_sym_216 (aux_sym_4070 : mvpolyComplexEvalDef_34) (hz : W.finrankSubmoduleComplexDef_6) (e r w w' : ℕ) : ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → AuxStruct114 𝓕 →
    AuxNs4805 𝓕 Z → aux_sym_235 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → mvpolyComplexEvalDef_9 Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ aux_sym_1830 b t ∧ ∀ i, aux_sym_1830 b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, aux_sym_1830 ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, aux_sym_4070⟩ := aux_sym_4070 e
  obtain ⟨K, hK, aux_sym_5716⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ aux_sym_207 K := ⟨_, fun _ => rfl, by
    repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow⟩
  obtain ⟨c, hc⟩ := aux_sym_207.le (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact aux_sym_5716 | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg aux_sym_8380 p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 ind sub aux_sym_10171 aux_sym_10448 => ?_⟩
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, aux_decl_152 T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [aeval_eq_of_complex_lem (aux_sym_7726 i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    aux_sym_8648.mul G p2 (aux_sym_8648.aux_decl_100 G Finset.univ (w := fun _ => w * T * k) fun i _ => aux_sym_8648.mul G (aux_sym_8648.aux_sym_9569 G (mem_of_complex_lem_144 (aux_sym_7726 i).1 G p2 aux_sym_838) _)
      (aux_sym_8648.aux_sym_9569 G (aux_sym_8648.aux_sym_9569 G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have aux_sym_1252 : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (aux_sym_2364 y n)
  obtain ⟨a, a0, a1⟩ := aux_sym_8648.complex_sum_ne_zero_of_card_lem (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => aux_sym_10448 y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.aux_sym_3091.aux_sym_357 (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.aux_sym_3091.mono (W.aux_sym_3091.aux_decl_100 _ _ _ fun i _ => W.aux_sym_3091.mul
      (W.aux_sym_3091.pow (card_of_complex_coeff_lem (aux_sym_7726 i).1 (aux_sym_7726 i).2 (t1 y) (t2 y)) _) (W.aux_sym_3091.pow (W.aux_sym_3091.mono (W.aux_sym_3091.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((aux_sym_1252 a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, aux_sym_8407, aux_sym_6691.trans (le_trans (by omega) h1), fun m => (aux_sym_5404 m).elim (fun e => e ▸ W.aux_sym_3091.aux_sym_256) fun ⟨ν, e⟩ => e ▸ W.aux_sym_3091.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (aux_sym_9087 _).symm ▸ (aux_sym_1252 v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_4070 A 𝓕 Z π _ w' _ T G ir dg aux_sym_8380 p1 ind (aux_sym_8648.aux_sym_113 G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (aux_sym_10171 j (c1.trans (le_trans (by omega) h1)) Φ aux_sym_10146 fun x o => aux_sym_10046 x (sub o) ((aux_sym_1252 v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))

theorem aux_decl_213 (c : ℕ → ℕ) (n : ℕ) : ∃ C, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C := by
  exact ⟨(Finset.range (n + 1)).sup c, fun e h x => Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (f := c) (Finset.mem_range.2 (by omega)))⟩
theorem aux_sym_121 (d B : ℕ) {η : ℝ} (h : 0 ≤ η) : ∃ T : ℕ, d + η + B ≤ T ∧ T ≤ d + η + B + 1 ∧ d + B ≤ T := by
  refine ⟨d + ⌈η⌉₊ + B, ?_, ?_, by omega⟩ <;> push_cast <;> linarith [Nat.le_ceil η, Nat.ceil_lt_add_one h]
theorem aux_lem_24216 (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (S : aux_sym_10109) : auxDef_2005 S := by
  intro aux_sym_4826 aux_sym_4070 hk hz aux_sym_4243 D cr
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, f2, aux_sym_2616⟩ := aux_sym_4243 D
  obtain ⟨w, -, ⟨-, aux_sym_6643, h_step_4978⟩, -⟩ := f2 3 _ _ _ b
  choose cc hc using fun e => aux_sym_216 aux_sym_4070 hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w
  obtain ⟨C, hC⟩ := aux_decl_213 cc D.n
  obtain ⟨c2, aux_sym_4826⟩ := aux_sym_4826 D
  obtain ⟨aux_sym_10146, hk⟩ := hk D cr
  obtain ⟨c, he⟩ := aux_sym_207.le (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ aux_sym_10146 + 2) ^ C)
    (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow)
  refine ⟨c, fun y k η V δ B B' N d i₀ i₁ q aux_sym_10199 ho o de hm aux_sym_9054 dl le hq => ?_⟩
  obtain ⟨I, aux_sym_4826⟩ := aux_sym_4826 y k η V B' aux_sym_10199 ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have aux_sym_5940 := ho.1
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_sym_121 (Module.finrank ℚ k) B aux_sym_5940
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (aux_le_lem_9829 (U := V) (x := y))
  have iso := aux_lem_12688 hm aux_sym_9054
  have aux_sym_5026 := aux_iff_lem_1971.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ aux_sym_98 D (D.aux_sym_5807 (3 * N ^ 2)) w := fun i =>
    ⟨(h_step_4978 i).1, fun γ a => (h_step_4978 i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => aux_sym_2616 δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => aux_sym_4255 cn lv iso aux_sym_9054) (h_step_4978 i)
  generalize (S.C D).θ 3 = θ at aux_sym_4826 hk g1 g2 ⊢
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := hc _ _ _ (aux_sym_98 D (D.aux_sym_5807 (3 * N ^ 2))) (D.aux_sym_179 V y) {x ∈ D.aux_sym_179 V y | ∃ α N', D.Hom D α ∧ aux_sym_10647 N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = aux_sym_816 α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (aux_sym_816 δ x) i₁ / D.aux_sym_9256 (aux_sym_10278.aux_sym_9701 δ) x ^ w)) fun i => θ x i₀ * (θ (aux_sym_816 δ x) i / D.aux_sym_9256 (aux_sym_10278.aux_sym_9701 δ) x ^ w))
    (fun x => Sum.elim (aux_sym_9078.F.aux_sym_138 θ i₀ x) (aux_sym_9078.F.aux_sym_138 θ i₁ (aux_sym_816 δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ aux_sym_10146) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (aux_sym_10256 D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (aux_lem_9834 dl dvd_rfl (by omega)) aux_sym_6643 (fun i => g1 _) (aux_sym_8648.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => aux_sym_8648.mul (G _) (g1 i) (g2 i₁) rfl, fun i => aux_sym_8648.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have aux_sym_6544 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_9078.F.aux_sym_138] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => aux_sym_4826 j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => aux_sym_4826 j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have aux_sym_6544 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, aux_sym_3389, aux_sym_8407⟩ := hk (δ * α) (N * N') (aux_iff_lem_1971.2 (aux_eq_lem_15563 δ α ▸ aux_sym_10665.G.aux_sym_4497.mul aux_sym_5026 (aux_iff_lem_1971.1 (aux_lem_12688 u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := aux_sym_9054
        obtain ⟨aux_sym_3129, aux_sym_2778, A', B', a', b'⟩ := v
        have z : ∀ A B : aux_sym_5046 D.n ℤ, aux_sym_7836.aux_sym_3395 (A * B) = aux_sym_7836.aux_sym_3395 A * aux_sym_7836.aux_sym_3395 B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 aux_sym_3129, det_mul δ α ▸ mul_ne_zero x1 aux_sym_2778, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show aux_sym_816 (δ * α) y = aux_sym_816 δ (aux_sym_816 α y) from (congrArg (· *ᵥ y) (aux_eq_lem_15563 δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 aux_sym_9054.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at aux_sym_8407
      have k := fun i j => W.aux_sym_3091.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ aux_sym_10146 : ℕ)) (W.aux_sym_3091.mul (a1 i) (aux_sym_8407 j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero aux_sym_3389 aux_sym_6544), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, aux_sym_9078.F.aux_sym_138]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, aux_sym_9078.F.aux_sym_138]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.aux_sym_3091.mono (aux_sym_838 m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => aux_sym_2364 x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (complex_eq_lem_86 δ ▸ (aux_sym_2962.K.aux_sym_7843 cn aux_sym_5026 m.1).1))))⟩

theorem aux_le_lem_5295 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (aux_sym_10448 : aux_sym_2902.aux_sym_5618) (D : AuxStruct54) : ∃ f, aux_sym_207 f ∧ ∀ U y (B T : ℕ),
    D.aux_sym_5787 U y → D.AuxNs313 U B → B ≤ T → ∃ N ≤ f T, D.AuxNs313 (D.aux_sym_5619 U) N := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C aux_sym_2767 using fun P => aux_sym_2902.aux_sym_463.aux_sym_1650 (D := D) aux_sym_2767 P c0
  obtain ⟨a, ha⟩ := aux_sym_10448 D
  refine ⟨fun T => ((PP.sup C * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 hγ
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1
  refine ((ha (D.aux_sym_5619 _) _ ((ha _ _ (aux_sym_2902.aux_sym_5562.mono (aux_sym_2767 P _ _ B hr o' (aux_sym_122.aux_lem_17073 g de)).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : aux_sym_5898 D.n) ≤ _ from bot_le)).2).1 _ (aux_sym_10256 D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := aux_sym_122.aux_lem_17073 (aux_sym_298.aux_sym_9507.aux_lem_7335 (inv_mem hγ)) h.2
  rwa [← aux_lem_18597 g, ← Submodule.map_comp, ← mulVecLin_mul, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem aux_lem_17082 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (aux_sym_10448 : aux_sym_2902.aux_sym_5618) (ho : AuxStruct23.complexContinuousNormDef_2) (S : aux_sym_10109) :
    auxDef_1721 S := by
  classical
  intro dg el sl aux_sym_4369 lo hs aux_sym_7125 D cr
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, aux_sym_7769⟩ := aux_le_lem_5295 lv aux_sym_10256 aux_sym_6849 re aux_sym_2767 aux_sym_10448 D
  obtain ⟨c1, dg⟩ := dg D cr
  obtain ⟨c2, el⟩ := el D
  obtain ⟨aux_sym_10046, sl⟩ := sl D cr
  choose cc lo using lo
  obtain ⟨aux_sym_4544, hC⟩ := aux_decl_213 cc D.n
  obtain ⟨aux_sym_6327, aux_sym_7125⟩ := aux_sym_7125 D
  obtain ⟨aux_sym_6317, hs⟩ := hs ((S.C D).r 3)
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ aux_sym_207 β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow⟩
  obtain ⟨c, he⟩ := aux_sym_207.le (f := fun T => (T + 2) ^ aux_sym_6327 + 2 * ((T + 2) ^ aux_sym_6327 + ((T + β T + 2) ^ aux_sym_10046 + ((T + β T + 2) ^ aux_sym_10046 + 2) ^ aux_sym_4544) + 2) ^ aux_sym_6317)
    (by repeat' first | exact pβ | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow)
  refine ⟨c, fun y k η U t x B aux_sym_10199 hh aux_sym_1530 de aux_sym_1372 m p hB => ?_⟩
  have aux_sym_5940 := hh.1
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_sym_121 (Module.finrank ℚ k) B aux_sym_5940
  replace he := he T _ (by positivity) t2
  have aux_sym_3823 : B ≤ T := by omega
  obtain ⟨k', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_7125 y k U t x B aux_sym_10199 aux_sym_1530 de m p hB
  replace aux_sym_5555 := aux_sym_5555.trans (Nat.pow_le_pow_left (Nat.add_le_add_right aux_sym_9222 2) aux_sym_6327)
  obtain ⟨B', aux_sym_8407, aux_sym_6691⟩ := aux_sym_7769 U y B T aux_sym_1530.1 de aux_sym_3823
  obtain ⟨δ, N, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := (el x m.1 t B (aux_sym_2902.aux_sym_463.aux_lem_313 p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right aux_sym_3823 2) c2)
  have aux_sym_1860 := (aux_sym_10256 D U y aux_sym_1530.1).2.2.2.1
  obtain ⟨h_step_8300, e⟩ := (aux_sym_5791 D _ y aux_sym_1860).1 x m
  have iso := aux_lem_12688 aux_sym_6544 aux_sym_1186
  have fx := aux_eq_lem_2494 (fun b => (aux_sym_9878 b).2) (aux_sym_2902.aux_sym_463.aux_lem_313 p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := aux_sym_4369 D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ h_step_8300 iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.aux_sym_5619 U, a *ᵥ v ∈ D.aux_sym_5619 U) (by rintro _ rfl; exact aux_sym_1860.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) aux_sym_9071
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 aux_sym_1186.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [aux_eq_lem_10312, (aux_sym_9878 a).1 z, neg_zero])) n
  rw [e, aux_eq_lem_15017 m] at this
  obtain ⟨I, hI⟩ := this
  have aux_sym_1771 : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.aux_sym_5811 i).1).1 x m.1
  have le : 𝓝[D.aux_sym_179 (D.aux_sym_5619 U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have h_step_39266 : Tendsto (aux_sym_816 δ) (𝓝[D.X] x) (𝓝[D.X] (aux_sym_816 δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin aux_sym_6544.2
  rw [fx] at h_step_39266
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have h_step_6302 : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ aux_sym_10046 + ((T + β T + 2) ^ aux_sym_10046 + 2) ^ aux_sym_4544 : ℕ) aux_sym_3657.2.1
    (Nat.cast_nonneg _) fun j => ⟨aux_sym_3657.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) aux_sym_10199 hh aux_sym_1860 aux_sym_6691 aux_sym_6544 aux_sym_1186 (dg y U B _ aux_sym_1530.1 de aux_sym_1372 (by have := aux_sym_1186.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ aux_sym_10046 ≤ ((T + β T + 2) ^ aux_sym_10046 : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => aux_sym_9078.F.aux_sym_138 ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((aux_sym_1771 j).div (aux_sym_1771 i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.aux_sym_3091.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ aux_le_lem_9829 _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.aux_sym_3091.mono (aux_sym_838 μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((aux_sym_1771 i₀).eventually_ne n), le (((aux_sym_1771 i₀).comp h_step_39266).eventually_ne n)] with z u v w
        rw [eval_rename, ← aux_sym_2364 z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', aux_sym_5336, (Nat.cast_le.2 (aux_sym_5555.trans le_self_add)).trans he, aux_sym_3657, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, aux_sym_9236⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (aux_sym_3657.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr

end aux_sym_6671.aux_sym_2639.AuxNs3977
