import Proofs.Matrix.MatrixDetRingHomEq25

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76)
variable {T : aux_sym_6157} {D D' : AuxStruct54} {o : AuxNs895 T D} {α : aux_sym_9930 D'.n D.n ℚ} {C : D'.AuxNs171} {m : T.aux_sym_6412} {x : T.X} {g g' : T.G} {γ γ' : aux_sym_5527 D'.n}

theorem aux_lem_6207 (h : α * o.mat g = aux_sym_3395 γ.1 * α) (h' : α * o.mat g' = aux_sym_3395 γ'.1 * α) : α * o.mat (g * g') = aux_sym_3395 (γ * γ').1 * α := by
  rw [map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Units.val_mul, aux_eq_lem_7136, Matrix.mul_assoc]
theorem aux_lem_19186 : α * o.mat 1 = aux_sym_3395 (1 : aux_sym_5527 D'.n).1 * α := by rw [map_one, Matrix.mul_one, show aux_sym_3395 _ = 1 from aux_eq_lem_9070, Matrix.one_mul]
theorem aux_lem_25746 (h : α * o.mat g = aux_sym_3395 γ.1 * α) : α * o.mat g⁻¹ = aux_sym_3395 γ⁻¹.1 * α := by
  rw [← Matrix.one_mul (α * _), ← (aux_eq_lem_10532 γ).2, Matrix.mul_assoc, ← Matrix.mul_assoc _ α, ← h, Matrix.mul_assoc α, ← map_mul,
    mul_inv_cancel, map_one, Matrix.mul_one]
theorem aux_eq_lem_12539 (h : α * o.mat g = aux_sym_3395 γ.1 * α) (e : ℕ) : α * o.mat (g ^ e) = aux_sym_3395 (γ ^ e).1 * α := by
  induction e with
  | zero => simpa only [pow_zero] using aux_lem_19186
  | succ e a => simpa only [pow_succ] using aux_lem_6207 a h
theorem aux_sym_2531 (t : ℂˣ) (x : T.X) : aux_sym_283 o α (t • x) = aux_sym_283 o α x := congrArg (aux_sym_79 α) ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem aux_eq_lem_8286 {E : AuxStruct54} {β : aux_sym_9930 E.n D.n ℚ} {δ : aux_sym_9930 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (x : T.X) : aux_sym_283 o β (g • x) = aux_sym_79 δ (aux_sym_283 o α x) := by
  rw [aux_sym_283, aux_sym_283, o.eqv, ← aux_lem_12298, ← aux_lem_12298, h]
theorem aux_eq_lem_3534 (a : g ∈ m.Γ) (i) : T.ev (g • x) (m.z i) = T.ev x (m.z i) := by rw [← T.aux_sym_2867 g (m.z i) x, m.aux_sym_961 i g a]
theorem aux_sym_1362 {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 :=
  let ⟨i, n⟩ := m.aux_sym_1398 x; Units.ext ((mul_eq_right₀ n).1 ((aux_sym_4673 t x i).symm.trans (h i)))
theorem complex_exists_lem_20 {V : ValuationSubring ℂ} (r : m.AuxNs243 aux_sym_4014 x) {t : ℂˣ} (h : m.aux_sym_3628 V (t • x)) : ∃ s : ℂˣ, m.aux_sym_3628 V (s • x) ∧ m.AuxNs243 aux_sym_4014 (s • x) := by
  obtain ⟨c, k, u⟩ := (aux_iff_lem_218.1 h).2
  obtain ⟨i, q⟩ := aux_decl_429 k
  have e := u i q
  have n : T.ev (t • x) (m.z i) ≠ 0 := fun z => by simp [z] at e
  refine ⟨(Units.mk0 _ n)⁻¹ * t, mul_smul _ t x ▸ h.aux_sym_303 (by simp [e]), fun j => ?_⟩
  simpa [aux_sym_4673, mul_assoc] using mul_mem (inv_mem (r i)) (r j)
theorem ne_zero_of_complex_lem_82 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) {κ : Type} [Fintype κ] {θ : κ → ℂ} (h : θ ≠ 0) :
    ∃ j, θ j ≠ 0 ∧ ∀ l, N (θ l / θ j) ≤ 1 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, aux_sym_4537⟩ := Finset.exists_max_image Finset.univ (fun l => N (θ l)) ⟨i, Finset.mem_univ i⟩
  exact ⟨j, fun z => n (by simpa [z] using aux_sym_4537 i (Finset.mem_univ i)), fun l => by
    rw [map_div₀]; exact div_le_one_of_le₀ (aux_sym_4537 l (Finset.mem_univ l)) zero_le⟩
section
variable {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r))
def aux_sym_62 (l j : Fin r) : m.κ := e.symm (Fin.cons l fun _ => j)
def aux_sym_255 (A : Finset (Fin r)) (j : Fin r) : T.R := (∏ l ∈ A, m.z (aux_sym_62 e l j)) * m.z (aux_sym_62 e j j) ^ (r - A.card)
theorem of_finset_lem_107 (A : Finset (Fin r)) (j : Fin r) : T.aux_sym_235 r (aux_sym_255 e A j) := fun s x => by
  simp only [aux_sym_255, map_mul, map_prod, map_pow, aux_sym_4673, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (card_finset_fin_le A)]
variable {e} {θ : Fin r → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) {j : Fin r} (n : θ j ≠ 0)
include h n
theorem aux_eq_lem_2985 (i) : T.ev x (m.z i) = T.ev x (m.z (aux_sym_62 e j j)) * ∏ k, θ (e i k) / θ j := by
  obtain ⟨s, h⟩ := h
  simp only [h, aux_sym_62, Equiv.apply_symm_apply, Finset.prod_div_distrib, Fin.prod_univ_succ (fun k => θ (Fin.cons (α := fun _ => Fin r) _ _ k)),
    Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp; ring
theorem aux_ne_zero_lem_204 : T.ev x (m.z (aux_sym_62 e j j)) ≠ 0 := fun z => let ⟨i, k⟩ := m.aux_sym_1398 x; k (by rw [aux_eq_lem_2985 h n, z, zero_mul])
theorem aux_eq_lem_117 (l l') : T.ev x (m.z (aux_sym_62 e l l')) = T.ev x (m.z (aux_sym_62 e j j)) * (θ l / θ j * (θ l' / θ j) ^ a) := by
  rw [aux_eq_lem_2985 h n]
  simp only [aux_sym_62, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem aux_lem_13469 (A : Finset (Fin r)) (l) : T.ev x (aux_sym_255 e A l) =
    T.ev x (m.z (aux_sym_62 e j j)) ^ r * (∏ k ∈ A, θ k / θ j) * (θ l / θ j) ^ (a * r + (r - A.card)) := by
  obtain ⟨c, q⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le A)
  rw [aux_sym_255, map_mul, map_prod, map_pow, aux_eq_lem_117 h n l, Finset.prod_congr rfl fun k _ => aux_eq_lem_117 h n k l]
  generalize T.ev x (m.z (aux_sym_62 e j j)) = z
  rw [show r - A.card = c by omega, show z ^ r = z ^ (A.card + c) by rw [← q], show a * r = a * (A.card + c) by rw [← q]]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]; ring
theorem aux_sym_7790 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (N : ℂ →*₀ Γ) (u : ∀ l, N (θ l / θ j) ≤ 1) :
    (∀ i, N (T.ev x (m.z i)) ≤ N (T.ev x (m.z (aux_sym_62 e j j)))) ∧
      ∀ A l, N (T.ev x (aux_sym_255 e A l)) ≤ N (T.ev x (m.z (aux_sym_62 e j j))) ^ r * N (∏ k ∈ A, θ k / θ j) :=
  ⟨fun i => by rw [aux_eq_lem_2985 h n i, map_mul, map_prod]; exact mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => u _), fun A l => by
    rw [aux_lem_13469 h n, map_mul, map_mul, map_pow, map_pow]; exact mul_le_of_le_one_right' (pow_le_one' (u l) _)⟩
theorem iff_of_complex_lem_6 (V : ValuationSubring ℂ) (u : ∀ l, V.valuation (θ l / θ j) ≤ 1) (i) :
    (∀ i', V.valuation (T.ev x (m.z i')) ≤ V.valuation (T.ev x (m.z i))) ↔ ∀ k, V.valuation (θ (e i k) / θ j) = 1 := by
  have l := (aux_sym_7790 h n V.valuation.toMonoidWithZeroHom u).1
  refine .trans ⟨fun q => (l i).antisymm (q _), fun q i' => (l i').trans_eq q.symm⟩ ?_
  change V.valuation _ = V.valuation _ ↔ _
  rw [aux_eq_lem_2985 h n i, map_mul, mul_eq_left₀ ((map_ne_zero _).2 (aux_ne_zero_lem_204 h n)), map_prod, Finset.prod_eq_one_iff_of_le_one fun _ _ => u _]
  simp only [Finset.mem_univ, true_imp_iff]
end

theorem aux_lem_29370 : primeComplexDef_21 := by
  classical
  rintro T D D' o α C m ⟨d, h⟩ is
  obtain ⟨β, hb, aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_13270 h
  obtain ⟨a, e, v, cd, ch⟩ := is.aux_sym_7313
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (aux_sym_283 o α x) (e i j) := v
  have mem : ∀ x, aux_sym_283 o α x ∈ D'.X := fun x => h.2.1.2 _ (o.im.1.le ⟨x, rfl⟩)
  have ne := (C.base 3 three_pos dvd_rfl).1.model.ne
  refine ⟨fun y k => ?_, fun x => ⟨mem x, fun r => ⟨mem x, fun l l' => ?_⟩, fun x' => ⟨fun q => (o.im.2 _ _).1 ?_, by
    rintro ⟨s, rfl⟩; exact (aux_sym_2531 s x).symm⟩, fun p w => complex_iff_lem_33.trans ⟨fun ⟨c, k, b⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩⟩,
    fun d δ k => ?_, fun g δ x k => aux_eq_lem_8286 k x, fun N p t => ?_⟩
  · obtain ⟨x, q⟩ := o.im.1.ge (hb.2.1.2 y k)
    obtain rfl : aux_sym_283 o α x = y := (congrArg _ q).trans ((aux_lem_12298 α β y).symm.trans (by rw [aux_sym_6691, aux_lem_7875]))
    obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ k)
    refine ⟨(Units.mk0 _ (aux_ne_zero_lem_204 (v x) n))⁻¹ • x, aux_sym_2531 _ _, fun r i => ?_⟩
    rw [aux_sym_4673, aux_eq_lem_2985 (v x) n i, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (aux_ne_zero_lem_204 (v x) n)]
    exact prod_mem fun k _ => mem_algebraicClosure_iff.2 (r.2 _ _)
  · obtain ⟨j, n⟩ := Function.ne_iff.1 (ne _ (mem x))
    have := mem_algebraicClosure_iff.1 (div_mem (r (aux_sym_62 e l j)) (r (aux_sym_62 e l' j)))
    rwa [aux_eq_lem_117 (v x) n l, aux_eq_lem_117 (v x) n l', mul_div_mul_left _ _ (aux_ne_zero_lem_204 (v x) n), div_self n, one_pow, mul_one, mul_one,
      div_div_div_cancel_right₀ n] at this
  · simpa only [aux_sym_283, ← aux_lem_12298, aux_sym_8407, aux_lem_7875] using congrArg (aux_sym_79 β) q
  · obtain ⟨j, n, u⟩ := ne_zero_of_complex_lem_82 w.V.valuation.toMonoidWithZeroHom (ne _ (mem x))
    obtain ⟨A, k, c⟩ := ((ch c).1 k).2
    exact ⟨j, mem x, n, fun l => (w.V.valuation_le_one_iff _).1 (u l), A, k, fun l q => let ⟨i, s, t, z⟩ := c l q
      z ▸ (iff_of_complex_lem_6 (v x) n w.V u i).1 (b i s) t⟩
  · refine ⟨∑ l ∈ A, .single (aux_sym_62 e l j) 1 + .single (aux_sym_62 e j j) (m.e - A.card), (ch _).2 ⟨by
      rw [map_add, map_sum]
      simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.add_sub_cancel' (cd A k)], A, k, fun l q =>
      ⟨aux_sym_62 e l j, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp [aux_sym_62]⟩⟩, fun i s =>
        (iff_of_complex_lem_6 (v x) n w.V (fun l => (w.V.valuation_le_one_iff _).2 (u l)) i).2 ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · obtain ⟨l, q, rfl⟩ : ∃ l, w.V.valuation (C.θ 3 (aux_sym_283 o α x) l / C.θ 3 (aux_sym_283 o α x) j) = 1 ∧ i = aux_sym_62 e l j := by
        rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
        · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
          exact ⟨l, b l q, Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
        · exact ⟨j, by rw [div_self n, map_one], Finset.mem_singleton.1 (Finsupp.support_single_subset s)⟩
      rw [aux_sym_62, Equiv.apply_symm_apply]
      exact Fin.cases q fun _ => (congrArg _ (div_self n)).trans (map_one _)
  · obtain ⟨g, q⟩ := (o.inj.2 _).2 (aux_lem_5129 (aux_lem_5129 h k).choose_spec hb)
    exact ⟨g, by rw [q, ← Matrix.mul_assoc, aux_sym_6691, Matrix.one_mul]⟩
  · let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D'.aux_sym_5807 N, α * o.mat g = aux_sym_3395 γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, aux_lem_6207 b d⟩⟩,
      1, one_mem _, aux_lem_19186⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, aux_lem_25746 b⟩⟩
    obtain ⟨M, m1, -, aux_sym_1112⟩ := (aux_lem_290 D D' α (aux_lem_9989 h)).2 N p
    have l : m.AuxNs34 A := ⟨(o.op A).2 ⟨M, m1, fun g γ k q => (aux_sym_1112 γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩⟩, fun g ⟨γ, a, b⟩ =>
      (is.aux_sym_5807 g).2 ⟨γ, aux_sym_10111 t a, b⟩, ⟨fun n ⟨γ, a, b⟩ g => let ⟨δ, c, f⟩ := (is.aux_sym_5807 g).1 g.2
        ⟨_, aux_lem_26490 (mul_mem (mul_mem c (aux_sym_10111 t a)) (inv_mem c)) (by
          simpa only [Units.val_mul, mul_assoc] using aux_lem_22516 δ.mul_inv (aux_sym_8451 a)), aux_lem_6207 (aux_lem_6207 f b) (aux_lem_25746 f)⟩⟩⟩
    refine ⟨A, fun _ => Iff.rfl, l, fun q hq al aux_sym_3308 => ?_⟩
    obtain ⟨G, _, _, -, κ, aux_sym_6786, aux_sym_5336, cd, -⟩ := l.AuxNs334 ⊤
    haveI := Fact.mk hq
    obtain ⟨s, h_step_2333⟩ := exists_prime_orderOf_dvd_card' q (cd ▸ aux_sym_3308)
    obtain ⟨g, rfl⟩ := aux_sym_6786 s
    obtain ⟨γ, c, f⟩ := (is.aux_sym_5807 g).1 g.2
    obtain ⟨n, n1, aux_sym_6544⟩ := aux_sym_61 hq al (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ aux_sym_6933)
    exact n1 (h_step_2333 ▸ orderOf_dvd_of_pow_eq_one ((map_pow κ g n).symm.trans ((aux_sym_5336 _).2 ⟨_, aux_lem_26490 (pow_mem c n) aux_sym_6544, aux_eq_lem_12539 f n⟩)))

theorem aux_lem_21257 : complexDef_179 := by
  intro T D D' o α C m h is
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_lem_29370 T D D' o α C m h is
  obtain ⟨ζ, aux_sym_3384, mk⟩ := is.aux_sym_1274
  refine ⟨ζ, aux_sym_3384, fun σ y y' u N A z k p lv l c => ?_⟩
  obtain ⟨Φ, aux_sym_3644, aux_sym_403, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have aux_sym_5578 : ∀ {x x'}, T.aux_sym_8306 σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.aux_sym_961 i g (l.le a), aux_sym_403]
  have key : ∀ x x' v, C.AuxNs1714 σ (aux_sym_283 o α x) (aux_sym_283 o α x') v → aux_sym_2711 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.aux_sym_8306 σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (aux_lem_30736 b (aux_lem_4726 c))
    simpa [aux_sym_1362 fun i => (aux_sym_5578 q i).trans (e i).symm] using q
  refine ⟨Φ, aux_sym_3644, aux_sym_403, fun f r g a => aux_eq_lem_11073 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := aux_mem_lem_1806 aux_lem_419 (T := auxDef_13783 C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (aux_sym_6691 x').1
  obtain ⟨x, rfl, -⟩ := aux_sym_8407 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.aux_sym_5807 _).1 (inv_mem a)
  have aux_sym_7014 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [aux_sym_4673, ← aux_sym_5578 q i]
  rw [← aux_sym_2531 (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (aux_lem_30736 e c) aux_sym_7014 _ (m.aux_sym_7997.1 (l.aux_sym_472 ⊤ a (aux_sym_5613 r))).1, aux_eq_lem_303, aux_eq_lem_303]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (aux_lem_22516 γ.mul_inv (aux_lem_30736 e c)) (fun i => by rw [aux_eq_lem_3534 (inv_mem a), aux_eq_lem_3534 (inv_mem a), aux_sym_7014]) f r).symm
  rw [aux_eq_lem_8286 w, aux_eq_lem_8286 w, aux_eq_lem_2869, aux_eq_lem_2869]
  exact aux_lem_18143 ((aux_lem_419 _ (auxDef_13783 C) _ _ _ _ n).2.2.1 γ t).2 t

theorem norm_le_lem_71 (m : T.aux_sym_6412) {f : T.R} (d : T.aux_sym_235 1 f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x i, (∀ j, ‖T.ev x (m.z j)‖ ≤ ‖T.ev x (m.z i)‖) →
    ‖T.ev x f‖ ≤ c * ‖T.ev x (m.z i)‖ := by
  have k : ∀ a ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z), ∃ c : ℝ, ∀ x, (∀ j, ‖T.ev x (m.z j)‖ ≤ 1) → ‖T.ev x a‖ ≤ c := fun a h => by
    induction h using Algebra.adjoin_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact ⟨1, fun x q => q i⟩
    | algebraMap c => exact ⟨_, fun x _ => (congrArg _ ((T.ev x).commutes c)).le⟩
    | add a b _ _ i j => exact ⟨_, fun x q => by rw [map_add]; exact norm_add_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
    | mul a b _ _ i j => exact ⟨_, fun x q => by rw [map_mul]; exact norm_mul_le_of_le (i.choose_spec x q) (j.choose_spec x q)⟩
  obtain ⟨P, a, b, c⟩ := m.aux_decl_124 f
  choose B hB using fun n => k _ ((m.full _).1 (c n).1)
  refine ⟨max 1 (∑ n ∈ Finset.range P.natDegree, B n), by positivity, fun x i q => ?_⟩
  obtain ⟨j, n⟩ := m.aux_sym_1398 x
  have n' := (norm_pos_iff.2 n).trans_le (q j)
  have sc : ∀ a, T.aux_sym_235 1 a → ‖T.ev ((Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x) a‖ = ‖T.ev x a‖ / ‖T.ev x (m.z i)‖ := fun a d => by
    rw [show T.ev _ a = _ from d _ x]; simp [div_eq_inv_mul]
  rw [← div_le_iff₀ n', ← sc f d, le_max_iff, or_iff_not_imp_left, not_le]
  have q' := fun n => hB n _ fun j => (sc _ (m.aux_sym_7014 j)).trans_le (div_le_one_of_le₀ (q j) n'.le)
  generalize (Units.mk0 _ (norm_pos_iff.1 n'))⁻¹ • x = y at q'
  intro l
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, a.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg'] at b
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans l) P.natDegree)
  conv_lhs => rw [← norm_pow, ← map_pow, b, map_neg, norm_neg, map_sum, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun n t => ?_
  rw [map_mul, map_pow, mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul (q' n) (pow_le_pow_right₀ l.le (Finset.mem_range.1 t)) (by positivity) ((norm_nonneg _).trans (q' n))
theorem aux_sym_6640 (D : AuxStruct54) : ∃ d, aux_sym_10430 D D d 1 := by simpa only [show aux_sym_3395 (1 : aux_sym_5527 D.n).1 = 1 from aux_eq_lem_9070] using aux_exists_lem_302 (one_mem (D.aux_sym_5807 3))
theorem aux_sym_8097 (aux_sym_9439 : auxDef_13342) {D : AuxStruct54} (C : D.AuxNs171) : ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := aux_sym_9439 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨aux_sym_6640 D, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem norm_sum_eq_of_complex_lem_7 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (𝒯 : Finset (Finset κ)) {y y' : aux_sym_3583 D.n ℝ} (h : aux_sym_9078.aux_sym_5591 (θ y') (θ y)) {j : κ}
    (n : θ y' j ≠ 0) (u : ∀ l, nnnormHom (θ y' l / θ y' j) ≤ 1) : H.complexNormFinsetDef_15 D θ 𝒯 y = ∑ A ∈ 𝒯, ‖∏ l ∈ A, θ y' l / θ y' j‖ := by
  obtain ⟨s, s0, e⟩ := h
  have : ‖θ y'‖ = ‖θ y' j‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
    (div_le_one (norm_pos_iff.2 n)).1 ((norm_div _ _).symm.trans_le (u l))) (norm_le_pi_norm _ j)
  simp [H.complexNormFinsetDef_15, e, norm_smul, this, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

theorem aux_lem_11872 : auxDef_10669 := by
  intro dep fin aux_sym_9439 aux_sym_1704 aux_sym_4440 aux_sym_1028 D C
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 C
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := aux_sym_1028 T D D o 1 C m (aux_sym_6640 D) is
  obtain ⟨a, e, v, -⟩ := is.aux_sym_7313
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (aux_sym_283 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, c, q0, c0, hd⟩ := dep D _ _ _ B 2
  obtain ⟨n, M, 𝒜, M0, -, f1, f2⟩ := fin D q q0
  choose d hk using fun i => aux_exists_lem_317 ((f1 M M0 dvd_rfl).2.1.choose_spec.2 i).1.1
  choose g hg using fun i => aux_sym_5404 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => norm_le_lem_71 m (aux_lem_8148 (g := g t.1) (m.aux_sym_7014 t.2))
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ aux_sym_3129)
  obtain ⟨A₀, a0, -⟩ := B.model.aux_sym_4076 _ aux_sym_3129
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => aux_sym_4440 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (aux_sym_255 e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using aux_lem_10103 (of_finset_lem_107 e t.1 t.2) (aux_lem_17953 (m.aux_sym_7014 (aux_sym_62 e t.2 t.2)) (C.r 3)))
    (fun i => aux_lem_17953 (aux_lem_8148 (of_finset_lem_107 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (aux_sym_6691 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := ne_zero_of_complex_lem_82 nnnormHom (B.model.ne _ (aux_sym_6691 x).1)
      obtain ⟨j', n', u'⟩ := ne_zero_of_complex_lem_82 nnnormHom (B.model.ne _ (aux_sym_6691 (g i • x)).1)
      obtain ⟨A, k', aux_sym_4537⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (aux_sym_283 o 1 (g i • x)) l / C.θ 3 (aux_sym_283 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [norm_sum_eq_of_complex_lem_7 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (norm_sum_eq_of_complex_lem_7 _ ((B.sep _ (aux_sym_6691 (g i • x)).1 _ (k.1.2.2.2 _ (aux_sym_6691 x).1)).2
        ⟨δ, dl, (aux_lem_12298 _ _ _).trans (by rw [aux_sym_9087 _ _ x (hg i)]; exact aux_eq_lem_2869 _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ aux_sym_4537) 2))
      have aux_sym_1247 := (c2 (i, aux_sym_62 e j j) (g i • x) _ (aux_sym_7790 (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have aux_sym_2187 : ‖T.ev x (aux_sym_255 e t.1 t.2)‖ ≤ ‖T.ev x (m.z (aux_sym_62 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (aux_sym_283 o 1 x) k / C.θ 3 (aux_sym_283 o 1 x) j‖ := by
        exact_mod_cast (aux_sym_7790 (v x) n nnnormHom u).2 t.1 t.2
      have aux_sym_3490 : ‖_‖ ≤ ‖T.ev x (m.z (aux_sym_62 e j j))‖ := (aux_sym_7790 (v x) n nnnormHom u).1 (aux_sym_62 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.aux_sym_2867] at aux_sym_1247
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, aux_eq_lem_303, inv_inv, aux_lem_13469 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (aux_sym_2187.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) aux_sym_1247 _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (aux_sym_3490.trans aux_sym_1247) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have d0 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => (hk i).1
  refine ⟨_, d0, of_prime_lem_133 (aux_lem_9917 (of_complex_lem_823 key) (of_complex_lem_823 fun i => (aux_sym_1704 T m m).1 (g i))) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, aux_sym_7014⟩ : ∃ x, aux_sym_283 o 1 x = y ∧ T.ev x (m.z (aux_sym_62 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := aux_sym_8407 y hy
    exact ⟨(Units.mk0 _ (aux_ne_zero_lem_204 (v x) n))⁻¹ • x, aux_sym_2531 _ _, by simp [aux_sym_4673, aux_ne_zero_lem_204 (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := ne_zero_of_complex_lem_82 V.valuation.toMonoidWithZeroHom (B.model.ne _ (aux_sym_6691 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (aux_sym_283 o 1 (g i • x)) l / C.θ 3 (aux_sym_283 o 1 (g i • x)) j', aux_lem_15810 (hk i) d0 (Finset.dvd_prod_of_mem d (Finset.mem_univ i)), ?_⟩
  rw [← aux_sym_9087 _ _ x (hg i), ← (aux_sym_6691 _).2.2.2, ← (aux_sym_6691 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.aux_sym_1126 _ _ _ ▸ t)⟩⟩
  have aux_sym_529 := (V.valuation_le_one_iff _).2 (aux_mem_lem_769 (fun i => by rw [aux_eq_lem_2985 (v x) n, aux_sym_7014, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (aux_sym_62 e j' j')))).1 (by rw [aux_eq_lem_28]; exact m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 V _))))
  rw [aux_eq_lem_303, inv_inv] at aux_sym_529
  rw [map_mul, map_pow, aux_lem_13469 (v x) n, aux_sym_7014, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, aux_eq_lem_303, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((aux_sym_7790 (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' aux_sym_529 _))) 2)

end aux_sym_6671.aux_sym_7922
