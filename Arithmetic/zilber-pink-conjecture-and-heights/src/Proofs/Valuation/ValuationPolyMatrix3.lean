import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq20
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T aux_sym_6671.AuxNs64
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76 aux_sym_5458 AuxNs5212 aux_sym_9369)
variable {T : aux_sym_6157} {D D' E : AuxStruct54} {o : AuxNs895 T D} {m m' : T.aux_sym_6412} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem of_complex_lem_413 (a : m.aux_sym_3628 V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.aux_sym_2711 V A (t • x) x := ⟨a.aux_sym_303 (aux_lem_6361 V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact aux_lt_lem_1221 V i u
  have e := ring_hom_complex_eq_lem_5 f x 1
  rw [one_smul] at e
  rw [← e, ← ring_hom_complex_eq_lem_5, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (aux_mem_lem_769 a.1 (coeff_mem_lem_5 b j))) zero_le (k j)⟩
theorem aux_lem_29948 (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.aux_sym_2711 V A (s • g • x) (s' • x)) : m.aux_sym_2711 V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.aux_sym_1126, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (aux_iff_lem_218.1 c.2.1).2
  obtain ⟨i, r⟩ := aux_decl_429 k
  have e := c.2.2 _ (m.aux_le_lem_1756 le (m.aux_mem_lem_1810 V i))
  rw [aux_sym_4673 (s * s'⁻¹), aux_eq_lem_3534 a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((of_complex_lem_413 (c.2.1.smul a) e).2.2 f b)⟩
theorem aux_lem_26826 (i : m.AuxNs199 V m' g) (aux_sym_4629 : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.aux_sym_2711 V A x x') : m'.aux_sym_2711 V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.aux_sym_7997.2 ⟨fun a r => by
      rw [← aux_eq_lem_12397, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, aux_eq_lem_12397, (m'.aux_sym_7997.1 b).1 _ (aux_sym_4629 a r)], (m.aux_sym_7997.1 ((i.1 _).1 (by
        rw [aux_eq_lem_28]; exact m'.aux_sym_7997.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.aux_sym_7997.1 b).2⟩))).2⟩)
    rwa [aux_eq_lem_303, aux_eq_lem_303, inv_inv] at this⟩
theorem aux_lem_11085 {α : aux_sym_9930 D'.n D.n ℚ} {γ : aux_sym_5527 D.n} (h : aux_sym_10430 D D' d α) (a : γ ∈ D.aux_sym_5807 (M * d ^ 2)) :
    ∃ γ' ∈ D'.aux_sym_5807 M, α * aux_sym_3395 γ.1 = aux_sym_3395 γ'.1 * α := by
  obtain ⟨β, k, aux_sym_5336, aux_sym_5555⟩ := aux_eq_lem_13270 h
  obtain ⟨A, eA⟩ := aux_lem_9608 h
  obtain ⟨B, eB⟩ := aux_lem_9608 k
  choose Z aux_sym_5944 using aux_sym_8451 a
  have e0 : aux_sym_3395 γ.1 = 1 + ((M : ℚ) * d ^ 2) • aux_sym_3395 (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : aux_sym_3395 (1 + (M : ℤ) • (A * (of Z * B))) = α * (aux_sym_3395 γ.1 * β) := by
    rw [aux_eq_lem_3650, aux_eq_lem_1477, aux_eq_lem_10355, Int.cast_natCast, aux_eq_lem_7136, aux_eq_lem_7136, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, aux_sym_5555, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := aux_lem_24660 (M := M) (e ▸ aux_lem_9989 (aux_lem_5129 (aux_lem_5129 k (aux_exists_lem_302 a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_5336, Matrix.mul_one]⟩
theorem aux_mem_lem_1071 {α : aux_sym_9930 D'.n D.n ℚ} {β : aux_sym_9930 E.n D.n ℚ} {δ : aux_sym_9930 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : aux_sym_10430 D' E d δ)
    (l : AuxNs5727 o α (M * d ^ 2) A) (l' : AuxNs5727 o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := aux_lem_11085 k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem aux_lem_9959 (c2 : F.aux_sym_2246) : auxDef_13982 := fun _ _ a _ b => aux_sym_2962.AuxNs5054.aux_decl_202 c2 a b

theorem aux_lem_11717 : auxDef_13364 := by
  classical
  intro aux_sym_1524 aux_sym_1033 aux_sym_4565 aux_sym_9439 sg fr ta bv h2 aux_sym_1028 aux_sym_6691 aux_sym_1403 aux_sym_6786 aux_sym_6253 dl S D D'
  have aux_sym_2926 : ∀ D D' : AuxStruct54, aux_sym_3372 fun p V => ∀ h d α y, aux_sym_10430 D D' d α → aux_sym_9507 (S.C D) y → auxDef_8790 (p := p) ⟨V, h⟩ (S.C D) y →
      auxDef_8790 (p := p) ⟨V, h⟩ (S.C D') (aux_sym_79 α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine of_prime_lem_133 (aux_lem_9917 (aux_sym_6253 D (S.C D)) (aux_lem_9917 k (aux_mem_lem_972 D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have aux_sym_838 := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ aux_sym_10951 (S.C D) (3 * d ^ 2) y)) _ (aux_lem_13670 aux_sym_1524 aux_sym_1403 e q (Finset.mem_insert_self _ _)
      (aux_lem_2618 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := aux_exists_lem_509 aux_sym_1524 aux_sym_838 (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact aux_lem_30736 (aux_lem_29374 aux_sym_4565 n' n aux_sym_838) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, aux_sym_10430 D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : aux_sym_360 p) {N}, AuxStruct77 m v.V p →
      N ∈ auxDef_501 D'.n p → 3 ∣ N → ∃ A, AuxNs5727 o α N A ∧ m.AuxNs34 A ∧ m.aux_sym_9612 v.V A ∧ ∀ x x', aux_sym_5458 v C N 0 (aux_sym_283 o α x) (aux_sym_283 o α x') ↔
        ∃ s s' : ℂˣ, m.aux_sym_2711 v.V A (s • x) (s' • x') := fun h is p v N aux_sym_1573 al t =>
    let ⟨A, a, b, c⟩ := (aux_sym_1028 _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ aux_sym_1573 A b (c p aux_sym_1573.1 al)
    ⟨A, a, b, e, aux_sym_6691 _ _ _ _ _ _ _ h is p v N A aux_sym_1573 al.1 t a e⟩
  have t1 : aux_sym_3372 fun p V => ∀ h, ∀ M ∈ auxDef_501 D.n p, AuxNs5212 (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 (S.C D)
    obtain ⟨c1, -, aux_sym_10146, -⟩ := aux_sym_1028 T D D o 1 _ m (aux_sym_6640 D) is
    refine of_prime_lem_133 (aux_lem_9917 (sg T m o.can.1) (aux_mem_lem_972 D.n three_pos)) fun p V _ _ ⟨aux_sym_1573, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (aux_sym_6640 D) is ⟨V, h⟩ aux_sym_1573 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.aux_sym_5807 g).symm
    obtain ⟨A, l, n, aux_sym_4369, k⟩ := lv (aux_sym_6640 D) is ⟨V, h⟩ aux_sym_1573 (aux_lem_24486 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, AuxNs6498.aux_decl_38 (aux_sym_3395 γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p aux_sym_1573 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.aux_sym_5807 g).1 a
      exact ⟨γ, b, aux_sym_653 e x ▸ (k _ _).2 ⟨s, s', T.aux_sym_1126 g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := aux_sym_10146 _ _ (aux_exists_lem_302 a).choose_spec
      have b := (is.aux_sym_5807 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((aux_sym_653 e x).symm ▸ sp)
      exact aux_mem_lem_1964 l e ((fr T m V p aux_sym_1573 A).1 n.op n.le aux_sym_4369 g b _ (aux_lem_29948 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : aux_sym_3372 fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → auxDef_8790 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact of_prime_lem_133 (aux_lem_9917 k (aux_mem_lem_972 D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := aux_sym_6786 D (S.C D) y p ⟨V, h⟩ (((aux_sym_1033 D).2.1 y i).2 z) hp; a h s y (u Q b)
  have aux_sym_9222 : aux_sym_3372 fun p V => ∀ h d α, aux_sym_10430 D D' d α → (∀ y, auxDef_8790 (p := p) ⟨V, h⟩ (S.C D) y → auxDef_8790 (p := p) ⟨V, h⟩ (S.C D') (aux_sym_79 α y)) ∧
      ∀ M ∈ auxDef_501 D.n p, d ∈ auxDef_501 D.n p → ∀ y y', aux_sym_5458 (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        aux_sym_5458 (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (aux_sym_79 α y) (aux_sym_79 α y') := by
    by_cases ex : ∃ α d, aux_sym_10430 D D' d α
    swap
    · exact aux_lem_20271 fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : AuxStruct54, aux_sym_9930 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := aux_sym_9439 D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨aux_sym_6640 D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := aux_sym_1028 T D D o 1 _ m (aux_sym_6640 D) is
    obtain ⟨-, h_step_50428, -⟩ := aux_sym_1028 T D D' o α₀ _ m' h₀ is'
    refine of_prime_lem_133 (aux_lem_9917 (aux_lem_9917 (sg T m o.can.1) (sg T m' o.can.1)) (aux_lem_9917 (aux_lem_9917 (aux_sym_2926 D D') (aux_sym_2926 D' D)) (aux_mem_lem_972 D.n three_pos)))
      fun p V _ _ ⟨⟨aux_sym_1573, aux_sym_8178⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := aux_eq_lem_13270 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := aux_eq_lem_13270 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (aux_lem_5129 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : aux_sym_5046 D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : aux_sym_5046 D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g aux_sym_1573 fun x r a => ((h_step_50428 _).2.2.2 p ⟨V, h⟩).2 ((aux_eq_lem_8286 e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ aux_sym_8178 fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((aux_eq_lem_8286 e2 x).symm ▸ f' h d β _ k' ((h_step_50428 x).2.1 r)
      (((h_step_50428 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.aux_sym_3628 V (s • x)) ↔ ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.aux_sym_1126 g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.aux_sym_1126, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact aux_eq_lem_8286 e1 x ▸ ((h_step_50428 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (aux_lem_9989 k).2.1
    obtain ⟨A, l, n1, aux_sym_4369, aux_sym_7635⟩ := lv (aux_sym_6640 D) is ⟨V, h⟩ aux_sym_1573 (aux_lem_24486 (aux_lem_24486 a3 al) (aux_lem_21119 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', aux_sym_6544, -, aux_sym_4725⟩ := lv h₀ is' ⟨V, h⟩ aux_sym_8178 (n ▸ aux_lem_24486 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', aux_sym_1186, et', -⟩ := lv h₀ is' ⟨V, h⟩ aux_sym_8178 (n ▸ aux_lem_24486 a3 (aux_lem_21119 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (aux_sym_7635 x x').1 sp
    rw [← aux_eq_lem_8286 e1, ← aux_eq_lem_8286 e1]
    refine (aux_sym_4725 _ _).2 ⟨s, s', ?_⟩
    rw [← T.aux_sym_1126, ← T.aux_sym_1126]
    exact aux_lem_26826 (h2 T m m' V p g A B o.can.1 aux_sym_1573 aux_sym_8178 n1.le aux_sym_1186.le aux_sym_4369 et' (fun a r => aux_sym_6544.le (aux_mem_lem_1071 e1 k l l' a r))
      (by simpa only [inv_inv] using aux_mem_lem_1071 e2 k' l'' is.aux_sym_5807) q) (aux_mem_lem_1071 e1 k l l') c
  obtain ⟨N, a, b⟩ := aux_lem_9917 t1 (aux_lem_9917 t2 aux_sym_9222)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨aux_sym_8407 v.lt M al, fun d ad α y y' k => (aux_sym_5404 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (aux_sym_5404 v.lt d α k).1 y, aux_sym_6691 v.lt⟩

end aux_sym_6671.aux_sym_7922
