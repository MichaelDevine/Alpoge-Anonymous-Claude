import Proofs.Matrix.MatrixRingHomAlgHomDefs
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.IntermediateField.IntermediateFieldPadicMvpolyEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9015
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.AuxNs462.T
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_10576)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {j M w p : ℕ} {f : T.R} {a : W.F} {x : T.X} {y : aux_sym_3583 D.n ℝ} {B : Subgroup T.G} {v : aux_sym_360 p}

theorem aux_mem_lem_2020 (o : AuxNs895 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem eq_of_complex_lem_887 (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 x _).2 ⟨c, rfl⟩).symm
theorem complex_eq_lem_520 (o : AuxNs895 T D) (x : T.X) : ∃ c : ℂˣ, x = c • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2020 o x)).1
theorem aux_lem_21797 (x : T.X) : aux_sym_7922.aux_sym_283 (D' := D) o 1 x = o.pr x := aux_lem_7875 _
theorem aux_lem_22235 (k : m.κ) (j : ℕ) : T.aux_sym_235 j (m.z k ^ j) := by simpa using aux_lem_17953 (m.aux_sym_7014 k) j
theorem aux_sym_4673 (c : ℂˣ) (x : T.X) (k : m.κ) : T.ev (c • x) (m.z k) = c * T.ev x (m.z k) := (m.aux_sym_7014 k c x).trans (by rw [pow_one])
theorem aux_lem_14386 (h : auxDef_8790 v C y) (n : C.θ 3 y i ≠ 0) (k : ∀ l, C.θ 3 y l / C.θ 3 y i ∈ v.V) : AuxStruct76 v C i y := by
  obtain ⟨i', a, n', b, E, c, d⟩ := h
  refine ⟨a, n, k, E, c, fun l q => ?_⟩
  rw [← div_mul_div_cancel₀ n', map_mul, d l q, one_mul]
  exact (aux_iff_lem_1376 _ (k i')).2 fun r => ((aux_sym_236 _).1 r).elim (div_ne_zero n' n) fun z => z (by rw [inv_div]; exact b i)
section
variable (L : aux_sym_7922.AuxNs5727 (D' := D) o 1 M B) (M0 : 0 < M) (wt : AuxStruct23.aux_sym_7418 D M (C.θ M) w)
include L M0 wt
theorem aux_lem_12619 (fx : f ∈ T.aux_sym_35 B) (d : T.aux_sym_235 (w * j) f) : ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous (T.k * j) ∧
    ∀ y ∈ D.X, T.ev (o.sec y) f = eval (C.θ M y) P := (wt.2 _ _).1 (by
  rw [mul_left_comm]
  exact (o.aux_sym_4243 M _ _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ h e => fx a ((L a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩)
theorem aux_sym_5351 {P : MvPolynomial _ ℂ} (h : P.IsHomogeneous T.k) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R),
    (∀ e, g e ∈ T.aux_sym_35 B) ∧ ∀ y ∈ D.X, ∀ u : ℂˣ, ∑ e, c e * T.ev (u • o.sec y) (g e) = u ^ w * eval (C.θ M y) P := by
  obtain ⟨l, c, g, a, b⟩ := (o.aux_sym_4243 M w _ M0).1 (mul_comm w _ ▸ (wt.2 _ fun y => eval (C.θ M y) P).2 ⟨P, h, fun _ _ => rfl⟩)
  refine ⟨l, c, g, fun e r k => ?_, fun y k u => ?_⟩
  · obtain ⟨γ, q, z⟩ := (L r).1 k
    exact (a e).2 r γ q (by simpa using z)
  · rw [b y k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (congrArg _ ((a e).1 u _)).trans (mul_left_comm _ _ _)
end
theorem eq_of_ring_hom_lem_389 (ψ : W.F ≃+* T.F) {k : m.κ} (n : m.z k ≠ 0) (d : T.aux_sym_235 j f) : ∃ a, T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f := by
  obtain ⟨b, e⟩ := (T.aux_sym_1453 _).2 ⟨j, f, _, d, aux_lem_22235 k j, rfl⟩
  exact ⟨ψ.symm b, by rw [ψ.apply_symm_apply, e, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _ aux_injective_lem_259).2 n))]⟩
theorem aux_lem_100 {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N) (j : Fin W.n) : ∃ E ∈ C.𝒯 3,
    ∏ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (∏ l ∈ insert (W.i j) E, W.f (W.i j) l)⁻¹ ∈ W.S j := by
  obtain ⟨E, hE, aux_sym_3308⟩ := A.aux_eq_lem_16425 j
  have aux_sym_4494 : ∀ l ∈ insert (W.i j) E, W.f (W.i j) l ≠ 0 ∧ (W.f (W.i j) l)⁻¹ ∈ W.S j := fun l h => by
    obtain ⟨P, z⟩ := aux_sym_3308 l (Finset.mem_insert.1 h)
    have z : W.h (W.i j) j 1 = W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P := by rw [aux_sym_1752.h, z, eval₂_mul, eval₂_X]; rfl
    have n := mul_ne_zero_iff.1 (z.symm.trans_ne (A.gen j).2.1)
    have := mul_mem (A.aux_sym_9409.1 le_rfl).2.2 (aux_lem_80 A.aux_mem_lem_64 (A.aux_mem_lem_1739 (j := j)) P)
    rw [z, mul_inv, inv_mul_cancel_right₀ n.2] at this
    exact ⟨n.1, this⟩
  exact ⟨E, hE, Finset.prod_ne_zero_iff.2 fun l h => (aux_sym_4494 l h).1, by
    rw [← Finset.prod_inv_distrib]; exact prod_mem fun l h => (aux_sym_4494 l h).2⟩
variable (t : aux_sym_5232 o m ε W ψ)
include t
theorem aux_sym_378 (x : T.X) : ∃ c ≠ 0, ∀ k, T.ev x (m.z k) = c * C.θ 3 (o.pr x) (ε k) := by
  obtain ⟨a, h⟩ := t.is.2.1.2
  obtain ⟨c, e⟩ := complex_eq_lem_520 o x
  have u : ∀ k, T.ev x (m.z k) = c * a * C.θ 3 (o.pr x) (ε k) := fun k => by rw [mul_assoc, ← h _ (aux_mem_lem_2020 o x), ← aux_sym_4673, ← e]
  obtain ⟨q, k, b⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨l, r⟩ := Finsupp.support_nonempty_iff.2 fun z : q = 0 => m.aux_sym_9719.1.ne' (by rw [← m.aux_sym_9719.2 q k, z, map_zero])
  exact ⟨_, left_ne_zero_of_mul (u l ▸ b l r), u⟩
theorem aux_iff_lem_1296 (x : T.X) : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := by
  obtain ⟨c, n, h⟩ := aux_sym_378 t x
  simp [h, n]
theorem aux_eq_lem_7650 (x : T.X) (k : m.κ) : T.ev x (m.z k) / T.ev x (m.z (ε.symm i)) = C.θ 3 (o.pr x) (ε k) / C.θ 3 (o.pr x) i := by
  obtain ⟨c, n, h⟩ := aux_sym_378 t x
  rw [h, h, mul_div_mul_left _ _ n, ε.apply_symm_apply]
theorem aux_sym_3046 (i : Fin (C.r 3)) : T.φ (ψ (W.ζ 1 i)) * T.ι T.ν = T.ι (m.z (ε.symm i)) := by simpa using t.aux_sym_10622 1 i
theorem aux_lem_10239 : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  rw [← map_ne_zero_iff _ (aux_injective_lem_259 (T := T)), ← aux_sym_3046 t]
  simp [T.aux_sym_5277.1]
theorem aux_sym_10745 (n : W.ζ 1 i ≠ 0) (g : T.G) (l : Fin (C.r 3)) :
    T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) * T.ι (m.z (ε.symm i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) := by
  rw [← t.aux_sym_10622, ← aux_sym_3046 t, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ n]
theorem aux_sym_1686 {k : m.κ} (d : T.aux_sym_235 j f) (e : T.φ (ψ a) * T.ι (m.z k) ^ j = T.ι f) (n : T.ev x (m.z k) ≠ 0) :
    W.aux_sym_9184 (o.pr x) a (T.ev x f / T.ev x (m.z k) ^ j) :=
  have b : ∀ f, f ∈ T.aux_sym_35 ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  (t.ev x a _).2 ⟨j, f, b _, _, b _, d, aux_lem_22235 k j, by simp [n], by rwa [map_pow], by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)]⟩
theorem aux_sym_7313 (S : Subring T.R) (z : ∀ k, m.z k ∈ S) {E} (h : E ∈ C.𝒯 3) : m.z (ε.symm i) ∈ aux_sym_4569 S (∏ l ∈ insert i E, m.z (ε.symm l)) ∧
    ∃ c ∈ m.χ, m.aux_sym_176 c ∈ aux_sym_4569 S (∏ l ∈ insert i E, m.z (ε.symm l)) := by
  obtain ⟨n, e, h1, h2, h3⟩ := t.is.1.aux_sym_7313
  have u : ∀ l ∈ insert i E, m.z (ε.symm l) ∈ aux_sym_4569 S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q =>
    ⟨1, _, prod_mem fun _ _ => z _, (pow_one _).trans (Finset.mul_prod_erase _ _ q).symm⟩
  have u' : ∀ l ∈ insert i E, ∀ r, m.aux_sym_176 (.single (e.symm fun _ => l) r) ∈ aux_sym_4569 S (∏ l ∈ insert i E, m.z (ε.symm l)) := fun l q r => by
    obtain ⟨N, b, c, d⟩ := mul_mem (u i (E.mem_insert_self i)) (pow_mem (u l q) (n + 1))
    rw [show m.aux_sym_176 (.single _ r) = _ ^ r from Finsupp.prod_single_index (h := fun i j => m.z i ^ j) (pow_zero _)]
    refine (aux_sym_4569 S _).pow_mem ⟨N, (∏ r, m.z (ε.symm (e (ε.symm i) r))) * b, mul_mem (prod_mem fun _ _ => z _) c, ?_⟩ r
    rw [d, ← mul_assoc]
    refine congrArg (· * b) (aux_eq_lem_11073 fun x => ?_)
    obtain ⟨c, -, k⟩ := aux_sym_378 t x
    obtain ⟨c', k'⟩ := h1 x
    rw [map_mul, map_mul, k', k' (e.symm _), map_pow, map_prod]
    simp only [k, aux_lem_7875, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have ad : ∀ a b, m.aux_sym_176 (a + b) = m.aux_sym_176 a * m.aux_sym_176 b := fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _
  refine ⟨u i (E.mem_insert_self i), ∑ l ∈ E, .single (e.symm fun _ => l) 1 + .single (e.symm fun _ => i) (m.e - E.card),
    (h3 _).2 ⟨by simp [h2 E h, -Finsupp.single_tsub], E, h, fun l q => ⟨e.symm fun _ => l, ?_, 0, by simp⟩⟩, ad _ _ ▸ mul_mem (Finset.sum_induction _
      (m.aux_sym_176 · ∈ aux_sym_4569 S _) (fun a b r r' => ad a b ▸ mul_mem r r') (one_mem _) fun l q => u' l (Finset.mem_insert_of_mem q) 1)
        (u' i (E.mem_insert_self i) _)⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finset_sum_apply, ← Finset.add_sum_erase _ _ q]
  simp
theorem aux_mem_lem_132 (lv : AuxNs1460 M) (L : aux_sym_7922.AuxNs5727 (D' := D) o 1 M B) {g} (hg : aux_sym_5701 v C M i g) : ∃ (ι : Type) (_ : Finite ι) (u : ι → T.R),
    (∀ a, u a ∈ T.aux_sym_35 B) ∧ aux_sym_10140 u (m.z (ε.symm i)) fun x => g (o.pr x) := by
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  choose r c u fx ev using fun a : Fin (C.r M) × Fin (C.r M) => aux_sym_5351 (P := X a.2 ^ (T.k - 1) * X a.1) L lv.1 wt (by
    simpa [Nat.sub_add_cancel T.kpos] using ((isHomogeneous_X ℂ a.2).pow (T.k - 1)).mul (isHomogeneous_X ℂ a.1))
  refine ⟨Σ a, Fin (r a), inferInstance, fun a => u a.1 a.2, fun a => fx a.1 a.2, fun x₀ k => ?_⟩
  obtain ⟨d, P, Q, a, a', b, b'⟩ := hg.2 _ (aux_mem_lem_2020 o x₀) ((aux_iff_lem_1296 t _).1 k)
  obtain ⟨l₀, z⟩ := Function.ne_iff.1 ((C.base M lv.1 lv.2).1.model.ne _ (aux_mem_lem_2020 o x₀))
  obtain ⟨Λ, h⟩ : ∃ Λ : _ → MvPolynomial (Σ a, Fin (r a)) ℂ, ∀ x, ∃ e : ℂˣ, ∀ l, aeval (fun a => T.ev x (u a.1 a.2)) (Λ l) =
      e ^ w * C.θ M (o.pr x) l₀ ^ (T.k - 1) * C.θ M (o.pr x) l := ⟨fun l => ∑ e, .C (c (l, l₀) e) * X ⟨(l, l₀), e⟩, fun x =>
    (complex_eq_lem_520 o x).imp fun e k l => by simpa [← k, mul_assoc] using ev (l, l₀) _ (aux_mem_lem_2020 o x) e⟩
  choose e h using h
  refine ⟨aeval Λ P, aeval Λ Q, ?_, fun x k => ?_⟩ <;> simp only [comp_aeval_apply, h]
  · rw [aeval_eq_eval, aux_sym_5205 a']
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (e _).ne_zero) (pow_ne_zero _ z))) b
  · rw [aeval_eq_eval, aux_sym_5205 a, aux_sym_5205 a', ← b' _ (aux_mem_lem_2020 o x) ((aux_iff_lem_1296 t _).1 k), mul_left_comm]
theorem aux_sym_7285 (aux_sym_1028 : aux_sym_7922.primeComplexDef_21) (h : m.aux_sym_3628 v.V x) : auxDef_8790 v C (o.pr x) := by
  simpa only [aux_lem_21797] using (((aux_sym_1028 T D D o 1 C m ⟨1, aux_lem_5485⟩ t.is.1).2.1 x).2.2.2 p v).1 ⟨1, by rwa [one_smul]⟩
variable (aux_sym_1028 : aux_sym_7922.primeComplexDef_21) (aux_sym_3798 : auxDef_4049) {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
include aux_sym_1028 aux_sym_3798 A
theorem aux_sym_2759 (v : aux_sym_360 p) : aux_sym_6522 (AuxNs635.aux_sym_2759 (W := W) (N := N) (v := v)) := fun M i lv b hb => by
  by_cases n : W.ζ 1 i = 0
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩, fun y h k => (((A.reg y h i).1 k).1 n).elim⟩
  obtain ⟨B, L, q, -⟩ := (aux_sym_1028 T D D o 1 C m ⟨1, aux_lem_5485⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨j, f, hf, d, e⟩ := ((aux_sym_3798 D C s K T o m ε W ψ l H N t v.V i n b).2.2 M B lv L).1 hb
  have z : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → T.ev (o.sec y) (m.z (ε.symm i)) ≠ 0 := fun y h k => (aux_iff_lem_1296 t _).2 (by rwa [(o.sc y h).1])
  refine ⟨fun y => T.ev (o.sec y) f / T.ev (o.sec y) (m.z (ε.symm i)) ^ j, ⟨fun y c => ?_, fun y₀ h k => ?_⟩,
    fun y h k => by simpa only [(o.sc y h).1] using aux_sym_1686 t d e (z y h k)⟩
  · have := m.aux_mem_lem_276 (T.ev ((Units.mk0 _ (z y c.1 c.2.1))⁻¹ • o.sec y) : T.R →+* ℂ) v.V (m.aux_mem_lem_930 fun k => by
      rw [aux_sym_4673, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_inv_mul, aux_eq_lem_7650 t, (o.sc y c.1).1]; exact c.2.2.1 _) (m.aux_sym_7997.1 hf).2
    rwa [RingHom.coe_coe, show T.ev _ f = _ * T.ev _ f from d _ _, Units.val_inv_eq_inv_val, inv_pow, ← div_eq_inv_mul] at this
  obtain ⟨w, wt⟩ := (C.base M lv.1 lv.2).1.full
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have aux_sym_403 : m.z (ε.symm i) ∈ aux_sym_4831 B := fun g a => m.aux_sym_961 _ g (q.le a)
  obtain ⟨P, a, b⟩ := aux_lem_12619 (j := j) L lv.1 wt (mul_mem (pow_mem aux_sym_403 (w * j)) (m.aux_sym_7997.1 hf).1) (add_one_mul w j ▸ aux_lem_10103 (aux_lem_22235 _ _) d)
  obtain ⟨Q, a', b'⟩ := aux_lem_12619 (j := j) L lv.1 wt (pow_mem aux_sym_403 _) (aux_lem_22235 _ _)
  refine ⟨_, P, Q, a, a', b' y₀ h ▸ by simp [z y₀ h k], fun y h k => ?_⟩
  have := z y h k
  rw [← b y h, ← b' y h, map_mul, map_pow, map_pow, add_one_mul, pow_add]
  field_simp
theorem aux_sym_3268 (aux_sym_2620 : aux_sym_67.complexSumDef_27) (aux_sym_1573 : AuxNs64.AuxStruct77 m v.V p) (up : aux_sym_10408 m v.V)
    (aux_sym_4369 : ∀ (M : ℕ) B, M.Coprime p → aux_sym_7922.AuxNs5727 (D' := D) o 1 M B → m.AuxNs34 B → m.aux_sym_9612 v.V B) :
    aux_sym_6522 (AuxNs635.aux_sym_3268 (W := W) (N := N) (v := v)) := fun M j g lv aux_sym_1175 hg => by
  have n := A.aux_sym_1398 j
  obtain ⟨B, L, q, -⟩ := (aux_sym_1028 T D D o 1 C m ⟨1, aux_lem_5485⟩ t.is.1).2.2.2.2 M lv.1 lv.2
  obtain ⟨ι, _, u, fx, lq⟩ := aux_mem_lem_132 t lv L hg
  obtain ⟨E, hE, aux_sym_4494, h_step_45513⟩ := aux_lem_100 A j
  obtain ⟨d₀, c, hc, d₁⟩ := aux_sym_7313 (i := W.i j) t (m.A v.V ⊤) (m.aux_mem_lem_1810 _) hE
  have aux_sym_5989 : T.aux_sym_235 (insert (W.i j) E).card (∏ l ∈ insert (W.i j) E, m.z (ε.symm l)) := fun e x => by
    simp only [map_prod, aux_sym_4673, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, r, a, b, hb, e⟩ := aux_sym_110 aux_sym_2620 aux_sym_1573 q.op q.le (aux_sym_4369 M B aux_sym_1175 L q) fx lq (fun e x => by simp [eq_of_complex_lem_887])
    (up _ ((aux_lem_10239 t).1 n)) (fun x h z => hg.1 _ (aux_lem_14386 (aux_sym_7285 t aux_sym_1028 h)
      ((aux_iff_lem_1296 t _).1 fun k => by simp [k] at z) fun l => by
        rw [← ε.apply_symm_apply l, ← aux_eq_lem_7650 t, div_eq_mul_inv]; exact mul_mem (h.1 _) (inv_mem' _ z.not_lt))) hc aux_sym_5989 d₀ d₁
  choose b' e' using fun l => eq_of_ring_hom_lem_389 ψ ((aux_lem_10239 t).1 n) (hb l).2
  refine ⟨r, a, fun l => ⟨b' l * _ ^ k, mul_mem (le_sup_right (a := W.S j) (((aux_sym_3798 D C s K T o m ε W ψ _ H N t v.V _ n _).2.2 M B lv L).2
    ⟨_, _, (hb l).1, (hb l).2, e' l⟩)) (pow_mem (le_sup_left (a := W.S j) h_step_45513) k)⟩, fun y η h => ?_⟩
  obtain ⟨x, rfl⟩ := o.im.1.ge h.aux_sym_208
  have le : W.S j ≤ W.L (o.pr x) := le_sup_left.trans h.le
  have z := (aux_iff_lem_1296 t x).2 (A.aux_ne_zero_lem_1060 h.aux_sym_208 le)
  have u := aux_sym_1686 t (a := ∏ l ∈ insert (W.i j) E, W.f (W.i j) l) aux_sym_5989 (by
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by simpa [aux_sym_1752.f] using aux_sym_10745 t n 1 l) z
  have z' := u.aux_sym_82 aux_sym_4494 (le h_step_45513)
  have h_step_48239 := (div_ne_zero_iff.1 z').1
  refine mul_left_cancel₀ (pow_ne_zero k h_step_48239) ((e x).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(h _).aux_lem_361 ((aux_sym_1686 t (hb l).2 (e' l) z).mul ((A.aux_decl_130 u z').pow k)), inv_div, div_pow, pow_mul]
  field_simp

end aux_sym_6671.aux_sym_2206.aux_sym_9015
