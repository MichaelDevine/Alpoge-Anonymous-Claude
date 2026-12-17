import Proofs.IntermediateField.IntermediateFieldValuationDerivation57
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe11

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2926.C
open IntermediateField Set aux_sym_9017 AuxNs5267.aux_sym_2504.J MvPolynomial
open aux_sym_10583 (Over)
variable {k K S σ τ ρ : Type} [Field k] [Field K] [Field S] [Algebra k K] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {O : ValuationSubring K} {u h : σ → K} {E D' : σ → Derivation k K K} {i : σ} {π g : K} {m : ℕ}

theorem aux_sym_1897 (m : ℕ) : m - m ⌈/⌉ 1 = 0 := by simp
theorem aux_lem_17597 (m : ℕ) : m + 1 - (m + 1) ⌈/⌉ (m + 1) = m := by
  have := smul_ceilDiv (β := ℕ) (Nat.succ_pos m) 1
  rw [smul_eq_mul, mul_one] at this
  rw [this, Nat.add_sub_cancel]
theorem aux_lem_635 (p : AuxNs2909 O π) {γ : O.ValueGroup} {c : ℕ} (a : aux_sym_6738 E O m (g * π ^ (m - c)) γ) : aux_sym_6738 E O m (g * π ^ m) γ := by
  have := a.smul (g' := π ^ (m - (m - c))) (γ' := γ) (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' p.2.1.le _))
  rwa [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.sub_le m c)] at this
theorem aux_lem_438 (p : AuxNs2909 O π) {a : K} (n : a ∉ O) : O.valuation (a * π)⁻¹ ≤ 1 := by
  have a1 := not_le.1 (mt (O.valuation_le_one_iff a).1 n)
  have := p.2.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ a1)
  rw [mul_inv, map_mul, map_inv₀ _ π, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ this zero_le'
theorem aux_lem_13915 (p : AuxNs2909 O π) {a : K} (n : a ∉ O) (b : aux_sym_6738 E O (m + 1) (a * (g * π ^ (m + 1))) 1) : aux_sym_6738 E O (m + 1) (g * π ^ m) 1 := by
  have a0 : a ≠ 0 := fun z => n (z ▸ O.zero_mem)
  have := p.1
  convert b.smul ((mul_one _).trans_le (aux_lem_438 p n)) using 1
  field_simp
  ring
theorem aux_lem_9461 {ι : Type} [Fintype ι] {x : ι → K} (a : aux_sym_6738 E O m g (ht x O)⁻¹) (j : ι) : aux_sym_6738 E O m (x j * g) 1 :=
  a.smul (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (aux_le_lem_7029 x O j) zero_le')
theorem aux_lem_566 {ι : Type} [Fintype ι] {x : ι → K} (a : aux_sym_6738 E O m g (ht x O)⁻¹) : aux_sym_6738 E O m g 1 := a.mono (inv_le_one_of_one_le₀ (aux_le_lem_338 x O))
theorem aux_eq_lem_8520 (f : AuxStruct153 u E) : aux_sym_7980 E u = 1 := by
  rw [aux_sym_7980, show (Matrix.of fun a b => E a (u b)) = 1 from Matrix.ext fun a b => (f.dual a b).trans Matrix.one_apply.symm, Matrix.det_one]
theorem aux_lem_27432 (f : AuxStruct153 u E) (hu : ∀ j, u j ∈ O) (a : g ∈ O) : aux_sym_6738 E O m g 1 := ⟨u, hu, by simpa [aux_eq_lem_8520 f] using a⟩
omit [Fintype σ] [Fintype τ] in
theorem aux_lem_8884 (f : AuxStruct153 u E) (e : τ ≃ σ) : AuxStruct153 (u ∘ e) (E ∘ e) := ⟨f.fg, (isTranscendenceBasis_equiv e).2 f.tb, fun a b => by simp [f.dual]⟩

theorem aux_decl_456 (d : IsDiscreteValuationRing O) (p : AuxNs2909 O π) {x : K} (hx : x ∈ O) (x0 : x ≠ 0) : ∃ (a : ℕ) (ε : K), O.valuation ε = 1 ∧ x = π ^ a * ε := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have v : ∀ y ∈ O, y ≠ 0 → ∃ n, O.valuation y = O.valuation (ϖ : K) ^ n := fun y hy aux_sym_3129 => by
    obtain ⟨n, e, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨y, hy⟩) (fun z => aux_sym_3129 (congrArg Subtype.val z)) hϖ
    exact ⟨n, by rw [show y = ((e : O) : K) * (ϖ : K) ^ n from congrArg Subtype.val q, map_mul, map_pow, O.valuation_unit, one_mul]⟩
  obtain ⟨n, hn⟩ := v x hx x0
  obtain ⟨n', hn'⟩ := v π ((O.valuation_le_one_iff _).1 p.2.1.le) p.1
  refine AuxNs993.aux_lem_23456 p n x (hn ▸ pow_le_pow_left' (hn' ▸ pow_le_of_le_one zero_le' (O.valuation_le_one ϖ) fun z => ?_) n) ((O.valuation_le_one_iff _).2 hx)
  exact p.2.1.ne (by rw [hn', z, pow_zero])

theorem comp (φ : O →+* S) [IsLocalHom φ] (P : ValuationSubring S) : ∃ Q : ValuationSubring K, ∀ x, x ∈ Q ↔ ∃ h : x ∈ O, φ ⟨x, h⟩ ∈ P := by
  have e : ∀ x, x ∈ (P.toSubring.comap φ).map O.subtype ↔ ∃ h : x ∈ O, φ ⟨x, h⟩ ∈ P := fun x =>
    ⟨fun ⟨y, a, b⟩ => b ▸ ⟨y.2, a⟩, fun ⟨a, b⟩ => ⟨⟨x, a⟩, b, rfl⟩⟩
  have q : ∀ x (a : x ∈ O), φ ⟨x, a⟩ ∈ P ∨ ∃ h : x⁻¹ ∈ O, φ ⟨x⁻¹, h⟩ ∈ P := fun x a => by
    by_cases z : φ ⟨x, a⟩ = 0
    · exact Or.inl (z ▸ P.zero_mem)
    obtain ⟨y, hy⟩ := (IsUnit.of_map φ _ (Ne.isUnit z)).exists_right_inv
    have aux_sym_5223 : x⁻¹ = y := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)
    refine (P.mem_or_inv_mem _).imp_right fun b => ⟨aux_sym_5223 ▸ y.2, ?_⟩
    rwa [show (⟨x⁻¹, aux_sym_5223 ▸ y.2⟩ : O) = y from Subtype.ext aux_sym_5223, ← inv_eq_of_mul_eq_one_right ((map_mul φ _ _).symm.trans (hy ▸ map_one φ))]
  refine ⟨.ofSubring ((P.toSubring.comap φ).map O.subtype) fun x => ?_, e⟩
  rw [e, e]
  rcases O.mem_or_inv_mem x with a | a
  · exact (q x a).imp_left fun b => ⟨a, b⟩
  · exact ((q _ a).imp (fun b => ⟨a, b⟩) (by simp only [inv_inv]; exact id)).symm

theorem aux_sym_7739 [Fintype ρ] [DecidableEq ρ] (P : ValuationSubring S) (M : Matrix (ρ ⊕ τ) (ρ ⊕ τ) S) (J : Matrix τ τ S) (N : τ → ρ ⊕ τ → S) (c : τ → S)
    (a : ∀ r b, M (.inl r) b ∈ P) (e : ∀ j b, M (.inr j) b = ∑ l, J j l * N l b) (n : ∀ l b, c l * N l b ∈ P) :
    P.valuation (M.det * ∏ l, c l) ≤ P.valuation J.det := by
  have e1 : M = Matrix.fromBlocks 1 0 0 J * Matrix.of (Sum.elim (fun r => M (.inl r)) N) := by
    ext (r | j) b
    · simp [Matrix.mul_apply, Matrix.one_apply]
    · simp [Matrix.mul_apply, e]
  have := AuxNs6587.W.aux_sym_9009 P (Matrix.of fun a b => Sum.elim (fun _ : ρ => (1 : S)) c a * Matrix.of (Sum.elim (fun r => M (.inl r)) N) a b) 1 (by
    rintro (r | l) b
    · simpa using a r b
    · exact (P.valuation_le_one_iff _).2 (n l b))
  rw [Matrix.det_mul_column, Fintype.prod_sum_type] at this
  rw [e1, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_assoc, map_mul]
  exact mul_le_of_le_one_right' (by simpa [mul_comm] using this)

variable [CharZero k]
theorem aux_decl_135 (aux_sym_5807 : AuxNs4880) {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} (f : AuxStruct153 z D) (T : Finset K) : ∃ (s : ℕ) (θ : K), n ≤ s ∧
    adjoin k (insert θ (range z)) = ⊤ ∧ Module.finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ ∀ t, t = θ ∨ t ∈ T →
      ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![t] O ≤ ht z O ^ s := by
  have := f.fin
  have := f.aux_decl_321
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (adjoin k (range z)) K
  obtain ⟨d, d0, l, hl⟩ := aux_sym_5807 k K _ (Option T) z (fun o => o.elim θ Subtype.val) fun _ => f.tb.isAlgebraic_field.isAlgebraic _
  refine ⟨n + Module.finrank (adjoin k (range z)) K + T.card + l, θ, by omega, ?_, by omega, by omega, fun t ht => ⟨d, d0, fun O o =>
    ((mul_le_mul' le_rfl (aux_lem_31587 ?_)).trans (hl O o)).trans (pow_le_pow_right' (aux_le_lem_338 _ _) (by omega))⟩⟩
  · rw [← union_singleton, ← adjoin_adjoin_left, hθ, restrictScalars_top]
  · rintro _ ⟨j, rfl⟩
    rw [Matrix.cons_val_fin_one]
    exact ht.elim (⟨none, ·.symm⟩) (⟨some ⟨t, ·⟩, rfl⟩)

theorem aux_lem_32945 (f : AuxStruct153 u E) (o : Over k O) (hu : ∀ j, u j ∈ O) (l : O.valuation (u i) < 1) (b : ∀ j ≠ i, ∀ c, O.valuation (E j c) ≤ O.valuation c) :
    aux_sym_2744 k O u i := by
  refine ⟨f.tb, l, fun P n s => aux_sym_3068.W.of_mvpoly_lem_192 (p := fun P => O.valuation (aeval u P) = 1) {j | j ≠ i} (fun c n => ?_) (fun P j q e => ?_) P n
    fun j q e => s (e ▸ q)⟩
  · rw [aeval_C]
    exact aux_sym_3068.W.aux_sym_2745 o n
  · have := b j q (aeval u P)
    rw [← AuxNs993.aux_sym_2698 f.dual, aux_sym_3068.W.mvpoly_aeval_eq_lem_41, aux_eq_lem_8520 f, mul_one, e] at this
    refine le_antisymm ((O.valuation_le_one_iff _).2 ?_) this
    rw [aeval_def]
    exact eval₂_mem (fun _ _ => o _) hu

variable (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef)
include aux_sym_7649 aux_sym_1466
theorem aux_sym_6360 (aux_sym_9394 : cardDef_144) (f : AuxStruct153 u E) (f' : AuxStruct153 h D') {t : σ → K} (d : aux_sym_2744 k O t i) (b : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c)
    (a : ∀ π, AuxNs2909 O π → aux_sym_6738 E O m (g * π ^ m) 1) : g * ((∏ j, h j) / aux_sym_7980 E h) ^ m ∈ O := by
  obtain ⟨o, -, ⟨π, p⟩, up, -⟩ := aux_sym_1466 k K f.fg σ O t i d
  have d' := up π p
  have e : Function.update t i π i = π := Function.update_self _ _ _
  have q := ((aux_sym_9394 k K f.fg σ u E f O o).2.1 _ i m _ 1 d' (e.symm ▸ p)).1 (a π p)
  obtain ⟨aux_sym_9461, ch⟩ := (aux_sym_7649 k K f.fg σ h f'.tb).2 u E f
  rw [ch D' f'] at q
  have r := AuxNs6587.W.aux_decl_399 (N := 1) aux_sym_9461 p.1 q (AuxNs6587.W.aux_lem_28074 O _ h _ i (aux_sym_1466 k K f.fg σ O _ i d').2.1 fun a c => b a _) (by rw [pow_one, e])
  rwa [pow_one, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ p.1)] at r

variable (aux_sym_9242 : auxDef_14280) (aux_sym_1508 : auxDef_13631)
include aux_sym_9242 aux_sym_1508
theorem aux_sym_308 (f : AuxStruct153 u E) (o : aux_sym_10287 k O) (hu : ∀ j, u j ∈ O) : aux_sym_6738 E O 1 (u i)⁻¹ 1 ∨ aux_sym_2744 k O u i := by
  rcases ((O.valuation_le_one_iff _).2 (hu i)).eq_or_lt with e | l
  · exact Or.inl (aux_lem_27432 f hu ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])))
  rcases aux_sym_9242 k K f.fg σ u E f O o with a | ⟨t, i', d, p⟩
  · exact Or.inl (a _)
  have u0 := f.tb.1.ne_zero i
  obtain ⟨h, hi, aux_sym_6589, hd⟩ : ∃ h : σ → K, h i = u i ∧ (∀ j ≠ i, O.valuation (h j) = 1) ∧ ∀ a b, E a (h b) = E a (u b) := by
    classical
    refine ⟨fun j => if j = i ∨ O.valuation (u j) = 1 then u j else 1 + u j, if_pos (Or.inl rfl), fun j n => ?_, fun a b => ?_⟩
    · beta_reduce
      by_cases e : O.valuation (u j) = 1
      · rwa [if_pos (Or.inr e)]
      · rw [if_neg (not_or.2 ⟨n, e⟩)]
        exact O.valuation.map_one_add_of_lt (((O.valuation_le_one_iff _).2 (hu j)).lt_of_ne e)
    · beta_reduce
      split_ifs <;> simp
  obtain ⟨N, ε, e1, e2⟩ := aux_decl_456 o.1 p (hu i) u0
  rcases aux_sym_3068.W.aux_sym_3512 aux_sym_7649 aux_sym_1466 aux_sym_1508 f (h := h) (N := N) d p (fun j => by
    by_cases n : j = i
    · rw [n, hi]
      exact ⟨hu i, by rw [e2, map_mul, map_pow, e1, mul_one]⟩
    · exact ⟨(O.valuation_le_one_iff _).1 (aux_sym_6589 j n).le, aux_sym_6589 j n ▸ pow_le_one' p.2.1.le N⟩) with a | ⟨i₀, y, aux_sym_8322, e, hy⟩
  · refine Or.inl ⟨t, (aux_sym_1466 k K f.fg σ O t i' d).2.1, ?_⟩
    rw [show aux_sym_7980 E h = aux_sym_7980 E u by simp only [aux_sym_7980, hd], aux_eq_lem_8520 f, map_one, map_mul, map_prod, Finset.prod_eq_single i (fun j _ => aux_sym_6589 j) (by simp), hi] at a
    rwa [map_inv₀, one_mul, pow_one, inv_le_iff_one_le_mul₀ (O.valuation.pos_iff.2 u0)]
  obtain rfl : i₀ = i := by_contra fun n => aux_sym_8322.2.1.ne (e ▸ aux_sym_6589 _ n)
  have z : ∀ j ≠ i₀, E j (u i₀) = 0 := fun j n => (f.dual j i₀).trans (if_neg n)
  refine Or.inr (aux_lem_32945 f o.2 hu l fun j n => (aux_sym_3068.W.aux_lem_29297 aux_sym_7649 aux_sym_1466 aux_sym_1508 f.fg aux_sym_8322 (E j) fun j' n' => ?_).2 _ u0 l (by rw [z j n, zero_div]; exact O.zero_mem))
  obtain ⟨a, -, b, -, q⟩ := hy j' n'
  have aux_sym_2778 := (aux_sym_1466 k K f.fg σ O y i₀ aux_sym_8322).2.1 j'
  have h0 : h j' ≠ 0 := fun x => by simpa [x] using aux_sym_6589 j' n'
  have : E j (y j') = y j' * (a * (E j (h j') * (h j')⁻¹)) := by
    rw [q, hi, (E j).leibniz_div_const _ _ (by rw [Derivation.leibniz_pow, z j n, smul_zero, smul_zero]), Derivation.leibniz_pow]
    cases a with
    | zero => simp
    | succ a =>
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]
      field_simp
  rw [this, hd, f.dual]
  refine mul_mem aux_sym_2778 (mul_mem (natCast_mem O a) (mul_mem ?_ ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, aux_sym_6589 j' n', inv_one]))))
  split_ifs
  exacts [O.one_mem, O.zero_mem]

theorem aux_lem_12151 [Fintype ρ] [DecidableEq ρ] (f : AuxStruct153 u E) (o : aux_sym_10287 k O) (p : AuxNs2909 O π) (M : Matrix (ρ ⊕ σ) (ρ ⊕ σ) K) {z : ρ ⊕ σ → K} (z0 : ∀ b, z b ≠ 0)
    (a : ∀ r b, M (.inl r) b ∈ O) (e : ∀ j b, M (.inr j) b = E j (z b) / z b) : aux_sym_6738 E O 1 (M.det * π) 1 := by
  rcases aux_sym_9242 k K f.fg σ u E f O o with a | ⟨t, i, d, q⟩
  · exact a _
  obtain ⟨D, f', -⟩ := (aux_sym_7649 k K f.fg σ t d.1).1
  have := f'.aux_decl_321
  have ht := (aux_sym_1466 k K f.fg σ O t i d).2.1
  have r := aux_sym_7739 O M (Matrix.of fun a b => E a (t b)) (fun l b => D l (z b) / z b) (Pi.mulSingle i (t i)) a (fun j b => by
    rw [e, show E j (z b) = _ from aux_decl_49 f'.dual (AlgHom.id k K) (E j) (z b), Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => mul_div_assoc _ _ _) fun l b => by
      rw [← mul_div_assoc, AuxNs6587.W.aux_sym_3308 (z0 b)]
      refine (aux_sym_3068.W.aux_lem_29297 aux_sym_7649 aux_sym_1466 aux_sym_1508 f.fg d ((Pi.mulSingle i (t i) : σ → K) l • D l) fun j n => ?_).2 _ q.1 q.2.1 ?_ _
      · by_cases x : l = j <;> simp [f'.dual, x, n]
      · by_cases x : l = i <;> simp [f'.dual, x, q.1]
  rw [Fintype.prod_pi_mulSingle'] at r
  refine ⟨t, ht, le_trans ?_ (r.trans_eq (by rw [one_mul, pow_one]; rfl))⟩
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl (q.2.2 π p.2.1)

theorem aux_decl_831 (log : auxDef_13449) (φ : O →+* S) (lo : IsLocalHom φ) (ε : {j // j ≠ i} ≃ τ) {w : τ → S} {Δ : τ → Derivation k S S}
    (cs : ∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) (f : AuxStruct153 u E) (d : aux_sym_2744 k O u i) (p : AuxNs2909 O (u i))
    (aux_sym_4713 : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) (f' : AuxStruct153 w Δ) (hh : ∀ b, h b ∈ O) (h0 : ∀ b, h b ≠ 0) :
    ∃ r : O, (r : K) = u i * (aux_sym_7980 E h / ∏ b, h b) ∧ ∀ P π, aux_sym_10287 k P → AuxNs2909 P π → aux_sym_6738 Δ P 1 (φ r * π) 1 := by
  choose a e e1 e2 using fun b => aux_decl_456 (aux_sym_1466 k K f.fg σ O u i d).1.1 p (hh b) (h0 b)
  have e0 : ∀ b, e b ≠ 0 := fun b z => by simpa [z] using e1 b
  have em : ∀ b, e b ∈ O := fun b => (O.valuation_le_one_iff _).1 (e1 b).le
  have aux_sym_1143 : ∀ b, (e b)⁻¹ ∈ O := fun b => (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e1, inv_one])
  obtain ⟨-, D, aux_sym_9992, -, aux_sym_4428⟩ := AuxNs993.aux_sym_6199 aux_sym_7649 aux_sym_1508 f d p
  obtain rfl : D = E := (aux_sym_7649 k K f.fg σ u f.tb).1.unique aux_sym_9992 f
  have aux_sym_6996 : u i ∈ O := (O.valuation_le_one_iff _).1 p.2.1.le
  have h_step_45438 : ∀ b, φ ⟨e b, em b⟩ * φ ⟨_, aux_sym_1143 b⟩ = 1 := fun b => by
    rw [← map_mul, ← map_one φ]
    exact congrArg φ (Subtype.ext (mul_inv_cancel₀ (e0 b)))
  have h_step_17852 : φ ⟨u i, aux_sym_6996⟩ = 0 := by_contra fun n => p.2.1.ne ((O.valuation_eq_one_iff ⟨u i, aux_sym_6996⟩).1 (IsUnit.of_map φ _ (Ne.isUnit n)))
  let M : Matrix σ σ O := Matrix.of fun c b => if c = i then a b + ⟨u i, aux_sym_6996⟩ * (⟨_, aux_sym_4428 c _ (em b)⟩ * ⟨_, aux_sym_1143 b⟩) else ⟨_, aux_sym_4428 c _ (em b)⟩ * ⟨_, aux_sym_1143 b⟩
  refine ⟨M.det, ?_, fun P π o q => ?_⟩
  · have : O.subtype.mapMatrix M = Matrix.of fun c b => (Pi.mulSingle i (u i) : σ → K) c * Matrix.of (fun c b => (h b)⁻¹ * Matrix.of (fun c b => D c (h b)) c b) c b := by
      ext c b
      have := p.1
      have := e0 b
      by_cases x : c = i
      · subst x
        simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, if_true, Pi.mulSingle_eq_same, map_add, map_mul, map_natCast]
        rw [e2 b, Derivation.leibniz, Derivation.leibniz_pow, f.dual, if_pos rfl]
        cases a b with
        | zero => simp [mul_comm]
        | succ n =>
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, ValuationSubring.coe_subtype]
          field_simp
          ring
      · simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, if_neg x, Pi.mulSingle_eq_of_ne x, map_mul]
        rw [e2 b, Derivation.leibniz, Derivation.leibniz_pow, f.dual, if_neg x]
        simp only [smul_eq_mul, smul_zero, mul_zero, add_zero, ValuationSubring.coe_subtype]
        field_simp
    refine (O.subtype.map_det M).trans ?_
    rw [this, Matrix.det_mul_column, Matrix.det_mul_row, Fintype.prod_pi_mulSingle', Finset.prod_inv_distrib, div_eq_inv_mul]
    rfl
  · let η : {c // c = i} ⊕ τ ≃ σ := ((Equiv.refl _).sumCongr ε.symm).trans (Equiv.sumCompl (· = i))
    rw [φ.map_det, ← Matrix.det_submatrix_equiv_self η]
    refine aux_lem_12151 aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_1508 f' o q _ (z := fun b => φ ⟨e (η b), em _⟩) (fun b => left_ne_zero_of_mul_eq_one (h_step_45438 _)) (fun r b => ?_) fun j b => ?_
    · show φ (M r.1 _) ∈ P
      simp only [M, Matrix.of_apply, if_pos r.2, map_add, map_mul, map_natCast, h_step_17852, zero_mul, add_zero]
      exact natCast_mem P _
    · show φ (M (ε.symm j).1 _) = _
      obtain ⟨_, x⟩ := (log k K f.fg σ u D f O i _ D d p (by rwa [Function.update_eq_self])).2 S φ _ _ lo cs aux_sym_4713 (aux_lem_8884 f' ε) (ε.symm j) ⟨_, em (η b)⟩
      simp only [M, Matrix.of_apply, if_neg (ε.symm j).2, map_mul]
      rw [x, Function.comp_apply, ε.apply_symm_apply, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (h_step_45438 _)]

end AuxNs2186.AuxNs2926.C
