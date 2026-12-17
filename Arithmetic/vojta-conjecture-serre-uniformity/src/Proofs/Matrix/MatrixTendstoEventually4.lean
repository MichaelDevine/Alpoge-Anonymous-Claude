module

public import Proofs.Measure.MeasureEuclideanTendsto
public import Proofs.Matrix.MatrixFilterNorm

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def aux_sym_5537 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : aux_sym_8238 (I ∪ I') j) :
    aux_sym_8238 I j × aux_sym_8238 I' j :=
  ((g c).1 • ω.aux_sym_81 subset_union_left, (g c).2 • ω.aux_sym_81 subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem aux_injective_lem_73 (c : Fin m) : Function.Injective (aux_sym_5537 g c : aux_sym_8238 (I ∪ I') j → _) := fun _ _ h =>
  aux_sym_8238.aux_injective_lem_327 subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem aux_iff_lem_1576 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : aux_sym_384 auxDef_9505) (ω ω' : aux_sym_8238 I j) :
    (σ • ω).aux_sym_5829 Y = (σ • ω').aux_sym_5829 Y ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y := by
  rw [aux_sym_8238.aux_eq_lem_13712, aux_sym_8238.aux_eq_lem_13712]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem aux_iff_lem_2010 (hx : AuxNs2717 I x) (hx' : AuxNs2717 I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : aux_sym_8238 (I ∪ I') j) :
    ω.aux_sym_5829 (x.add x' e) = ω'.aux_sym_5829 (x.add x' e) ↔ (aux_sym_5537 g c ω).1.aux_sym_5829 (x e) = (aux_sym_5537 g c ω').1.aux_sym_5829 (x e) ∧
      (aux_sym_5537 g c ω).2.aux_sym_5829 (x' e) = (aux_sym_5537 g c ω').2.aux_sym_5829 (x' e) := by
  rw [aux_eq_lem_2369 he, aux_sym_8238.aux_iff_lem_1097 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (aux_iff_lem_1576 _ _ _ _).symm (aux_iff_lem_1576 _ _ _ _).symm

def aux_sym_5846 (E : Finset ℝ) (j : ℕ) (e : E) : AuxNs119 := !₂[e * aux_sym_197 j, 0]

structure AuxNs1035 (I I' : Finset auxDef_9505) (E : Finset ℝ) (x x' : aux_sym_1917 auxDef_9505) : Prop where
  on : AuxNs2717 I x
  aux_sym_10396 : AuxNs2717 I' x'
  sub : aux_sym_2134 x ⊆ E
  sub' : aux_sym_2134 x' ⊆ E
  sub_add : aux_sym_2134 (x.add x') ⊆ E

private theorem aux_lem_32435 (hx : x.AuxNs392) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    aux_sym_7087 (R * aux_sym_197 j) (aux_sym_10393 I j x E) (aux_sym_10296 I j x) :=
  aux_exists_lem_275 hx (aux_lem_1691 hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (aux_sym_6118 j).le

private theorem aux_le_lem_4393 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (aux_sym_10393 I j x E).aux_sym_6549 ≤ R * aux_sym_197 j :=
  aux_le_lem_10541 hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem aux_le_lem_3412 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((aux_sym_10393 I j x E).mul (aux_sym_10393 I' j x' E)).aux_sym_6549 ≤ R * aux_sym_197 j :=
  (aux_sym_340.aux_eq_lem_9183 _ _).trans_le (max_le (aux_le_lem_4393 hR hE) (aux_le_lem_4393 hR hE))

private theorem aux_lem_3936 (h : AuxNs1035 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (aux_sym_8238 I j × aux_sym_8238 I' j) × Fin n → aux_sym_8238 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, aux_sym_5537 g (φ β).2 (φ β).1 = β.1)
    (hδ : |integralFinsetDef_2 (x.add x') (I ∪ I') j - (integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j)| ≤ δ) (c : ℝ) :
    auxDef_4704 φ (Fin m) (aux_sym_5846 E j) δ (R * aux_sym_197 j) (((aux_sym_10296 I j x).mul (aux_sym_10296 I' j x')).up c)
      ((aux_sym_10296 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((aux_lem_21051 h.sub).mul (aux_lem_21051 h.sub')).up le_rfl, ?_,
    (aux_lem_32435 (h.on.add h.aux_sym_10396).1.1 hE).up c, aux_le_lem_3412 hR hE, aux_le_lem_4393 (x := x.add x') (I := I ∪ I') hR hE⟩
  refine aux_lem_30029 hφ (fun β => (φ β).2) _ (((option_of_finset_lem _ _ _ _).mul (option_of_finset_lem _ _ _ _)).up c)
    ((option_of_finset_lem _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.aux_sym_5829 (x.add x' e) = (φ β').1.aux_sym_5829 (x.add x' e) →
        β.1.1.aux_sym_5829 (x e) = β'.1.1.aux_sym_5829 (x e) ∧ β.1.2.aux_sym_5829 (x' e) = β'.1.2.aux_sym_5829 (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (aux_iff_lem_2010 h.on h.aux_sym_10396 (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -integralFinsetDef_2 x I j + -integralFinsetDef_2 x' I' j + c ≤ -integralFinsetDef_2 (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem aux_lem_7634 (h : AuxNs1035 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : aux_sym_8238 (I ∪ I') j × Fin m → (aux_sym_8238 I j × aux_sym_8238 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = aux_sym_5537 g β.2 β.1)
    (hδ : |integralFinsetDef_2 (x.add x') (I ∪ I') j - (integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j)| ≤ δ) (c : ℝ) :
    auxDef_4704 φ (Fin m) (aux_sym_5846 E j) δ (R * aux_sym_197 j) ((aux_sym_10296 (I ∪ I') j (x.add x')).up c)
      (((aux_sym_10296 I j x).mul (aux_sym_10296 I' j x')).up c) := by
  refine ⟨_, _, (aux_lem_21051 h.sub_add).up le_rfl, ?_,
    ((aux_lem_32435 h.on.1.1 hE).mul (aux_lem_32435 h.aux_sym_10396.1.1 hE)).up c, aux_le_lem_4393 (x := x.add x') (I := I ∪ I') hR hE,
    aux_le_lem_3412 hR hE⟩
  refine aux_lem_30029 hφ (fun β => β.2) _ ((option_of_finset_lem _ _ _ _).up c)
    (((option_of_finset_lem _ _ _ _).mul (option_of_finset_lem _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (aux_iff_lem_2010 (g := g) h.on h.aux_sym_10396 (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -integralFinsetDef_2 (x.add x') (I ∪ I') j + c ≤ -integralFinsetDef_2 x I j + -integralFinsetDef_2 x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem finset_le_lem_28 (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)
    (hz : ∀ i, AuxNs2717 I (z i).1 ∧ AuxNs2717 I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, AuxNs1035 I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |integralFinsetDef_2 ((z i).1.add (z i).2) (I ∪ I') j -
        (integralFinsetDef_2 (z i).1 I j + integralFinsetDef_2 (z i).2 I' j)| ≤ C * (aux_sym_197 j * (j + 1)) := by
  choose C hC using fun i => aux_le_lem_6178 hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => aux_sym_2134 (z i).1 ∪ aux_sym_2134 (z i).2 ∪ aux_sym_2134 ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => aux_sym_2134 (z i).1 ∪ aux_sym_2134 (z i).2 ∪ aux_sym_2134 ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact aux_sym_486 hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := aux_sym_6118 j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_le_lem_549 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_lem_708 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem aux_lem_22559 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (aux_sym_197 j * (j + 1))) +
      2 * Real.pi * (R * aux_sym_197 j) * (C' * (j + 1)) + 14 * (R * aux_sym_197 j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_nhds_lem_277.const_mul (2 * C))).add
    (tendsto_nhds_lem_277.const_mul (2 * Real.pi * R * C'))).add (tendsto_nhds_lem_289.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem eventually_filter_of_matrix_lem (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, AuxNs2717 I (b k).c.1 ∧ AuxNs2717 I' (b k).c.2) (ha : ∀ i, AuxNs2717 I (a i).c.1 ∧ AuxNs2717 I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (aux_sym_5631 1 (fun k => (aux_sym_10296 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (aux_sym_10296 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (aux_sym_5631 1 (fun k => ((aux_sym_10296 I j (b k).c.1).mul (aux_sym_10296 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((aux_sym_10296 I j (a i).c.1).mul (aux_sym_10296 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, h_step_34073⟩ := finset_le_lem_28 hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := card_le_lem_280 (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have aux_sym_8482 : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using aux_sym_8482.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (aux_sym_8482.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), aux_lem_22559 hη f₁ C R C' L,
    aux_lem_22559 hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := aux_sym_8238.aux_nonempty_lem hj'
  have := aux_sym_8238.aux_nonempty_lem ((card_le_card subset_union_left).trans hj')
  have := aux_sym_8238.aux_nonempty_lem ((card_le_card subset_union_right).trans hj')
  let S : aux_sym_8238 I j × aux_sym_8238 I' j → Finset (Fin n) := fun y => {c | ∃ ω, aux_sym_5537 g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, aux_sym_5537 g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : aux_sym_8238 I j × aux_sym_8238 I' j := Classical.arbitrary _
  have aux_sym_8999 : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have aux_sym_1930 : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 aux_sym_8999
  have := Fin.pos_iff_nonempty.1 aux_sym_1930
  have h_step_38055 : 0 ≤ R * aux_sym_197 j := mul_nonneg hR (aux_sym_6118 j).le
  have hq : ∀ e, ‖aux_sym_5846 E j e‖ ≤ R * aux_sym_197 j := fun e => (norm_eq_lem_68 _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (aux_sym_6118 j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (aux_sym_6118 j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_lem_708 aux_sym_1930 hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := eq_of_finset_lem_59 (aux_sym_5537 g) aux_injective_lem_73 S hS fun y => (hcov' y).2
    refine (exp_log_le_of_matrix_lem_9 F hφ h_step_38055 hq
      (fun k => aux_lem_7634 (h_step_34073 (.inl k)).1 hR hE hφ hg ((h_step_34073 (.inl k)).2 j hj') _)
      (fun i => aux_lem_7634 (h_step_34073 (.inr i)).1 hR hE hφ hg ((h_step_34073 (.inr i)).2 j hj') _) m
      (log_le_lem_549 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (aux_sym_10314.aux_le_lem_863 _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := eq_of_finset_lem_430 (aux_sym_5537 g) S hS fun y => (hcov' y).1
    refine (exp_log_le_of_matrix_lem_9 F hφ h_step_38055 hq
      (fun k => aux_lem_3936 (h_step_34073 (.inl k)).1 hR hE hφ hg ((h_step_34073 (.inl k)).2 j hj') _)
      (fun i => aux_lem_3936 (h_step_34073 (.inr i)).1 hR hE hφ hg ((h_step_34073 (.inr i)).2 j hj') _) m
      (log_le_lem_549 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (aux_sym_10314.aux_le_lem_863 _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end aux_sym_4249.AuxNs65.AuxNs5422
