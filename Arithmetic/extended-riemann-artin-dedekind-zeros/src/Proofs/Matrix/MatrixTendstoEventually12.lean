module

public import Proofs.Measure.MeasureEuclideanTendsto2
public import Proofs.Matrix.MatrixFilterNorm3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def aux_sym_5537 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : aux_sym_8238 (I ∪ I') j) : aux_sym_8238 I j × aux_sym_8238 I' j :=
  ((g c).1 • ω.aux_sym_81 subset_union_left, (g c).2 • ω.aux_sym_81 subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem aux_injective_lem_73 (c : Fin m) :
    Function.Injective (aux_sym_5537 g c : aux_sym_8238 (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [aux_sym_5537, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact aux_sym_8238.aux_injective_lem_327 subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem aux_iff_lem_1576 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : aux_sym_384 auxDef_9505) (ω ω' : aux_sym_8238 I j) :
    (σ • ω).aux_sym_5829 Y = (σ • ω').aux_sym_5829 Y ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y := by
  rw [aux_sym_8238.aux_eq_lem_13712, aux_sym_8238.aux_eq_lem_13712]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem aux_iff_lem_2010 (hx : AuxNs2717 I x) (hx' : AuxNs2717 I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : aux_sym_8238 (I ∪ I') j) : ω.aux_sym_5829 (x.add x' e) = ω'.aux_sym_5829 (x.add x' e) ↔
      (aux_sym_5537 g c ω).1.aux_sym_5829 (x e) = (aux_sym_5537 g c ω').1.aux_sym_5829 (x e) ∧
      (aux_sym_5537 g c ω).2.aux_sym_5829 (x' e) = (aux_sym_5537 g c ω').2.aux_sym_5829 (x' e) := by
  rw [aux_eq_lem_2369 he,
    aux_sym_8238.aux_iff_lem_1097 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [aux_sym_5537, aux_iff_lem_1576]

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

private theorem aux_le_lem_4393 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (aux_sym_10393 I j x E).aux_sym_6549 ≤ R * aux_sym_197 j :=
  aux_le_lem_10541 hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem aux_le_lem_3412 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((aux_sym_10393 I j x E).mul (aux_sym_10393 I' j x' E)).aux_sym_6549 ≤ R * aux_sym_197 j := by
  rw [aux_sym_340.aux_eq_lem_9183]
  exact max_le (aux_le_lem_4393 hR hE) (aux_le_lem_4393 hR hE)

private theorem aux_lem_3936 (h : AuxNs1035 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (aux_sym_8238 I j × aux_sym_8238 I' j) × Fin n → aux_sym_8238 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, aux_sym_5537 g (φ β).2 (φ β).1 = β.1)
    (hδ : |integralFinsetDef_2 (x.add x') (I ∪ I') j - (integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j)| ≤ δ) (c : ℝ) :
    auxDef_4704 φ (Fin m) (aux_sym_5846 E j) δ (R * aux_sym_197 j) (((aux_sym_10296 I j x).mul (aux_sym_10296 I' j x')).up c)
      ((aux_sym_10296 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (aux_sym_340.aux_sym_7606.mul (aux_lem_21051 h.sub) (aux_lem_21051 h.sub')).up le_rfl,
    aux_lem_30029 hφ (fun β => (φ β).2) _ (((option_of_finset_lem ..).mul (option_of_finset_lem ..)).up c)
      ((option_of_finset_lem ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (aux_lem_32435 ⟨_, (AuxNs2717.add h.on h.aux_sym_10396).2⟩ hE).up c, aux_le_lem_3412 hR hE,
    aux_le_lem_4393 (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (aux_iff_lem_2010 (g := g) h.on h.aux_sym_10396 (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [aux_sym_340.up, aux_sym_340.mul, aux_sym_10393]; linarith [(abs_le.1 hδ).2]

private theorem aux_lem_7634 (h : AuxNs1035 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : aux_sym_8238 (I ∪ I') j × Fin m → (aux_sym_8238 I j × aux_sym_8238 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = aux_sym_5537 g β.2 β.1)
    (hδ : |integralFinsetDef_2 (x.add x') (I ∪ I') j - (integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j)| ≤ δ) (c : ℝ) :
    auxDef_4704 φ (Fin m) (aux_sym_5846 E j) δ (R * aux_sym_197 j) ((aux_sym_10296 (I ∪ I') j (x.add x')).up c)
      (((aux_sym_10296 I j x).mul (aux_sym_10296 I' j x')).up c) := by
  refine ⟨_, _, (aux_lem_21051 h.sub_add).up le_rfl,
    aux_lem_30029 hφ (fun β => β.2) _ ((option_of_finset_lem ..).up c)
      (((option_of_finset_lem ..).mul (option_of_finset_lem ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((aux_lem_32435 ⟨_, h.on.2⟩ hE).mul (aux_lem_32435 ⟨_, h.aux_sym_10396.2⟩ hE)).up c,
    aux_le_lem_4393 (I := I ∪ I') (x := x.add x') hR hE, aux_le_lem_3412 hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.aux_sym_5829 (x e) = (φ β').1.1.aux_sym_5829 (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.aux_sym_5829 (x' e) = (φ β').1.2.aux_sym_5829 (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (aux_iff_lem_2010 (g := g) h.on h.aux_sym_10396 (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [aux_sym_340.up, aux_sym_340.mul, aux_sym_10393]; linarith [(abs_le.1 hδ).1]

private theorem finset_le_lem_28 (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505) (hz : ∀ i, AuxNs2717 I (z i).1 ∧ AuxNs2717 I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, AuxNs1035 I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |integralFinsetDef_2 ((z i).1.add (z i).2) (I ∪ I') j - (integralFinsetDef_2 (z i).1 I j + integralFinsetDef_2 (z i).2 I' j)| ≤
          C * (aux_sym_197 j * (j + 1)) := by
  classical
  choose C hC using fun i => aux_le_lem_6178 hd (hz i).1 (hz i).2
  let B i := aux_sym_2134 (z i).1 ∪ aux_sym_2134 (z i).2 ∪ aux_sym_2134 ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (aux_sym_6118 j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact aux_sym_486 he

private theorem log_le_lem_549 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_lem_708 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem aux_lem_22559 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (aux_sym_197 j * (j + 1))) +
      2 * Real.pi * (R * aux_sym_197 j) * (C' * (j + 1)) + 14 * (R * aux_sym_197 j) * L) ≤ η := by
  have hw := tendsto_nhds_lem_277
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (aux_sym_197 j * (j + 1))) +
      2 * Real.pi * R * C' * (aux_sym_197 j * (j + 1)) + 14 * R * L * aux_sym_197 j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tendsto_nhds_lem_289.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem eventually_filter_of_matrix_lem (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, AuxNs2717 I (b k).c.1 ∧ AuxNs2717 I' (b k).c.2) (ha : ∀ i, AuxNs2717 I (a i).c.1 ∧ AuxNs2717 I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (aux_sym_5631 1 (fun k => (aux_sym_10296 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (aux_sym_10296 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (aux_sym_5631 1 (fun k => ((aux_sym_10296 I j (b k).c.1).mul (aux_sym_10296 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((aux_sym_10296 I j (a i).c.1).mul (aux_sym_10296 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    finset_le_lem_28 hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := card_le_lem_280 subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [aux_lem_22559 hη hhi C R C₂ L, aux_lem_22559 hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j h_step_52762 hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, h_step_54627, hm, aux_sym_446, hch, hS⟩ := hC₂ j hj
  have h_step_10507 : #(I ∪ I') ≤ j := by omega
  have := aux_sym_8238.aux_nonempty_lem ((card_le_card (subset_union_left (s₂ := I'))).trans h_step_10507)
  have := aux_sym_8238.aux_nonempty_lem ((card_le_card (subset_union_right (s₁ := I))).trans h_step_10507)
  have := aux_sym_8238.aux_nonempty_lem h_step_10507
  let S : aux_sym_8238 I j × aux_sym_8238 I' j → Finset (Fin m') := fun y => {c | ∃ ω, aux_sym_5537 g c ω = y}
  have h_step_50624 : ∀ y c, c ∈ S y ↔ ∃ ω, aux_sym_5537 g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (aux_sym_8238 I j × aux_sym_8238 I' j) := inferInstance
  have hm0 : 0 < m' := h_step_54627.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * aux_sym_197 j := mul_nonneg hR (aux_sym_6118 j).le
  have hq : ∀ p, ‖aux_sym_5846 E j p‖ ≤ R * aux_sym_197 j := fun p => by
    rw [aux_sym_5846, norm_eq_lem_68, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (aux_sym_6118 j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (aux_sym_6118 j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact log_le_lem_708 hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := eq_of_finset_lem_59 (aux_sym_5537 g) aux_injective_lem_73 S h_step_50624 fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, h_step_54627.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (exp_log_le_of_matrix_lem_9 F hφ hR' hq
      (fun k => aux_lem_7634 (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j h_step_10507) (-(b k).h))
      (fun i => aux_lem_7634 (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j h_step_10507) (a i).h) m
      (log_le_lem_549 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right h_step_52762 (aux_sym_10314.aux_le_lem_863 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := eq_of_finset_lem_430 (aux_sym_5537 g) S h_step_50624 fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, h_step_54627⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (exp_log_le_of_matrix_lem_9 F hφ hR' hq
      (fun k => aux_lem_3936 (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j h_step_10507) (-(b k).h))
      (fun i => aux_lem_3936 (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j h_step_10507) (a i).h) m
      (log_le_lem_549 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (aux_sym_10314.aux_le_lem_863 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at aux_sym_446 ⊢; linarith

end aux_sym_4249.AuxNs65.AuxNs5422
